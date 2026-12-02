package is.fivefivefive.CanDis;

import java.util.List;
import java.util.function.Consumer;
import org.json.JSONArray;
import org.json.JSONObject;
import is.fivefivefive.CanDis.core.CanonicalDistance.MultiplicityOrder;
import is.fivefivefive.CanDis.core.PaidDeclarationPresentation;
import is.fivefivefive.CanDis.metric.NativeRepairTrace;

public final class CrossPhaseDeclarationPresentationTest {
    private static NativeOperationComparisonTest.Pair pair(String flat, String temporal) throws Exception {
        return NativeOperationComparisonTest.pair("sig A { r,s:set A } sig B in A {} pred p { " + flat
                + " } pred q { " + temporal + " }", "p", "q");
    }

    private static void require(boolean value, String why) {
        if (!value) throw new AssertionError(why);
    }

    private static void reject(NativeRepairTrace trace, Consumer<JSONObject> change) {
        var changed = trace.json();
        change.accept(changed);
        try {
            trace.replay(changed);
        } catch (RuntimeException expected) {
            return;
        }
        throw new AssertionError("Replay accepted a changed cross-phase declaration receipt");
    }

    private static void rejectUnpaidOperations(Canonical.Prepared a, Canonical.Prepared b,
            NativeRepairTrace fast, NativeRepairTrace certified, JSONObject original) {
        for (String arm : List.of("fast", "certified")) {
            for (String component : List.of("temporal", "matrix")) {
                var report = new JSONObject(original.toString());
                var program = report.getJSONObject(arm);
                var operations = component.equals("temporal")
                        ? program.getJSONObject("nativeTemporalProgram").getJSONArray("operations")
                        : program.getJSONArray("phases").getJSONObject(0).getJSONObject("program").getJSONArray("operations");
                var changed = false;
                for (Object item : operations) {
                    var operation = (JSONObject) item;
                    if (operation.getInt("cost") <= 0) continue;
                    operation.put("cost", 0);
                    changed = true;
                    break;
                }
                require(changed, "Missing paid " + component + " operation in the fixture");
                require(NativeOperationComparison.compareCaptured(a, b, fast, certified, report).status()
                        == NativeOperationComparison.Status.INVALID_REPLAY, arm + " accepted an unpaid " + component + " edit");
                var raw = NativeOperationComparison.compareCaptured(a, b, report).status();
                require(raw == NativeOperationComparison.Status.UNCHECKABLE || raw == NativeOperationComparison.Status.INVALID_REPLAY,
                        "A detached temporal report cannot authorize an unpaid edit");
            }
        }
    }

    private static void matched(String flat, String temporal, int t, int q, int m,
                                boolean checkCoordinates) throws Exception {
        var pair = pair(flat, temporal);
        int total = t + q + m;
        for (boolean forward : List.of(true, false)) {
            var a = forward ? pair.left() : pair.right();
            var b = forward ? pair.right() : pair.left();
            var ca = forward ? pair.exactLeft() : pair.exactRight();
            var cb = forward ? pair.exactRight() : pair.exactLeft();
            require(a.multiplicityOrderWith(b) == MultiplicityOrder.TEMPORAL_LEXICAL
                    && PaidDeclarationPresentation.candidates(a.normalizedForms(), b.normalizedForms()).isEmpty(),
                    "A different phase layout permits only the base declaration presentation");
            var fs = Canonical.distanceBreakdown(a, b);
            var cs = CanonicalAlloyPipeline.distanceEvaluation(ca, cb);
            int[] fv = {fs.distance(), fs.temporalDistance(), fs.quantifierDistance(), fs.matrixDistance()};
            int[] cv = {cs.distance(), cs.temporalDistance(), cs.quantifierDistance(), cs.matrixDistance()};
            int[] expected = {total, t, q, m};
            require(java.util.Arrays.equals(fv, expected) && java.util.Arrays.equals(cv, expected),
                    "Independent scalar component vectors must agree with the expected edit");
            var fast = CanonicalRepairTraces.fast(a, b);
            var certified = CanonicalRepairTraces.certified(ca, cb);
            var comparison = NativeOperationComparison.compare(a, b, fast, certified).bindScanCosts(fv, cv);
            var evidence = comparison.evidence();
            require(comparison.status() == NativeOperationComparison.Status.MATCHED
                    && comparison.reason().equals("CHECKED_NATIVE_ACTIONS_EQUAL")
                    && evidence.getBoolean("orderedBlockEffectsEqual") && evidence.getBoolean("scanCostBindingChecked")
                    && evidence.getBoolean("endpointCorrespondenceChecked") && evidence.getBoolean("sourceCertificatesChecked")
                    && evidence.getBoolean("fixedChoiceReplaysChecked"), "Actual native edit programs must match");
            for (var trace : List.of(fast, certified)) {
                require(trace.replay(trace.json()) == total && !trace.json().has("selectedPaidDeclarationPresentation"),
                        "Each arm must replay its own base presentation");
                if (checkCoordinates) {
                    reject(trace, json -> {
                        for (Object program : json.getJSONArray("nativeDeclarationPrograms")) {
                            var operations = ((JSONObject) program).getJSONArray("operations");
                            if (operations.isEmpty()) continue;
                            operations.getJSONObject(0).getJSONObject("source").put("occurrence", "foreign");
                            return;
                        }
                        throw new AssertionError("Missing original declaration update");
                    });
                    reject(trace, json -> json.put("targetBindingContexts", new JSONArray()));
                    reject(trace, json -> json.put("selectedPaidDeclarationPresentation", new JSONObject()));
                }
            }
            if (checkCoordinates) {
                rejectUnpaidOperations(a, b, fast, certified, evidence.getJSONObject("diagnostic"));
                for (String arm : List.of("fastBlocks", "certifiedBlocks")) {
                    var effects = evidence.getJSONArray(arm).getJSONObject(3).getJSONArray("effect");
                    require(effects.length() == 2, "Two independently charged declaration updates");
                    for (int i = 0; i < effects.length(); i++) {
                        var op = effects.getJSONObject(i);
                        for (String end : List.of("source", "target")) {
                            var slot = op.getJSONObject(end);
                            require(op.getString("kind").equals("update") && op.getInt("cost") == 1
                                    && slot.getString("bindingPath").endsWith("/decl[" + i + "]@pos")
                                    && slot.getJSONObject("phase").getString("typedRole").equals("NONE"),
                                    "Updates must link the original first and second declaration at their issuing root");
                        }
                    }
                }
            }
        }
    }

    private static void excluded(String flat, String temporal) throws Exception {
        var pair = pair(flat, temporal);
        for (boolean forward : List.of(true, false)) {
            var a = forward ? pair.left() : pair.right();
            var b = forward ? pair.right() : pair.left();
            require(a.multiplicityOrderWith(b) != MultiplicityOrder.TEMPORAL_LEXICAL
                    && PaidDeclarationPresentation.candidates(a.normalizedForms(), b.normalizedForms()).isEmpty(),
                    "Excluded source received a cross-phase declaration presentation: " + temporal);
        }
    }

    public static void main(String[] args) throws Exception {
        matched("all x:A,y:A | x.r=y", "all u:lone A,v:some A | after (u.r=v)", 1, 2, 11, true);
        String mixed = "all x:A,y:set A | x.r=y";
        matched(mixed, "eventually (all u:A,v:set A | u.r=v)", 1, 4, 11, false);
        matched(mixed, "all u:A,v:set A | after (u.r=v) and eventually u.r=v", 2, 0, 17, false);
        matched("some x:set A,y:A | y.s in x", "some u:set A,v:lone A | historically (v.s in u)", 1, 1, 11, false);
        String sets = "all x:set A,y:some A | x.r in y";
        matched(sets, "all x:set A,y:lone A | after (x.r in y)", 1, 2, 11, false);
        matched(sets, "all x:some A,y:lone A | after (x.r in y)", 1, 1, 11, false);
        matched("all x:set A,y:A,z:lone A | x.r in y+z",
                "all u:A,v:set A,w:some A | once (u.r in v+w)", 1, 2, 15, false);
        matched("all w:lone A,v:lone A,u:A | v.r in w+u",
                "all v:lone A,w:lone A,u:set A | once (v.r in w+u)", 1, 1, 15, false);

        excluded(mixed, "all x:A,y:set x | after (x.r=y)");
        excluded(mixed, "all x:B,y:set B | after (x.r=y)");
        excluded(mixed, "all x:A,y:set (A-B) | after (x.r=y)");
        excluded(mixed, "some x:A,y:set A | after (x.r=y)");
        excluded(mixed, "all disj x,y:A | after (x.r=y)");
        excluded(mixed, "all x:A,y:set A | after (some z:A | x.r=y+z)");
        excluded(mixed, "all x:A,y:set A,z:lone A | after (x.r in y+z)");
        System.out.println("Cross-phase declaration presentations passed for both scorers and both directions");
    }
}
