package is.fivefivefive.CanDis;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import org.json.JSONArray;
import org.json.JSONObject;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import parser.ast.nodes.ModelUnit;
import parser.util.AlloyUtil;

/** Natural shard 1017 pairs where the projected middle File binder has no matrix occurrence. */
public final class TwoSidedDeclarationReplayTest {
    private static final Path ROOT = Path.of("classified-data/trash_fol");
    private static final List<String> SUBMISSIONS = List.of("both/EBDKs4XdyWig48pJE", "both/3HjGexsTF3HxnTNwj",
            "both/uN4m879JC5XRTR7vQ", "both/y9os8F7my3FGdLZ2d", "over/ohn4d4DmXNyP2Yfhj", "under/e2QqKTdjE98tCQ3uE");

    private record Edit(String kind, String source, String target, int cost) {
        Edit reverse() { return new Edit(kind.equals("delete") ? "insert" : kind, target, source, cost); }
    }

    private static final List<Edit> PAID = List.of(new Edit("node", "$/0", "$/0", 1),
            new Edit("node", "$/0/0", "$/0/0", 1), new Edit("delete", "$/0/1", null, 5),
            new Edit("node", "$/0/2", "$/0/1", 1), new Edit("node", "$/0/2/0", "$/0/1/0", 1),
            new Edit("delete", "$/0/2/0/0", null, 1), new Edit("delete", "$/0/2/0/1", null, 1));

    private static Canonical.Prepared prepare(String id) {
        var module = AlloyUtil.compileAlloyModule(ROOT.resolve(id + "_inv9.als").toString());
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of("inv9"), module);
        visitor.visit(new ModelUnit(null, module), null);
        return Canonical.prepare(visitor.getForest().get(visitor.getForestId("inv9")));
    }

    private static JSONObject component(JSONObject report, String arm) {
        return report.getJSONObject(arm).getJSONObject("declarationSlice").getJSONArray("components")
                .getJSONObject(arm.equals("fast") ? 0 : 1);
    }

    private static void check(boolean condition, String message) {
        if (!condition) throw new AssertionError(message);
    }

    private static void checkDirection(Canonical.Prepared left, Canonical.Prepared right, boolean reverse, boolean forgeryControls) {
        var fast = CanonicalRepairTraces.fast(left, right);
        var certified = CanonicalRepairTraces.certified(CanonicalAlloyPipeline.prepare(left), CanonicalAlloyPipeline.prepare(right));
        var result = NativeOperationComparison.compare(left, right, fast, certified);
        check(result.status() == NativeOperationComparison.Status.MATCHED, result.reason());
        var evidence = result.evidence();
        var report = evidence.getJSONObject("diagnostic");
        var actions = evidence.getJSONArray("fastActions");
        check(actions.length() == 15 && actions.similar(evidence.getJSONArray("certifiedActions")), "Native ordered actions");
        var paid = new ArrayList<Edit>();
        for (Object item : actions) {
            var action = (JSONObject) item;
            if (action.getInt("cost") > 0) {
                check(action.getString("stage").equals("matrix"), "Paid declaration or temporal edit");
                paid.add(new Edit(action.getString("kind"), action.optString("source", null), action.optString("target", null), action.getInt("cost")));
            }
        }
        check(paid.equals(reverse ? PAID.stream().map(Edit::reverse).toList() : PAID), "Paid matrix path " + paid);
        for (String arm : List.of("fast", "certified")) {
            var nativeTrace = report.getJSONObject(arm);
            check(nativeTrace.getInt("distance") == 11 && nativeTrace.getInt("quantifierDistance") == 0
                    && nativeTrace.getInt("matrixDistance") == 11 && nativeTrace.getInt("temporalDistance") == 0, arm + " component scores");
            var component = component(report, arm);
            var order = component.getJSONObject("connectingPermutation");
            var sparse = new JSONArray(List.of(0, 2, 1));
            var dense = new JSONArray(List.of(1, 2, 0));
            check(order.getJSONArray("source").similar(reverse ? sparse : dense)
                    && order.getJSONArray("target").similar(reverse ? dense : sparse), arm + " original declaration order");
            var receipt = component.getJSONObject("receipt");
            check(receipt.getJSONArray("operations").length() == 3 && receipt.getInt("cost") == 0, "Three declaration keeps");
            var completion = receipt.getJSONObject("matrixCorrespondenceCompletion");
            var absent = completion.getJSONArray("absencePremises");
            check(absent.length() == 1 && absent.getJSONObject(0).getBoolean("sourceAbsent") == reverse
                    && absent.getJSONObject(0).getBoolean("targetAbsent") != reverse
                    && completion.getBoolean("matrixActionsUnchanged") && completion.getInt("replayedMatrixCost") == 11,
                    arm + " absence on the endpoint that projected out the middle column");
            if (forgeryControls) {
                var oneSided = new JSONObject(report.toString());
                component(oneSided, arm).getJSONObject("connectingPermutation").put("source", new JSONArray(List.of(0, 1, 2)));
                check(NativeOperationComparison.compareCaptured(left, right, oneSided).status() == NativeOperationComparison.Status.INVALID_REPLAY,
                        "A one-sided permutation cannot attest the observed coordinates");
                var foreign = new JSONObject(report.toString());
                component(foreign, arm).getJSONObject("connectingPermutation").getJSONObject("targetPresentation")
                        .getJSONArray("adjacentExchanges").getJSONObject(0).getJSONObject("left").put("sourceOccurrence", "foreign");
                check(NativeOperationComparison.compareCaptured(left, right, foreign).status() == NativeOperationComparison.Status.INVALID_REPLAY,
                        "A substituted original owner cannot authorize an exchange");
                var empty = new JSONObject(report.toString());
                empty.getJSONObject(arm).getJSONObject("declarationSlice").put("components", new JSONArray());
                check(NativeOperationComparison.compareCaptured(left, right, empty).status() == NativeOperationComparison.Status.INVALID_REPLAY,
                        "Three original declarations cannot have an empty receipt");
                var falseAbsence = new JSONObject(report.toString());
                component(falseAbsence, arm).getJSONObject("receipt").getJSONObject("matrixCorrespondenceCompletion")
                        .getJSONArray("absencePremises").getJSONObject(0).put("sourceAbsent", !reverse);
                check(NativeOperationComparison.compareCaptured(left, right, fast, certified, falseAbsence).status()
                        == NativeOperationComparison.Status.INVALID_REPLAY, "Changed selected absence premise");
            }
        }
    }

    public static void main(String[] args) {
        var reference = prepare("correct/k3purQSg2d7qhSdzL");
        for (String id : SUBMISSIONS) {
            var candidate = prepare(id);
            boolean forgeryControls = id.equals(SUBMISSIONS.get(0));
            // Exercise the current predicate extraction in both directions.
            for (boolean reverse : List.of(false,true)) {
                var left = reverse ? reference : candidate;
                var right = reverse ? candidate : reference;
                var fast = CanonicalRepairTraces.fast(left,right);
                var certified = CanonicalRepairTraces.certified(CanonicalAlloyPipeline.prepare(left),
                        CanonicalAlloyPipeline.prepare(right));
                var checked = NativeOperationComparison.compare(left,right,fast,certified);
                check(checked.status() == NativeOperationComparison.Status.MATCHED
                        && fast.distance() == certified.distance() && fast.distance() > 0,
                        "Normalized ordered replay " + id + " " + checked.reason());
            }
            // The fixed 15-action witness concerns the three declared binders.
            // Keep the complete path and every forgery control on that source.
            checkDirection(candidate.originalRoot(), reference.originalRoot(), false, forgeryControls);
            checkDirection(reference.originalRoot(), candidate.originalRoot(), true, forgeryControls);
        }
        System.out.println("TwoSidedDeclarationReplayTest passed six source pairs in both directions");
    }
}
