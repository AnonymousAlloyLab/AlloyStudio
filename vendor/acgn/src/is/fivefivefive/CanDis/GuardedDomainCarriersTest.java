package is.fivefivefive.CanDis;

import is.fivefivefive.CanDis.core.CanonicalDistance;
import is.fivefivefive.CanDis.core.EGraphNode;
import is.fivefivefive.CanDis.core.GuardedDomainCarriers;
import is.fivefivefive.CanDis.core.NormalForm;
import java.util.ArrayList;
import java.util.List;
import org.json.JSONArray;
import org.json.JSONObject;

/** A sorted carrier stays attached to the original range and its selected matrix guard. */
public final class GuardedDomainCarriersTest {
    private static int checks;

    private static void check(boolean value, String why) {
        checks++;
        if (!value) throw new AssertionError(why);
    }

    private static NativeOperationComparisonTest.Pair pair(String left, String right) throws Exception {
        return NativeOperationComparisonTest.pair("sig A { r,s:set A } pred p { " + left
                + " } pred q { " + right + " }", "p", "q");
    }

    private static EGraphNode guard(NormalForm form) {
        var path = GuardedDomainCarriers.slots(form).getJSONObject(1).getString("path").split("/");
        var node = form.getMatrixEGraph();
        for (int i = 2; i < path.length; i += 2) node = node.getChildren().get(Integer.parseInt(path[i]));
        return node;
    }

    private static void checkSource(NormalForm flat, NormalForm dependent, NormalForm foreign) throws Exception {
        var issued = guard(dependent);
        var issuer = EGraphNode.class.getDeclaredField("domainGuardOrigin");
        issuer.setAccessible(true);
        var saved = issuer.get(issued);
        var foreignIssuer = issuer.get(guard(foreign));
        try {
            issuer.set(issued, null);
            check(!GuardedDomainCarriers.admits(flat, dependent), "unissued membership");
            issuer.set(issued, foreignIssuer);
            check(!GuardedDomainCarriers.admits(flat, dependent), "membership from a separately parsed module");
        } finally {
            issuer.set(issued, saved);
        }
        var root = NormalForm.class.getDeclaredField("matrixEGraphRoot");
        root.setAccessible(true);
        var original = root.get(dependent);
        try {
            root.set(dependent, flat.getMatrixEGraph());
            check(!GuardedDomainCarriers.admits(flat, dependent), "missing matrix guard with retained declaration domain");
        } finally {
            root.set(dependent, original);
        }
        check(GuardedDomainCarriers.admits(flat, dependent), "restored source guard");
    }

    private static void checkPair(NativeOperationComparisonTest.Pair pair, boolean reverse, int declarations, int matrix,
            JSONObject foreignDomains) {
        var a = reverse ? pair.right() : pair.left();
        var b = reverse ? pair.left() : pair.right();
        var ca = reverse ? pair.exactRight() : pair.exactLeft();
        var cb = reverse ? pair.exactLeft() : pair.exactRight();
        check(a.multiplicityOrderWith(b) == CanonicalDistance.MultiplicityOrder.GUARDED_CARRIERS, "guarded carrier order");
        var fast = CanonicalRepairTraces.fast(a, b);
        var cert = CanonicalRepairTraces.certified(ca, cb);
        var fs = Canonical.distanceBreakdown(a, b);
        var cs = CanonicalAlloyPipeline.distanceEvaluation(ca, cb);
        check(fs.quantifierDistance() == declarations && cs.quantifierDistance() == declarations
                && fs.matrixDistance() == matrix && cs.matrixDistance() == matrix, "original component costs");
        var result = NativeOperationComparison.compare(a, b, fast, cert);
        check(result.status() == NativeOperationComparison.Status.MATCHED, result.reason());
        var evidence = result.evidence();
        var guard = evidence.getJSONArray("guardedCarrierMatrixActions").getJSONObject(0);
        var side = reverse ? "source" : "target";
        check(guard.getInt("ordinal") == 1 && guard.getString("side").equals(side)
                && guard.getJSONArray("ownerOrdinals").similar(new JSONArray(List.of(0))), "original dependent owner");
        for (var arm : List.of("fast", "certified")) {
            var action = evidence.getJSONArray(arm + "Actions").getJSONObject(guard.getInt(arm + "Action"));
            check(action.getString("stage").equals("matrix") && action.getInt("cost") > 0
                    && action.getString(side).equals(guard.getString("matrixPath")), "selected guard edit");
            for (var mutation : List.of("owner", "guard path", "missing", "foreign", "payment", "matrix guard charge", "executable guard charge", "missing executable field", "ill-typed executable operation")) {
                var report = evidence.getJSONObject("diagnostic");
                var program = new JSONObject(report.getJSONObject(arm).toString());
                report = new JSONObject(report.toString()).put(arm, program);
                var domains = program.getJSONObject("guardedCarrierDomains");
                var slot = domains.getJSONArray(side).getJSONObject(1);
                switch (mutation) {
                    case "owner" -> slot.put("ownerOrdinals", new JSONArray(List.of(1)));
                    case "guard path" -> slot.put("path", "root/child/0");
                    case "missing" -> program.remove("guardedCarrierDomains");
                    case "foreign" -> domains.put(side, foreignDomains.getJSONArray("target"));
                    case "payment" -> program.put(arm.equals("fast") ? "selectedPaidDeclarationCorrespondence"
                            : "selectedQuantifierCorrespondence", new JSONObject().put("9", "8"));
                    case "ill-typed executable operation" -> program.getJSONArray("phases").getJSONObject(0)
                            .getJSONObject("program").getJSONArray("operations").put(0, 42);
                    case "missing executable field" -> program.getJSONArray("phases").getJSONObject(0)
                            .getJSONObject("program").remove("schema");
                    case "executable guard charge" -> {
                        String polarity = slot.getString("opcode");
                        var ops = program.getJSONArray("phases").getJSONObject(0).getJSONObject("program").getJSONArray("operations");
                        boolean found = false;
                        for (Object item : ops) {
                            var op = (JSONObject) item;
                            var payload = op.optJSONObject(reverse ? "before" : "after");
                            if (payload != null && new JSONArray(payload.getString("head")).getString(0).equals(polarity)
                                    && op.getInt("cost") > 0) {
                                op.put("cost", 0);
                                found = true;
                                break;
                            }
                        }
                        check(found, "fixture contains charged native guard");
                    }
                    case "matrix guard charge" -> program.getJSONArray("phases").getJSONObject(0)
                            .getJSONObject("receipt").put("cost", matrix + 1);
                }
                var nativeTrace = arm.equals("fast") ? fast : cert;
                boolean rejected = false;
                try { nativeTrace.replay(program); } catch (IllegalArgumentException expected) { rejected = true; }
                check(rejected, arm + " replay accepted " + mutation);
                var status = NativeOperationComparison.compareCaptured(a, b, report).status();
                check(status == NativeOperationComparison.Status.INVALID_REPLAY, arm + " comparison accepted " + mutation + ": " + status);
            }
        }
    }

    private static void explicitMembership() throws Exception {
        var p = pair("all x:set A, y:lone x.r | y.r=x and y not in x.r", "all x:one A, y:set A | x.r=y");
        var form = p.left().normalizedForms().get(0);
        var issued = guard(form);
        var fast = CanonicalRepairTraces.fast(p.left(), p.right());
        var cert = CanonicalRepairTraces.certified(p.exactLeft(), p.exactRight());
        var result = NativeOperationComparison.compare(p.left(), p.right(), fast, cert);
        check(result.status() == NativeOperationComparison.Status.MATCHED, "genuine guard alongside explicit membership");
        var evidence = result.evidence();
        var path = evidence.getJSONArray("guardedCarrierMatrixActions").getJSONObject(0).getString("matrixPath");
        var matrix = cert.projectedView(true).phases().get(0).matrix();
        for (String index : path.split("/")) if (!index.equals("$")) matrix = matrix.children().get(Integer.parseInt(index));
        check(matrix.children().get(0).originalVariableSource() == issued.getChildren().get(0), "projected original guard read");
        var pending = new ArrayList<EGraphNode>();
        pending.add(form.getMatrixEGraph());
        var explicit = (EGraphNode) null;
        for (int i = 0; i < pending.size(); i++) {
            var node = pending.get(i);
            if (node.getOpcode() == issued.getOpcode() && node != issued) {
                check(explicit == null, "unique explicit membership in fixture");
                explicit = node;
            }
            pending.addAll(node.getChildren());
        }
        check(explicit != null && explicit.getChildren().get(0) != issued.getChildren().get(0), "distinct explicit read");
        for (String arm : List.of("fast", "certified")) {
            var report = new JSONObject(evidence.getJSONObject("diagnostic").toString());
            report.getJSONObject(arm).getJSONObject("guardedCarrierDomains").getJSONArray("source")
                    .getJSONObject(1).put("occurrence", explicit.getSourceOccurrenceLineage());
            check(NativeOperationComparison.compareCaptured(p.left(), p.right(), report).status()
                    == NativeOperationComparison.Status.INVALID_REPLAY, "explicit membership impersonating the guard");
        }
    }

    private static void dependentRangeEdit() throws Exception {
        String body = " | z.s=x and some x.r and some y.r and some w.r and some z.r";
        var p = pair("all x:one A,y:set x.r,w:set x.s,z:one y+w" + body,
                "all x:lone A,y:some x.r,w:lone x.s,z:some x+w" + body);
        for (boolean reverse : List.of(false, true)) {
            var a = reverse ? p.right() : p.left();
            var b = reverse ? p.left() : p.right();
            var fast = CanonicalRepairTraces.fast(a, b);
            var cert = CanonicalRepairTraces.certified(reverse ? p.exactRight() : p.exactLeft(),
                    reverse ? p.exactLeft() : p.exactRight());
            var result = NativeOperationComparison.compare(a, b, fast, cert);
            check(result.status() == NativeOperationComparison.Status.MATCHED, result.reason());
            var guards = result.evidence().getJSONArray("guardedCarrierMatrixActions");
            check(guards.length() == 6, "three retained guards per endpoint");
            for (var trace : List.of(fast, cert)) {
                var receipt = trace.json();
                check(trace.replay(receipt) == 5 && trace.quantifierDistance() == 4 && trace.matrixDistance() == 1,
                        "four multiplicities and one union owner");
                var source = receipt.getJSONObject("guardedCarrierDomains").getJSONArray("source");
                var target = receipt.getJSONObject("guardedCarrierDomains").getJSONArray("target");
                var original = source.getJSONObject(3).getJSONArray("ownerOrdinals");
                check(original.toList().equals(reverse ? List.of(0, 2) : List.of(1, 2)),
                        "union reads the original dependent owners");
                source.getJSONObject(3).put("ownerOrdinals", target.getJSONObject(3).getJSONArray("ownerOrdinals"));
                boolean rejected = false;
                try { trace.replay(receipt); }
                catch (is.fivefivefive.CanDis.metric.ReplayValidationException invalid) { rejected = true; }
                check(rejected, "source union guard cannot use the edited target owner");
            }
        }
    }

    private static void relationalUnionGuards() throws Exception {
        String body = " | z.s=x and some x.r and some y.r and some w.r and some z.r";
        String left = "all x:one A,y:one x.r,w:one x.s,z:one (y+w)" + body;
        for (boolean repeated : List.of(false, true)) {
            String range = repeated ? "w+w" : "w+y";
            var p = pair(left, "all x:set A,y:set x.r,w:set x.s,z:set (" + range + ")" + body);
            var result = NativeOperationComparisonTest.compare(p);
            check(result.status() == NativeOperationComparison.Status.MATCHED, result.reason());
            var receipt = result.evidence().getJSONObject("diagnostic");
            for (String arm : List.of("fast", "certified")) {
                var trace = receipt.getJSONObject(arm);
                check(trace.getInt("quantifierDistance") == 4 && trace.getInt("matrixDistance") == (repeated ? 3 : 0),
                        "uniform multiplicity edits with a reordered or idempotent union");
                var last = trace.getJSONObject("guardedCarrierDomains").getJSONArray("target").getJSONObject(3);
                check(last.getJSONArray("ownerOrdinals").toList().equals(repeated ? List.of(2, 2) : List.of(2, 1)),
                        "retain original order and repetition in the source receipt");
            }
        }
    }

    public static void main(String[] args) throws Exception {
        String left = "all x:one A, y:set A | x.r=y";
        String right = "all x:set A, y:lone x.s | y.r=x";
        var p = pair(left, right);
        var foreign = pair(left, right);
        var foreignDomains = GuardedDomainCarriers.certificate(foreign.left().normalizedForms().get(0), foreign.right().normalizedForms().get(0));
        checkSource(p.left().normalizedForms().get(0), p.right().normalizedForms().get(0), foreign.right().normalizedForms().get(0));
        checkPair(p, false, 1, 11, foreignDomains);
        checkPair(p, true, 1, 11, foreignDomains);
        explicitMembership();
        dependentRangeEdit();
        relationalUnionGuards();
        var existential = pair("some x:one A, y:set A | x.r=y", "some u:one A, v:set u | u.r=v");
        checkPair(existential, false, 0, 9, foreignDomains);
        checkPair(existential, true, 0, 9, foreignDomains);
        var three = pair("all x:one A, y:set A, z:lone A | x.r=y+z", "all x:one A, y:set A, z:lone x+y | x.r=y+z");
        var proof = GuardedDomainCarriers.certificate(three.left().normalizedForms().get(0), three.right().normalizedForms().get(0));
        check(proof != null && proof.getJSONArray("target").getJSONObject(2).getJSONArray("ownerOrdinals")
                .similar(new JSONArray(List.of(0, 1))), "two distinct owners of a retained union domain");
        for (String[] expressions : List.of(
                new String[]{left, "all x:one A, y:set A | y in x and x.r=y"},
                new String[]{right, "all x:set A, y:lone x.r | y.r=x"},
                new String[]{"some x:lone A, y:one A, z:set A | x.r=y and y.s=z",
                        "some x:some A, y:one x, z:one A | x.r=y and y.s=z"},
                new String[]{left, "all x:one A | some y:set x | x.r=y"},
                new String[]{left, "all x:one A, y:set x | one z:A | z.r=x+y"})) {
            var control = pair(expressions[0], expressions[1]);
            check(!GuardedDomainCarriers.admits(control.left().normalizedForms().get(0),
                    control.right().normalizedForms().get(0)), "unlicensed range change");
        }
        System.out.println("Guarded domain carrier checks passed: " + checks);
    }
}
