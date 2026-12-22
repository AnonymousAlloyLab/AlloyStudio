package is.fivefivefive.CanDis;

import java.util.Arrays;
import java.util.List;
import org.json.JSONObject;
import org.json.JSONArray;
import is.fivefivefive.CanDis.core.FlatPaidDeclarationPresentations;

/** Source-slot edit costs and ordered native witnesses for counted and disjoint declarations. */
public final class FlatGroupedMultiplicityTest {
    private static final String MODEL = "sig A { r, s: set A } sig B in A {} ";
    private static int checks;

    private static void check(boolean value, String message) {
        checks++;
        if (!value) throw new AssertionError(message);
    }

    private static NativeOperationComparisonTest.Pair separate(String source, String target) throws Exception {
        var a = NativeOperationComparisonTest.pair(MODEL + "pred lhs { " + source + " }", "lhs", "lhs");
        var b = NativeOperationComparisonTest.pair(MODEL + "pred rhs { " + target + " }", "rhs", "rhs");
        return new NativeOperationComparisonTest.Pair(a.left(), b.left(), a.exactLeft(), b.exactLeft());
    }

    private static void verify(String source, String target, int declarations, int matrix, boolean checkContexts) throws Exception {
        var pair = separate(source, target);
        var reverse = new NativeOperationComparisonTest.Pair(pair.right(), pair.left(), pair.exactRight(), pair.exactLeft());
        for (var p : List.of(pair, reverse)) {
            var fast = Canonical.distanceBreakdown(p.left(), p.right());
            var certified = CanonicalAlloyPipeline.distanceEvaluation(p.exactLeft(), p.exactRight());
            int[] f = {fast.distance(), fast.temporalDistance(), fast.quantifierDistance(), fast.matrixDistance()};
            int[] c = {certified.distance(), certified.temporalDistance(), certified.quantifierDistance(), certified.matrixDistance()};
            int[] expected = {declarations + matrix, 0, declarations, matrix};
            check(Arrays.equals(f, expected) && Arrays.equals(c, expected), "independent component costs " + Arrays.toString(f) + "/" + Arrays.toString(c));
            var result = NativeOperationComparisonTest.compare(p).bindScanCosts(f, c);
            check(result.status() == NativeOperationComparison.Status.MATCHED, "ordered native replay: " + result.reason());
            var evidence = result.evidence();
            check(evidence.getBoolean("scanCostBindingChecked") && evidence.getBoolean("fixedChoiceReplaysChecked")
                    && evidence.getBoolean("sourceCertificatesChecked") && evidence.getBoolean("endpointCorrespondenceChecked")
                    && evidence.getJSONArray("fastActions").similar(evidence.getJSONArray("certifiedActions")), "replay bound to both source and numeric selections");
            var report = evidence.getJSONObject("diagnostic");
            check(NativeOperationComparison.compareCaptured(p.left(), p.right(), report).status() == NativeOperationComparison.Status.MATCHED,
                    "independent replay from original prepared endpoints");
            if (checkContexts) {
                for (String arm : List.of("fast", "certified")) {
                    var changed = new JSONObject(report.toString());
                    changed.getJSONObject(arm).getJSONArray("sourceBindingContexts").getJSONObject(0).getJSONArray("bindings").remove(0);
                    check(NativeOperationComparison.compareCaptured(p.left(), p.right(), changed).status() == NativeOperationComparison.Status.INVALID_REPLAY,
                            "dropped authoritative source binding: " + arm);
                }
            }
        }
    }

    private static void rejectUnpaidExchange(String left, String right, List<Integer> forgedOrder) throws Exception {
        var pair = separate(left, right);
        var reverse = new NativeOperationComparisonTest.Pair(pair.right(), pair.left(), pair.exactRight(), pair.exactLeft());
        for (var p : List.of(pair, reverse)) {
            var fast = CanonicalRepairTraces.fast(p.left(), p.right());
            var certified = CanonicalRepairTraces.certified(p.exactLeft(), p.exactRight());
            var f = Canonical.distanceBreakdown(p.left(), p.right());
            var c = CanonicalAlloyPipeline.distanceEvaluation(p.exactLeft(), p.exactRight());
            var comparison = NativeOperationComparison.compare(p.left(), p.right(), fast, certified).bindScanCosts(
                    new int[]{f.distance(), f.temporalDistance(), f.quantifierDistance(), f.matrixDistance()},
                    new int[]{c.distance(), c.temporalDistance(), c.quantifierDistance(), c.matrixDistance()});
            check(fast.distance() == 3 && fast.quantifierDistance() == 1 && fast.matrixDistance() == 2
                    && certified.distance() == 3 && certified.quantifierDistance() == 1 && certified.matrixDistance() == 2,
                    "a paid edit in another slot cannot exchange the two retained declarations");
            check(comparison.status() == NativeOperationComparison.Status.MATCHED
                    && comparison.evidence().getBoolean("scanCostBindingChecked"),
                    "ordered paid native programs: " + comparison.reason());
            var purchase = new JSONObject().put("sourcePhase", 0).put("targetPhase", 0)
                    .put("sourceOriginalOrdinals", new JSONArray()).put("targetOriginalOrdinals", new JSONArray(forgedOrder));
            for (String arm : List.of("fast", "certified")) {
                var trace = arm.equals("fast") ? fast : certified;
                var program = trace.json();
                check(trace.replay(program) == trace.distance() && !program.has("selectedPaidDeclarationPresentation"),
                        "original fixed choice unexpectedly selected an unpaid presentation: " + arm);
                program.put("selectedPaidDeclarationPresentation", purchase);
                boolean rejected = false;
                try { trace.replay(program); } catch (IllegalArgumentException expected) { rejected = expected.getMessage().contains("presentation"); }
                check(rejected, "fixed-choice replay accepted an unfunded exchange: " + arm);
                var report = comparison.evidence().getJSONObject("diagnostic");
                report.getJSONObject(arm).put("selectedPaidDeclarationPresentation", purchase);
                check(NativeOperationComparison.compareCaptured(p.left(), p.right(), report).status() == NativeOperationComparison.Status.INVALID_REPLAY,
                        "endpoint replay accepted an unfunded exchange: " + arm);
            }
        }
    }

    private static void rejectSplitGroup(String left, String right) throws Exception {
        var p = separate(left, right);
        var a = p.left().normalizedForms().get(0);
        var b = p.right().normalizedForms().get(0);
        var choices = FlatPaidDeclarationPresentations.candidates(a, b);
        check(!choices.isEmpty(), "missing whole-block presentations");
        for (var c : choices) {
            for (var order : List.of(c.sourceOriginalOrdinals(), c.targetOriginalOrdinals()))
                check(order.isEmpty() || Math.abs(order.indexOf(0) - order.indexOf(1)) == 1, "split disjoint block: " + order);
        }
        var report = NativeOperationComparisonTest.compare(p).evidence().getJSONObject("diagnostic");
        for (String arm : List.of("fast", "certified")) {
            var forged = new JSONObject(report.toString());
            var presentation = forged.getJSONObject(arm).getJSONObject("selectedPaidDeclarationPresentation");
            presentation.put("sourceOriginalOrdinals", new JSONArray(List.of(0, 2, 1)));
            check(NativeOperationComparison.compareCaptured(p.left(), p.right(), forged).status() == NativeOperationComparison.Status.INVALID_REPLAY,
                    "accepted split group in " + arm);
        }
    }

    private static void unchangedProduct(String left, String right, int matrix, int barrier, int moved) throws Exception {
        var pair = separate(left, right);
        var reverse = new NativeOperationComparisonTest.Pair(pair.right(), pair.left(), pair.exactRight(), pair.exactLeft());
        for (var p : List.of(pair, reverse)) {
            var fast = Canonical.distanceBreakdown(p.left(), p.right());
            var cert = CanonicalAlloyPipeline.distanceEvaluation(p.exactLeft(), p.exactRight());
            var result = NativeOperationComparisonTest.compare(p).bindScanCosts(
                    new int[]{fast.distance(), fast.temporalDistance(), fast.quantifierDistance(), fast.matrixDistance()},
                    new int[]{cert.distance(), cert.temporalDistance(), cert.quantifierDistance(), cert.matrixDistance()});
            check(result.status() == NativeOperationComparison.Status.MATCHED && fast.distance() == matrix
                    && fast.matrixDistance() == matrix && cert.distance() == matrix, "same-scope unpaid renaming");
            for (String arm : List.of("fast", "certified")) {
                var report = result.evidence().getJSONObject("diagnostic");
                var receipt = report.getJSONObject(arm).getJSONObject("declarationSlice").getJSONArray("components")
                        .getJSONObject(arm.equals("fast") ? 0 : 1).getJSONObject("connectingPermutation");
                var swaps = receipt.getJSONObject("sourcePresentation").getJSONArray("adjacentExchanges");
                check(swaps.length() == 1 && swaps.getJSONObject(0).getJSONObject("left").getString("cardinality").equals("SET"),
                        "missing source-issued non-singleton exchange");
                swaps.getJSONObject(0).getJSONObject("left").put("sourceOccurrence", "foreign");
                check(NativeOperationComparison.compareCaptured(p.left(), p.right(), report).status() == NativeOperationComparison.Status.INVALID_REPLAY,
                        "substituted sibling source occurrence: " + arm);
            }
            var bindings = p.exactLeft().repairView().phases().get(0).bindings();
            var ids = bindings.stream().map(q -> Integer.toString(q.coordinate())).toList();
            int[] forged = java.util.stream.IntStream.range(0, bindings.size()).toArray();
            forged[barrier] = moved;
            forged[moved] = barrier;
            boolean rejected = false;
            try {
                is.fivefivefive.CanDis.metric.DeclarationPresentation.evidence(bindings, ids, forged, true);
            } catch (IllegalArgumentException expected) {
                rejected = expected.getMessage().contains("Unproved prefix exchange");
            }
            check(rejected, "a zero-charge sibling exchange crossed the rigid quantifier");
        }
    }

    private static void preserveTiedProgram(String left, String right) throws Exception {
        var pair = separate(left, right);
        var reverse = new NativeOperationComparisonTest.Pair(pair.right(), pair.left(), pair.exactRight(), pair.exactLeft());
        for (var p : List.of(pair, reverse)) {
            var result = NativeOperationComparisonTest.compare(p);
            check(result.status() == NativeOperationComparison.Status.MATCHED, "tied source-valid selection");
            for (String arm : List.of("fastActions", "certifiedActions")) {
                var actions = result.evidence().getJSONArray(arm);
                var expected = List.of(2, 0, 1);
                var paid = new java.util.ArrayList<Integer>();
                int orders = 0;
                for (int i = 0; i < actions.length(); i++) {
                    var action = actions.getJSONObject(i);
                    if (action.getString("stage").equals("declarationPermutation")) {
                        orders++;
                        check(new JSONArray(expected).similar(action.getJSONArray("source"))
                                && new JSONArray(expected).similar(action.getJSONArray("target")), "changed tied original declaration order");
                    }
                    if (action.getString("stage").equals("declaration") && action.getInt("cost") > 0) {
                        check(action.getInt("source") == action.getInt("target"), "changed paid diagonal on a score tie");
                        paid.add(action.getInt("source"));
                    }
                }
                check(orders == 1 && paid.equals(expected), "changed tied paid-action sequence");
            }
        }
    }

    public static void main(String[] args) throws Exception {
        String allOne = "all disj x,z: one A, y: one A | (x.r = y) and z.r=x";
        String nonunit = "all disj x,z: one A, y: set A | (x.r = y) and z.r=x";
        verify(allOne, "all disj a,c: one A, b: set A | (a.r = b) and c.r=a", 1, 0, true);
        verify(nonunit, nonunit.replace("x,z: one", "x,z: set"), 2, 0, true);
        verify("one x: lone A, y: some A | x.r=y", "all x: one A, y: one A | y.r=x", 2, 0, false);
        verify("one x: lone A, y: some A | y.r=x", "one x: set A, y: lone A | x.r=y", 2, 1, false);
        verify("one x: set A, y: set A | y.r=x", "all x: one A, y: set A | x.r=y", 2, 0, false);
        verify(allOne, "all disj x,z: lone A, y: some A | (x.r=y) and z.r=x", 3, 0, true);
        String reversed = "all disj x,z: set A, y: lone A | (y.r=x) and z.r=x";
        verify(allOne, reversed, 3, 1, false);
        verify("all disj x,z: set A, y: set A | (x.r=y) and z.r=x", "all x: one A, y: set A | x.r=y", 2, 11, false);
        rejectSplitGroup(allOne, reversed);
        rejectUnpaidExchange("all disj x,z:lone A, y:one A | x.r=y and z.r=x",
                "all disj x,z:lone A, y:set A | z.r=y and x.r=z", List.of(1, 0, 2));
        rejectUnpaidExchange("one y:A | all x:set A,z:set A | x.r=y and z.r=x",
                "lone y:A | all x:set A,z:set A | z.r=y and x.r=z", List.of(0, 2, 1));
        String nested = "all x:set A,y:set A | lone z:A | all w:one A | x.r=y and w.s=z";
        String edit = nested.replace("w:one", "w:set");
        rejectUnpaidExchange(nested, edit.replace("x.r=y", "y.r=x"), List.of(1, 0, 2, 3));
        unchangedProduct("one y:A | all x:set A,z:set A | x.r=y and z.r=x",
                "one y:A | all x:set A,z:set A | z.r=y and x.r=z", 0, 0, 1);
        unchangedProduct(nested.replace("x.r=y", "y.r=x"), nested.replace("x.r=y", "x.s=y"), 1, 2, 0);
        verify(nested, edit, 1, 0, false);
        verify(allOne, nonunit.replace("disj x,z", "x,z"), 2, 2, false);
        verify(allOne, nonunit.replace("z.r=x", "x.r=z"), 1, 1, false);
        verify("one x: set A, y: one A | x.r=y", "one x: one A, y: set A | x.r=y", 2, 0, false);
        var dependent = separate(allOne, nonunit.replace("y: set A", "y: set x"));
        check(FlatPaidDeclarationPresentations.candidates(dependent.left().normalizedForms().get(0), dependent.right().normalizedForms().get(0)).isEmpty(),
                "disjoint declaration movement across a dependent source domain");
        preserveTiedProgram(allOne, "all disj x,z: set A, y: set A | (x.r=y) and z.r=x");
        System.out.println("FlatGroupedMultiplicityTest: " + checks + " checks passed");
    }
}
