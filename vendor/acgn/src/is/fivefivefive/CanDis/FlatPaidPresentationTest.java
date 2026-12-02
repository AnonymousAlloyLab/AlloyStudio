package is.fivefivefive.CanDis;

import is.fivefivefive.CanDis.core.FlatPaidDeclarationPresentations;
import java.util.List;
import org.json.JSONObject;

/** Paid alignment at independent binders and the limits imposed by their surrounding scopes. */
public final class FlatPaidPresentationTest {
    private static void require(boolean value, String reason) {
        if (!value) throw new AssertionError(reason);
    }

    private static NativeOperationComparisonTest.Pair pair(String left, String right) throws Exception {
        return NativeOperationComparisonTest.pair("sig A { r,s: set A } sig B in A {} pred p { " + left
                + " } pred q { " + right + " }", "p", "q");
    }

    private static void check(String left, String right, int declarations, int matrix, boolean alternate) throws Exception {
        var p = pair(left, right);
        var f = Canonical.distanceBreakdown(p.left(), p.right());
        var c = CanonicalAlloyPipeline.distanceEvaluation(p.exactLeft(), p.exactRight());
        int[] fast = {f.distance(), f.temporalDistance(), f.quantifierDistance(), f.matrixDistance()};
        int[] certified = {c.distance(), c.temporalDistance(), c.quantifierDistance(), c.matrixDistance()};
        int[] expected = {declarations + matrix, 0, declarations, matrix};
        require(java.util.Arrays.equals(fast, expected) && java.util.Arrays.equals(certified, expected), left + " -> " + right);
        var result = NativeOperationComparisonTest.compare(p).bindScanCosts(fast, certified);
        require(result.status() == NativeOperationComparison.Status.MATCHED, result.reason());
        var evidence = result.evidence();
        require(evidence.getBoolean("fixedChoiceReplaysChecked") && evidence.getBoolean("sourceCertificatesChecked")
                && evidence.getBoolean("endpointCorrespondenceChecked"), "missing native evidence");
        if (alternate) {
            for (var arm : List.of("fast", "certified")) {
                var report = new JSONObject(evidence.getJSONObject("diagnostic").toString());
                var selection = report.getJSONObject(arm).getJSONObject("selectedPaidDeclarationPresentation");
                selection.put("sourcePhase", 3);
                require(NativeOperationComparison.compareCaptured(p.left(), p.right(), report).status()
                        == NativeOperationComparison.Status.INVALID_REPLAY, "foreign owner phase accepted by " + arm);
            }
        }
    }

    private static void both(String left, String right, int declarations, int matrix, boolean alternate) throws Exception {
        check(left, right, declarations, matrix, alternate);
        check(right, left, declarations, matrix, alternate);
    }

    private static void noAlternate(String left, String right) throws Exception {
        var p = pair(left, right);
        require(FlatPaidDeclarationPresentations.candidates(p.left().normalizedForms().get(0),
                p.right().normalizedForms().get(0)).isEmpty(), "inadmissible flat presentation for " + left);
    }

    public static void main(String[] args) throws Exception {
        both("all x: one A, y: one A | x.r=y", "all x: set A, y: set A | y.r=x", 2, 0, false);
        both("some x: one B, y: one A | x.r=y", "some u: set B, v: set A | u.r=v", 2, 0, false);
        String local = " | (x.r=y) and (one z:A | z.r=x and z.s=y)";
        both("all x:set A, y:lone A" + local, "all x:set A, y:set A" + local, 1, 0, true);
        both("all x:set A | one z:A | all y:lone A | x.r=y and z.s=x", "all x:set A, y:lone A | x.r=y", 1, 11, true);
        String rigid = " | x.r=y and z.s=x";
        noAlternate("one z:A | all x:set A, y:lone x.r" + rigid, "one z:A | all x:set A, y:set x.r" + rigid);
        noAlternate("one z:A | all x:set A, y:lone (A-B)" + rigid, "one z:A | all x:set A, y:set (A-B)" + rigid);
        noAlternate("all x:set A | one z:A | all y:lone A" + rigid, "all x:set A | one z:A | all y:set A" + rigid);
        System.out.println("Flat paid declaration presentation controls passed in both directions");
    }
}
