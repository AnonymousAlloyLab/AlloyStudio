package is.fivefivefive.CanDis;

import is.fivefivefive.CanDis.core.BoundCallEvidence;
import is.fivefivefive.CanDis.core.CanonicalDistance;
import is.fivefivefive.CanDis.core.EGraphNode;
import is.fivefivefive.CanDis.core.NormalForm;
import java.util.ArrayDeque;
import java.util.List;

/** A charged parameter or a reordered union cannot supply evidence for a different call operand. */
public final class CallOperandReplayTest {
    private static void check(boolean condition, String message) {
        if (!condition) throw new AssertionError(message);
    }

    private static EGraphNode call(NormalForm f) {
        var pending = new ArrayDeque<EGraphNode>();
        pending.add(f.getMatrixEGraph());
        while (!pending.isEmpty()) {
            var node = pending.removeFirst();
            if (node.getOpcode() == EGraphNode.Opcode.CALL) return node;
            pending.addAll(node.getChildren());
        }
        throw new AssertionError("Missing call");
    }

    private static void replaceOperands(EGraphNode node, EGraphNode first, EGraphNode second) throws Exception {
        var field = EGraphNode.class.getDeclaredField("childClasses");
        field.setAccessible(true);
        field.set(node, List.of(first.getEClassRef(), second.getEClassRef()));
    }

    private static void test(String source, boolean union, int cost) throws Exception {
        var pair = NativeOperationComparisonTest.pair(source, "a", "b");
        var reverse = new NativeOperationComparisonTest.Pair(pair.right(), pair.left(), pair.exactRight(), pair.exactLeft());
        for (var direction : List.of(pair, reverse)) {
            var result = NativeOperationComparisonTest.compare(direction);
            NativeOperationComparisonTest.checkedMixedActions(direction, result);
            var report = result.evidence().getJSONObject("diagnostic");
            for (var arm : List.of("fast", "certified")) check(report.getJSONObject(arm).getInt("distance") == cost,
                    "Incorrect " + arm + " score for " + source);
        }
        var original = pair.left().normalizedForms().get(0);
        var validator = BoundCallEvidence.forReplay(original);
        var view = CanonicalDistance.prepare(List.of(original)).comparisonForms().get(0);
        var actual = call(view);
        check(validator.admits(call(original)) && validator.admits(actual), "Original and copied call operands");
        var foreign = NativeOperationComparisonTest.pair(source, "a", "b");
        check(!validator.admits(call(foreign.left().normalizedForms().get(0))), "Accepted foreign parsed call");
        var container = union ? actual.getChildren().get(0) : actual;
        var first = container.getChildren().get(0);
        var second = container.getChildren().get(1);
        if (union) {
            check(container.getOpcode() == EGraphNode.Opcode.PLUS, "Expected typed relational union");
            replaceOperands(container, second, first);
            check(validator.admits(actual), "Reversing the two original union operands lost their receipts");
        } else {
            replaceOperands(container, second, first);
            check(!validator.admits(actual), "Accepted transposed same-type parameter and matrix argument");
        }
        replaceOperands(container, first, first);
        check(!validator.admits(actual), "Accepted duplicated operand with the same type");
    }

    public static void main(String[] args) throws Exception {
        test("sig A { r:set A } fun f[x,y:A]:set A {x+y} pred b {some A} "
                + "pred a[z:A] {all x:A | x in f[x,z]}", false, 7);
        test("open util/ordering[A] sig A { r:set A } pred b {some A} "
                + "pred a {all x:A | x in max[x+x.r]}", true, 9);
        System.out.println("CallOperandReplayTest passed");
    }
}
