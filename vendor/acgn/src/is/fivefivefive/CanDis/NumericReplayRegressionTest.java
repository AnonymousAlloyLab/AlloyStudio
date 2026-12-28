package is.fivefivefive.CanDis;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import java.util.ArrayDeque;
import java.util.Set;
import parser.ast.nodes.Call;
import parser.ast.nodes.ModelUnit;
import parser.ast.nodes.Node;
import parser.ast.nodes.ResolvedBindingOrigins;
import parser.ast.nodes.ResolvedCallOrigins;
import parser.ast.nodes.UnaryExpr;
import parser.ast.nodes.VarDecl;
import parser.ast.nodes.VarExpr;
import parser.util.AlloyUtil;

/** Exercise the actual parser, adapter, both distance paths and bounded replay. */
public final class NumericReplayRegressionTest {
    private NumericReplayRegressionTest() {}

    public static void main(String[] args) throws Exception {
        checkBindings();
        String photos = "sig User { posts: set Photo } sig Photo {}";
        check(photos, "all img: Photo | sum posts.img != 0",
                "all img: Photo | posts.img != 0", "sum");
        check(photos, "all img: Photo | 0 != sum posts.img",
                "all img: Photo | 0 != posts.img", "sum");
        check(photos + " sig Day {}", "all x: User, d: Day | sum (x.posts & d) in d",
                "all x: User, d: Day | (x.posts & d) in d", "sum");
        check(photos, "all img: Photo | sum posts.img > 0", "all img: Photo | some posts.img", "sum");
        String boxes = "sig Box { nums: set Int }";
        check(boxes, "all b: Box | sum b.nums = 0", "all b: Box | b.nums = 0", "sum");
        check(boxes, "all b: Box | sum b.nums > 0", "all b: Box | some b.nums", ">");
        String sets = "sig A, B {}";
        check(sets, "(#A fun/add #B) = 2", "(#A + #B) = 2", "fun/add");
        check(sets, "(#A fun/sub #B) = 1", "(#A - #B) = 1", "fun/sub");
        System.out.println("NumericReplayRegressionTest passed");
    }

    private static void checkBindings() throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, """
                sig A {}
                pred takes[n, count: set Int] { n = count }
                pred caller { all x: A | takes[sum x, #A] }
                """);
        var model = new ModelUnit(null, module);
        var pending = new ArrayDeque<Node>();
        pending.add(model.getPredDeclList().stream().filter(p -> p.getName().equals("caller"))
                .findFirst().orElseThrow());
        ResolvedBindingOrigins.Slot slot = null;
        Call call = null;
        while (!pending.isEmpty()) {
            var n = AlloyUtil.getFirstNonNOOPChild(pending.removeFirst());
            if (n instanceof VarDecl d) slot = ResolvedBindingOrigins.declaration(d).get(0);
            if (n instanceof Call c) call = c;
            for (var child : n.getChildren()) if (child != null) pending.add(child);
        }
        require(call != null && ResolvedCallOrigins.original(call) != null, "Missing call origin");
        var atom = (UnaryExpr) call.getArguments().get(0);
        var sum = (UnaryExpr) atom.getSub();
        require(atom.getOp() == UnaryExpr.UnaryOp.CAST2SIGINT && sum.getOp() == UnaryExpr.UnaryOp.CAST2INT,
                "Lost sum conversion");
        require(call.getChildren().get(0) == atom && atom.getParent() == call
                && atom.getChildren().get(0) == sum && sum.getParent() == atom
                && sum.getChildren().get(0) == sum.getSub() && sum.getSub().getParent() == sum,
                "Mismatched cast operand views");
        var read = (VarExpr) AlloyUtil.getFirstNonNOOPChild(sum.getSub());
        require(slot != null && slot == ResolvedBindingOrigins.read(read), "Lost quantified read");
        var count = (UnaryExpr) AlloyUtil.getFirstNonNOOPChild(call.getArguments().get(1));
        require(count.getOp() == UnaryExpr.UnaryOp.CARDINALITY, "Changed bare cardinality");
    }

    private static void check(String declarations, String source, String control, String operator) throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, declarations
                + "\npred original { " + source + " }\npred other { " + control + " }\n");
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of("original", "other"), module);
        visitor.visit(new ModelUnit(null, module), null);
        var original = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("original")));
        var other = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("other")));
        var left = CanonicalAlloyPipeline.prepare(original);
        var right = CanonicalAlloyPipeline.prepare(other);
        require(!left.equivalentTo(right), "Canonical collision for " + source);
        int fast = Canonical.distance(original, other);
        int certified = CanonicalAlloyPipeline.distance(left, right);
        require(fast > 0 && fast == certified, "Distances for " + source + " were " + fast + " and " + certified);
        String text = CanonicalBacktranslator.formula(original.normalizedForms());
        require(text.contains(operator), "Missing operator in " + text);
        Expr before = CompUtil.parseOneExpression_fromString(module, "original[]");
        Expr after = CompUtil.parseOneExpression_fromString(module, text);
        Expr alternative = CompUtil.parseOneExpression_fromString(module, "other[]");
        for (boolean noOverflow : new boolean[] { false, true }) {
            require(sat(module, before.iff(alternative).not(), noOverflow), "Weak control for " + source);
            require(!sat(module, before.iff(after).not(), noOverflow), source + " changed to " + text);
        }
    }

    private static boolean sat(CompModule module, Expr difference, boolean noOverflow) throws Exception {
        var command = new Command(false, 3, 4, 3, null, module.getAllReachableFacts().and(difference));
        var options = new A4Options();
        options.noOverflow = noOverflow;
        return TranslateAlloyToKodkod.execute_command(A4Reporter.NOP,
                module.getAllReachableSigs(), command, options).satisfiable();
    }

    private static void require(boolean condition, String detail) {
        if (!condition) throw new AssertionError(detail);
    }
}
