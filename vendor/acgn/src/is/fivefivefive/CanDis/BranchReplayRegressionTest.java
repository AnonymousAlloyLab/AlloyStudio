package is.fivefivefive.CanDis;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.alloy.CallSymbol;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import parser.ast.nodes.ModelUnit;

/** A binary field at scope three can have nine tuples, above the signed four-bit maximum. */
public final class BranchReplayRegressionTest {
    private BranchReplayRegressionTest() { }

    public static void main(String[] args) throws Exception {
        compare("#r > 0 implies no A", "not (#r > 0) or no A", "=>");
        compare("(#r > 0) iff (no A)", "(not (#r > 0) or no A) and (some A or #r > 0)", "<=>");
        compare("#r > 0 => no A else some A", "(#r > 0 and no A) or (not (#r > 0) and some A)", "else");
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP,
                "sig A { r: set A } pred large { #r > 0 } pred p { large[] implies {} }");
        var visitor = new MASGVisitor(module);
        visitor.visit(new ModelUnit(null, module), null);
        var p = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("p")));
        String text = CanonicalBacktranslator.formula(p.normalizedForms());
        require(text.contains("=>"), "Lost opaque call branch in " + text);
        var diff = CompUtil.parseOneExpression_fromString(module, "not (p[] iff (" + text + "))");
        require(!sat(module, diff, true, 4), "Lost true consequent in " + text);
        callBranches();
        rejectSymbolTransfer();
        System.out.println("BranchReplayRegressionTest passed");
    }

    private static void rejectSymbolTransfer() throws Exception {
        var donor = selected(calls("pred helper { some A }", "helper[] implies no A", "some B"));
        var target = selected(calls("pred helper { #r > 0 }", "helper[] implies no A", "some B"));
        var other = donor.getForest().get(donor.getForestId("original"));
        var graph = target.getForest().get(target.getForestId("original"));
        var source = other.getVertices().stream().filter(n -> n.getSymbol() instanceof CallSymbol).findFirst().orElseThrow();
        var call = graph.getVertices().stream().filter(n -> n.getSymbol() instanceof CallSymbol).findFirst().orElseThrow();
        call.setSymbol(source.getSymbol());
        var prepared = Canonical.prepareIndependent(graph);
        String text = CanonicalBacktranslator.formula(prepared.normalizedForms());
        require(text.contains("=>"), "Accepted another module's body evidence in " + text);
    }

    private static void callBranches() throws Exception {
        String pure = "pred helper { some A }";
        String nested = "pred inner[x: A] { x in A } pred helper { some x: A | inner[x] }";
        expanded(pure + " pred other { some B }", "helper[] iff other[]",
                "(not helper[] or other[]) and (not other[] or helper[])");
        expanded(pure, "helper[] implies some B", "not helper[] or some B");
        expanded(nested, "helper[] iff some B", "(not helper[] or some B) and (no B or helper[])");
        expanded(pure, "helper[] => some B else no B", "(helper[] and some B) or (not helper[] and no B)");
        expanded(pure, "not (helper[] implies some B)", "helper[] and no B");

        // Same source spelling, different bound bodies. Check every reachable dependency.
        retained(pure + " pred other { #r > 0 }", "helper[] iff other[]");
        retained("pred inner[x: { y: A | #r > 0 }] { some A } pred helper { inner[A] }",
                "helper[] implies some B");
        retained("pred inner { helper[] } pred helper { inner[] }", "helper[] iff no B");
        retained("pred inner { #r > 0 } pred helper { inner[] }", "helper[] iff no B");
        retained("pred inner[x: Int] { some A } pred helper { inner[#r] }", "helper[] implies some B");
        retained("pred helper { some x: { y: A | #r > 0 } | x in A }", "helper[] iff no B");
        retained("pred helper { let unused = #r | some A }", "helper[] implies some B");
        retained("pred helper { always (#r > 0) }", "helper[] iff no B");
        retained("fun f: set A { A } pred helper { some f[] }", "helper[] implies some B");
        retained("pred helper[x: set A] { some x }", "helper[A] implies some B");
        retained(pure, "helper[] iff (#r > 0)");
        retained(pure, "(always (#r > 0)) iff helper[]");
        retained(pure, "helper[] iff (always (#r > 0))");
        retained("pred helper { helper[] }", "helper[] implies some B");
    }

    private static CompModule calls(String declarations, String formula, String control) throws Exception {
        return CompUtil.parseEverything_fromString(A4Reporter.NOP,
                "module fixture\nsig A { r: set A } sig B {}\n" + declarations + "\npred original { " + formula
                + " }\npred expanded { " + control + " }");
    }

    private static MASGVisitor selected(CompModule module) {
        // The selected forest deliberately excludes all helper graphs.
        var visitor = new MASGVisitor(new GlobalVariables(), java.util.Set.of("original", "expanded"), module);
        visitor.visit(new ModelUnit(null, module), null);
        return visitor;
    }

    private static void retained(String declarations, String formula) throws Exception {
        var visitor = selected(calls(declarations, formula, "some A"));
        var a = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("original")));
        String text = CanonicalBacktranslator.formula(a.normalizedForms());
        require(text.contains(formula.contains(" iff ") ? "<=>" : "=>"), formula + " expanded to " + text);
    }

    private static void expanded(String declarations, String formula, String control) throws Exception {
        var module = calls(declarations, formula, control);
        var visitor = selected(module);
        var a = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("original")));
        var b = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("expanded")));
        String text = CanonicalBacktranslator.formula(a.normalizedForms());
        require(!text.contains("=>") && text.contains("helper"), formula + " printed as " + text);
        var source = CompUtil.parseOneExpression_fromString(module, "original[]");
        var printed = CompUtil.parseOneExpression_fromString(module, text);
        require(!sat(module, source.iff(printed).not(), true, 4), "Changed meaning in " + text);
        var left = CanonicalAlloyPipeline.prepare(a);
        var right = CanonicalAlloyPipeline.prepare(b);
        require(left.equivalentTo(right) && Canonical.distance(a, b) == 0
                && CanonicalAlloyPipeline.distance(left, right) == 0, "Missed expansion of " + formula);
    }

    private static void compare(String source, String expanded, String operator) throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP,
                "sig A { r: set A }\npred original { " + source + " }\npred expanded { " + expanded + " }");
        var visitor = new MASGVisitor(module);
        visitor.visit(new ModelUnit(null, module), null);
        var before = CompUtil.parseOneExpression_fromString(module, "original[]");
        var other = CompUtil.parseOneExpression_fromString(module, "expanded[]");
        var witness = before.iff(other).not();
        require(sat(module, witness, true, 4), "Missing overflow control for " + source);
        require(!sat(module, witness, false, 4), "Unexpected modular difference for " + source);
        require(!sat(module, witness, true, 6), "Unexpected wide difference for " + source);
        var original = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("original")));
        var control = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("expanded")));
        var printed = CanonicalBacktranslator.formula(original.normalizedForms());
        require(printed.contains(operator), "Lost branch in " + printed);
        var after = CompUtil.parseOneExpression_fromString(module, printed);
        require(!sat(module, before.iff(after).not(), true, 4), "Changed meaning in " + printed);
        var left = CanonicalAlloyPipeline.prepare(original);
        var right = CanonicalAlloyPipeline.prepare(control);
        require(!left.equivalentTo(right), "Collapsed branch " + source);
        int fast = Canonical.distance(original, control);
        int certified = CanonicalAlloyPipeline.distance(left, right);
        require(fast > 0 && fast == certified, source + " scored " + fast + " and " + certified);
    }

    private static boolean sat(CompModule module, Expr formula, boolean forbid, int bits) throws Exception {
        var opts = new A4Options();
        opts.noOverflow = forbid;
        var cmd = new Command(false, 3, bits, 3, null, module.getAllReachableFacts().and(formula));
        return TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, module.getAllReachableSigs(),
                cmd, opts).satisfiable();
    }

    private static void require(boolean condition, String detail) {
        if (!condition) throw new AssertionError(detail);
    }
}
