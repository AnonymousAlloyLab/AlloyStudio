package is.fivefivefive.CanDis;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.ast.ExprConstant;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import parser.ast.nodes.ConstExpr;
import parser.ast.nodes.ModelUnit;
import parser.ast.nodes.ResolvedCallOrigins;

/** Replay the emitted formula in the module which resolved the source. */
public final class AtomicReplayRegressionTest {
    private AtomicReplayRegressionTest() { }

    public static void main(String[] args) throws Exception {
        String declarations = "sig X { r: set B } sig A extends X {} sig B {}";
        require(check(declarations, "/* empty */").equals("(none = none)"), "Empty predicate");
        check(declarations, "some a: A | {}");
        check(declarations, "not {}");
        check(declarations, "no A and some A");
        checkBooleanOrigins();
        for (String left : new String[] {"", "some ", "one ", "lone "}) {
            for (String right : new String[] {"", " some", " one", " lone"}) {
                String arrow = left + "->" + right;
                String text = check(declarations, "r in A " + arrow + " B");
                if (!arrow.equals("->")) require(text.contains("A " + arrow + " B"), text);
                require(!text.contains("let _field"), "Unambiguous field changed spelling");
            }
        }
        check("sig A {s: seq B} sig B {}", "all a: A | a.s in seq/Int -> lone B");
        checkSequence();
        String overloaded = "sig A { f: set C } sig B { f: set C } sig C {}";
        String selected = check(overloaded, "(A <: f) in A -> lone C");
        require(selected.contains("this/A <: f"), selected);
        String both = check(overloaded, "let af = (A <: f), bf = (B <: f) | no (af & bf)");
        require(both.contains("this/A <: f") && both.contains("this/B <: f"), both);
        System.out.println("AtomicReplayRegressionTest passed");
    }

    private static void checkSequence() throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP,
                "sig B {} pred p { some s: seq B | some s }");
        var visitor = new MASGVisitor(module);
        visitor.visit(new ModelUnit(null, module), null);
        var prepared = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("p")));
        String text = CanonicalBacktranslator.formula(prepared.normalizedForms());
        require(text.contains("seq B"), text);
        CompUtil.parseOneExpression_fromString(module, text);
    }

    private static void checkBooleanOrigins() throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, "pred p {} pred q {}");
        for (var function : module.getAllFunc()) {
            if (function.label.equals("this/q")) function.setBody(ExprConstant.FALSE);
        }
        var unit = new ModelUnit(null, module);
        for (var predicate : unit.getPredDeclList()) {
            var leaf = (ConstExpr) predicate.getBody().getBodyExpr();
            unit.getNodeMap().getD2S().put(leaf, ExprConstant.FALSE);
        }
        var visitor = new MASGVisitor(module);
        require(!DatasetConventions.sameRawAst(unit.getPredDeclList().get(0).getBody(),
                unit.getPredDeclList().get(1).getBody()), "Raw Boolean pair was skipped");
        visitor.visit(unit, null);
        var truth = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("p")));
        var falsity = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("q")));
        require(CanonicalBacktranslator.formula(truth.normalizedForms()).equals("(none = none)"), "Lost TRUE");
        require(CanonicalBacktranslator.formula(falsity.normalizedForms()).equals("(none != none)"), "Lost FALSE");
        require(Canonical.distance(truth, falsity) > 0, "Boolean constants collapsed");
        var detached = new ConstExpr(unit, (ExprConstant) ExprConstant.FALSE);
        try {
            ResolvedCallOrigins.originalBoolean(detached);
            throw new AssertionError("Accepted an unbound blank Boolean");
        } catch (IllegalStateException expected) {
            require(expected.getMessage().contains("Missing resolved Boolean"), expected.toString());
        }
    }

    private static String check(String declarations, String body) throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP,
                declarations + "\npred original { " + body + " }");
        var visitor = new MASGVisitor(module);
        visitor.visit(new ModelUnit(null, module), null);
        var graph = visitor.getForest().get(visitor.getForestId("original"));
        var prepared = Canonical.prepareIndependent(graph);
        String text = CanonicalBacktranslator.formula(prepared.normalizedForms());
        var before = CompUtil.parseOneExpression_fromString(module, "original[]");
        var after = CompUtil.parseOneExpression_fromString(module, text);
        var difference = module.getAllReachableFacts().and(before.iff(after).not());
        var options = new A4Options();
        options.noOverflow = true;
        var solution = TranslateAlloyToKodkod.execute_command(A4Reporter.NOP,
                module.getAllReachableSigs(), new Command(false, 3, 4, 3, null, difference), options);
        require(!solution.satisfiable(), body + " changed to " + text);
        return text;
    }

    private static void require(boolean condition, String detail) {
        if (!condition) throw new AssertionError(detail);
    }
}
