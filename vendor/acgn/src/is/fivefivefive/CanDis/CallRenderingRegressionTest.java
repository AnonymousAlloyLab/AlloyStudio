package is.fivefivefive.CanDis;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.ast.ExprConstant;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import parser.ast.nodes.ModelUnit;

/** Exercise the real parser and compare the emitted formula with the original declaration. */
public final class CallRenderingRegressionTest {
    private CallRenderingRegressionTest() { }

    public static void main(String[] args) throws Exception {
        joins();
        endpoints();
        System.out.println("CallRenderingRegressionTest passed");
    }

    private static void joins() throws Exception {
        String prelude = "open util/ordering[T] as ord\nsig T { r: set T } sig S in T {}";
        String text = check(prelude, "some (r . (ord/max[S]))", "some (r . ord/last)");
        require(text.contains(". (ord/max[S])"), text);
        check(prelude, "some ((r . (ord/max[S])) & (r . (ord/min[T])))", null);
        check(prelude, "some (r . (ord/max[ord/prevs[ord/last]]))", null);
        check(prelude, "some ord/max[S]", null);
        String local = "sig T { r: set T } sig S in T {} fun minus[a,b: set T]: set T { a - b }";
        check(local, "some (r . (minus[T,S]))", null);
    }

    private static void endpoints() throws Exception {
        String prelude = "module fixture/links\nsig T { r: set T } sig S in T {}\n";
        String outgoing = "pred test[x: T] { some y: T | x->y in r }";
        String incoming = "pred test[x: T] { some y: T | y->x in r }";
        // Identical helper spellings in different modules need opposite orientations.
        String query = "all x: T | test[x] implies x in S";
        String text = check(prelude + outgoing, query, "all x: T | (some r.x) implies x in S");
        require(text.contains("<: @r"), text);
        check(prelude + incoming, query, "all x: T | (some x.r) implies x in S");
        // A normalized universal exclusion can switch direction without a matching helper.
        check(prelude + incoming, "all x: T | not test[x]", null);
        // Empty arguments give vacuous product inclusion. A set needs one common witness.
        check(prelude + outgoing, "test[S]", "some S.r");
        check(prelude + incoming, "test[S]", "some r.S");
        check(prelude + outgoing + " fact { #S = 2 }", "test[S]", "all x: S | some x.r");
        check(prelude + outgoing, "test[T - T]", "some (T - T).r");
        String fresh = check("sig T { r: set T } one sig _edge in T {} " + outgoing,
                "test[_edge]", "some x: T | x->x in r");
        require(!fresh.contains("some _edge:"), fresh);
        check("sig T { _q0: set T } sig S in T {} pred test[x: T] { some y: T | x->y in _q0 }",
                query, null);
    }

    private static String check(String prelude, String body, String wrong) throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP,
                prelude + "\npred original { " + body + " }");
        var visitor = new MASGVisitor(module);
        visitor.visit(new ModelUnit(null, module), null);
        var graph = visitor.getForest().get(visitor.getForestId("original"));
        var prepared = Canonical.prepareIndependent(graph);
        String text = CanonicalBacktranslator.formula(prepared.normalizedForms());
        require(!text.contains("@endpoint/"), text);
        var source = CompUtil.parseOneExpression_fromString(module, "original[]");
        var printed = CompUtil.parseOneExpression_fromString(module, text);
        require(sat(module, ExprConstant.TRUE), "Unsatisfiable fixture for " + body);
        require(!sat(module, source.iff(printed).not()), body + " changed to " + text);
        if (wrong != null) {
            var control = CompUtil.parseOneExpression_fromString(module, wrong);
            require(sat(module, source.iff(control).not()), "Insensitive control for " + body);
        }
        return text;
    }

    private static boolean sat(CompModule module, Expr query) throws Exception {
        var options = new A4Options();
        options.noOverflow = true;
        var command = new Command(false, 3, 4, 3, null, module.getAllReachableFacts().and(query));
        return TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, module.getAllReachableSigs(),
                command, options).satisfiable();
    }

    private static void require(boolean ok, String detail) {
        if (!ok) throw new AssertionError(detail);
    }
}
