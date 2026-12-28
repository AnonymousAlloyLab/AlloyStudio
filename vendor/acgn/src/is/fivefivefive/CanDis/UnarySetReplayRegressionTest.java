package is.fivefivefive.CanDis;

import java.util.Set;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.ast.ExprQt;
import edu.mit.csail.sdg.ast.ExprUnary;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import parser.ast.nodes.ModelUnit;

/** Test assignment choices directly, so both sides can use existential Skolems. */
public final class UnarySetReplayRegressionTest {
    private static final String MODEL = """
            sig A { edges: A -> A }
            sig B in A {}
            pred emptyChoice[x: set A] { no x }
            pred multiple[x: set A] { not lone x }
            pred emptyRelation[r: A -> A] { no r }
            pred emptySet { some s: set A | emptyChoice[s] }
            pred largeSet { some s: set A | multiple[s] }
            pred restricted { some s: set (A - B) | multiple[s] }
            pred ordinary { some s: A | emptyChoice[s] }
            pred optional { some s: lone A | emptyChoice[s] }
            pred nonempty { some s: some A | multiple[s] }
            pred binary { some a: A, r: a.edges | emptyRelation[r] }
            """;

    private static void check(boolean ok, String message) {
        if (!ok) throw new AssertionError(message);
    }

    private static boolean possible(CompModule m, Expr body, String guard, int width) {
        var options = new A4Options();
        options.noOverflow = true;
        var facts = m.getAllReachableFacts().and(CompUtil.parseOneExpression_fromString(m, guard));
        var command = new Command(false, 3, width, 3, null, facts.and(body));
        return TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, m.getAllReachableSigs(),
                command, options).satisfiable();
    }

    private static void verify(CompModule m, String name, ExprUnary.Op multiplicity,
            String guard, boolean expected, boolean unarySet) {
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of(name), m);
        visitor.visit(new ModelUnit(null, m), null);
        var prepared = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId(name)));
        String printed = CanonicalBacktranslator.formula(prepared.normalizedForms());
        Expr source = CompUtil.parseOneExpression_fromString(m, name);
        Expr candidate = CompUtil.parseOneExpression_fromString(m, printed);
        String label = name + " under " + guard + " printed " + printed;
        check(candidate.deNOP() instanceof ExprQt q && !q.decls.isEmpty()
                && q.decls.get(q.decls.size() - 1).expr.mult() == multiplicity, label);
        check(printed.contains(": set ") == unarySet, label);
        for (int width : new int[]{4, 6}) {
            check(possible(m, source, guard, width) == expected, "source " + label);
            check(possible(m, candidate, guard, width) == expected, "candidate " + label);
            if (unarySet && expected) {
                Expr erased = CompUtil.parseOneExpression_fromString(m, printed.replace(": set ", ": "));
                check(!possible(m, erased, guard, width), "undetected erasure " + label);
            }
        }
    }

    public static void main(String[] args) {
        var m = CompUtil.parseEverything_fromString(A4Reporter.NOP, MODEL);
        verify(m, "emptySet", ExprUnary.Op.SETOF, "no A", true, true);
        verify(m, "largeSet", ExprUnary.Op.SETOF, "#A = 2", true, true);
        verify(m, "largeSet", ExprUnary.Op.SETOF, "one A", false, true);
        verify(m, "restricted", ExprUnary.Op.SETOF, "#A = 3 and one B", true, true);
        verify(m, "restricted", ExprUnary.Op.SETOF, "some A and B = A", false, true);
        verify(m, "ordinary", ExprUnary.Op.ONEOF, "some A", false, false);
        verify(m, "optional", ExprUnary.Op.LONEOF, "no A", true, false);
        verify(m, "nonempty", ExprUnary.Op.SOMEOF, "#A = 2", true, false);
        verify(m, "binary", ExprUnary.Op.SETOF, "one A", true, false);
        System.out.println("UnarySetReplayRegressionTest passed");
    }
}
