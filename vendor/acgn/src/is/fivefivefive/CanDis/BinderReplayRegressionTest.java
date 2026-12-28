package is.fivefivefive.CanDis;

import java.util.Set;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import parser.ast.nodes.ModelUnit;

/** Counting must preserve tuple owners. Empty domains must not hide outer guards. */
public final class BinderReplayRegressionTest {
    private static final String MODEL = """
            sig A { edges: set B, loops: set A }
            sig B {}
            sig Selected in A {}
            pred tuple { one x:A, y:B | y in x.edges }
            pred renamed { one u:A, v:B | v in u.edges }
            pred nested { one x:A | one y:B | y in x.edges }
            pred atMost { lone x:A, y:B | y in x.edges }
            pred nestedAtMost { lone x:A | lone y:B | y in x.edges }
            pred same { one x,y:A | x in y.*loops }
            pred separate { one x:A, y:A | x in y.*loops }
            pred twice { one x:A | one y:A | x in y.*loops }
            pred different { one x:A, disj y,z:B | y in x.edges implies z not in x.edges }
            pred negated { not (lone x:A, y:B | y in x.edges) }
            pred dual {
                all x : Selected | (some y:B | y in x.edges) or (some y:B | y not in x.edges)
            }
            pred guarded {
                some x : Selected | all y : B | x->y in edges
                some z : A | all y : B | z->y in edges implies z in Selected
            }
            pred tooWeak {
                some x,z : A | all y : B |
                    x->y in edges and x in Selected and (z->y in edges implies z in Selected)
            }
            """;

    private static void check(boolean ok, String message) {
        if (!ok) throw new AssertionError(message);
    }

    private static boolean possible(CompModule module, Expr expression, int width) {
        var opts = new A4Options();
        opts.noOverflow = true;
        var command = new Command(false, 3, width, 3, null, module.getAllReachableFacts().and(expression));
        return TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, module.getAllReachableSigs(),
                command, opts).satisfiable();
    }

    private static void roundTrip(CompModule module, String name) {
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of(name), module);
        visitor.visit(new ModelUnit(null, module), null);
        var prepared = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId(name)));
        String printed = CanonicalBacktranslator.formula(prepared.normalizedForms());
        Expr before = CompUtil.parseOneExpression_fromString(module, name);
        Expr after = CompUtil.parseOneExpression_fromString(module, printed);
        for (int width : new int[]{4, 6}) {
            check(!possible(module, before.iff(after).not(), width), name + " changed to " + printed);
        }
        if (name.equals("tuple")) {
            String ir = String.join("\n", Canonical.irTemporalFol(prepared));
            check(ir.contains("edges"), "missing local counting body in " + ir);
        }
    }

    private static void compare(CompModule module, String a, String b, boolean equivalent) {
        String pair = a + " vs " + b;
        boolean difference = possible(module, CompUtil.parseOneExpression_fromString(module,
                "not (" + a + " iff " + b + ")"), 4);
        check(difference != equivalent, "unexpected Alloy result for " + pair);
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of(a, b), module);
        visitor.visit(new ModelUnit(null, module), null);
        var roots = Canonical.prepareTogether(visitor.getForest().get(visitor.getForestId(a)),
                visitor.getForest().get(visitor.getForestId(b)));
        var left = CanonicalAlloyPipeline.prepare(roots.left());
        var right = CanonicalAlloyPipeline.prepare(roots.right());
        check(left.digest().equals(right.digest()) == equivalent, "wrong key equality for " + pair);
        int fast = Canonical.distance(roots.left(), roots.right());
        int certified = CanonicalAlloyPipeline.distance(left, right);
        check(equivalent ? fast == 0 && certified == 0 : fast > 0 && certified > 0, pair);
        check(fast == certified, "distance disagreement for " + pair);
        System.out.println(pair + " scores " + fast + "/" + certified);
    }

    public static void main(String[] args) {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, MODEL);
        check(possible(module, CompUtil.parseOneExpression_fromString(module,
                "some A and no Selected and no B and tooWeak and not guarded"), 4),
                "empty-domain witness unavailable");
        for (String name : new String[]{"tuple", "renamed", "nested", "atMost", "nestedAtMost", "same",
                "separate", "twice", "different", "negated", "dual", "guarded", "tooWeak"}) {
            roundTrip(module, name);
        }
        compare(module, "tuple", "renamed", true);
        compare(module, "tuple", "nested", false);
        compare(module, "atMost", "nestedAtMost", false);
        compare(module, "separate", "twice", false);
        compare(module, "guarded", "tooWeak", false);
        compare(module, "same", "twice", false);
        System.out.println("BinderReplayRegressionTest passed");
    }
}
