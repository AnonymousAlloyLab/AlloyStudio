package is.fivefivefive.CanDis;

import java.util.List;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import parser.ast.nodes.ModelUnit;

/** Checks the RexGen set laws at both production canonicalization entry points. */
public final class RexGenSetRulesTest {
    private record Pair(String left, String right, boolean equal, String parameters, String arguments) {
        Pair(String left, String right, boolean equal) { this(left, right, equal, "", ""); }
        Pair(String left, String right) { this(left, right, true); }
    }

    // Every lone unary relation is either empty or one atom. Check its body
    // pointwise to avoid negating a higher-order quantifier in Kodkod.
    private static String oracle(Pair pair, int i) {
        String lone = "all x: lone U | ";
        if (pair.left.startsWith(lone) && pair.right.startsWith(lone)) {
            String pointwise = "(" + pair.left.substring(lone.length()) + ") iff ("
                    + pair.right.substring(lone.length()) + ")";
            return "(all x: U | " + pointwise + ") and (let x = U-U | " + pointwise + ")";
        }
        return "left" + i + pair.arguments + " iff right" + i + pair.arguments;
    }

    public static void main(String[] args) throws Exception {
        var pairs = List.of(
                new Pair("(A - B) + B = D", "A + B = D"),
                new Pair("B + (A - B) = D", "A + B = D"),
                new Pair("(A + B) - A = D", "B - A = D"),
                new Pair("A - (B - A) = D", "A = D"),
                new Pair("(A & B) - (A & C) = D", "A & (B - C) = D"),
                new Pair("A - (B + C) = D", "(A - B) - C = D"),
                new Pair("A - (B & A) = D", "A - B = D"),
                new Pair("A - (A - B) = D", "A & B = D"),
                new Pair("(A & B) - C = D", "A & (B - C) = D"),
                new Pair("(A->B) - (A->C) = r", "A->(B-C) = r"),
                new Pair("(A->B) & (A->C) = r", "A->(B&C) = r"),
                new Pair("(B->A) + (C->A) = r", "(B+C)->A = r"),
                new Pair("(A & B) + (A & C) = D", "A & (B+C) = D"),
                new Pair("s in ((^r + *r))", "s in (*r)"),
                new Pair("s in (((r.r).r + ^r))", "s in (^r)"),
                new Pair("s in (((r.r).r + *r))", "s in (*r)"),
                new Pair("s in (L->L + *r)", "s in (*r)"),
                new Pair("r.r in *r", "no none"),
                new Pair("A in U", "no none"),
                new Pair("(A - B) + C = D", "A + C = D", false),
                new Pair("r.s in ^r", "no none", false),
                new Pair("s in (L->A + *r)", "s in (*r)", false),
                new Pair("s in (A->A + *r)", "s in (*r)", false),
                new Pair("s in (L->L + ^r)", "s in (^r)", false),
                new Pair("all disj x,y: U | (x-y) + y = D", "all disj x,y: U | x + y = D"),
                new Pair("all disj x,y: U | (x-y) + x = D", "all disj x,y: U | x + y = D", false),
                new Pair("A + A = D", "A = D"),
                new Pair("A - (A + C) = D", "A - A = D"),
                new Pair("(A & C) + A = D", "A = D"),
                new Pair("(A - C) + A = D", "A = D"),
                new Pair("all x: U | x.r = x or s in (x->x + *r)", "all x: U | x.r = x or s in *r"),
                new Pair("all x: lone U | x.r = x and x->x in *r", "all x: lone U | x.r = x"),
                new Pair("x->x in *r", "no none", false, "[x: lone U]", "[U]"),
                new Pair("x->x in *r", "no none", false, "[x: set U]", "[U]"),
                new Pair("x->y in *r", "no none", false, "[x,y: lone U]", "[L,A]"),
                new Pair("all disj x,y: U | x->y in *r", "all disj x,y: U | no none", false),
                new Pair("x->x in *r and (all x: U | x->x in *r)", "no none", false, "[x: set U]", "[U]"));
        checkPairs("sig U { r,s: set U }\nsig A,B,C,D in U {}\nlone sig L in U {}\n", pairs, "for 3");
        String temporal = "var sig A { var r: set A }\nvar lone sig X in A {}\nsig U {}\n";
        var temporalPairs = List.of(
                new Pair("X->X in *r", "no none"),
                new Pair("^(r') in *(r')", "no none"),
                new Pair("all x: U | x->x in *r and some x", "all x: U | some x"),
                new Pair("all x: A' | x->x in *r", "no none", false),
                new Pair("X'->X' in *r", "no none", false),
                new Pair("let x = X' | x->x in *r", "no none", false),
                new Pair("all x: A | after (x->x in *r)", "no none", false));
        checkPairs(temporal, temporalPairs, "for 3 but 1..3 steps");
        is.fivefivefive.CanDis.core.RexGenBindingAuthorityTest.check();
        System.out.println("RexGen set rules: " + pairs.size() + " static and " + temporalPairs.size()
                + " temporal pairs passed both canonicalizers and the scope-3 Alloy oracle");
    }

    private static void checkPairs(String schema, List<Pair> pairs, String scope) throws Exception {
        StringBuilder model = new StringBuilder(schema);
        for (int i = 0; i < pairs.size(); i++) {
            model.append("pred left").append(i).append(pairs.get(i).parameters).append(" { ").append(pairs.get(i).left).append(" }\n")
                 .append("pred right").append(i).append(pairs.get(i).parameters).append(" { ").append(pairs.get(i).right).append(" }\n")
                 .append("check { ").append(oracle(pairs.get(i), i)).append(" } ").append(scope).append("\n");
        }
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, model.toString());
        var visitor = new MASGVisitor(new GlobalVariables(), module);
        visitor.visit(new ModelUnit(null, module), null);
        var options = new A4Options();
        options.solver = kodkod.engine.satlab.SATFactory.get("sat4j");
        for (int i = 0; i < pairs.size(); i++) {
            var left = Canonical.prepare(visitor.getForest().get(visitor.getForestId("left" + i)));
            var right = Canonical.prepare(visitor.getForest().get(visitor.getForestId("right" + i)));
            boolean fast = Canonical.distance(left, right) == 0;
            boolean certified = CanonicalAlloyPipeline.prepare(left).equivalentTo(CanonicalAlloyPipeline.prepare(right));
            Pair pair = pairs.get(i);
            boolean counterexample = TranslateAlloyToKodkod.execute_command(
                    A4Reporter.NOP, module.getAllReachableSigs(), module.getAllCommands().get(i), options)
                    .satisfiable();
            if (fast != pair.equal || certified != pair.equal || counterexample == pair.equal) {
                throw new AssertionError(pair + ", fast=" + fast + ", certified=" + certified
                        + ", counterexample=" + counterexample);
            }
        }
    }
}
