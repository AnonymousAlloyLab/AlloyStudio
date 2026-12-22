package is.fivefivefive.CanDis;

import java.util.Set;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.ExprQt;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import kodkod.engine.satlab.SATFactory;
import parser.ast.nodes.ModelUnit;

/** The retained column is bounded by its source even when the matching boundary is open. */
public final class ProjectedJoinSupportTest {
    private static final String DECLARATIONS = """
            sig A { ab: set B, tern: B->C }
            sig B { bc: set C }
            sig C, D {}
            var sig M {}
            var sig T { var e: set M, var stable: set B }
            fun oa: A { A + M' }
            fun oc: C { C + M' }
            fun dAsC: C { D + (C-C) }
            """;

    public static void main(String[] args) throws Exception {
        compare("right output", "x:A", "x.ab in B", "no none", "oa", true);
        compare("left output", "x:B", "ab.x in A", "no none", "B+M'", true);
        compare("two consumed boundaries", "x:A", "(x.tern).oc in B", "no none", "oa", true);
        compare("quantified middle column", "x:A", "all b:x.tern.oc | some b.bc",
                "all b:B | b in x.tern.oc implies some b.bc", "oa", true);
        compare("current mutable field endpoint", "x:T", "x.e in M", "no none", "T'", true);
        compare("current universe", "x:T", "x.e in univ", "no none", "T'", true);
        compare("next-state field endpoint", "x:T", "x.(e') in M", "no none", "T'", false);
        compare("next-state universe", "x:T", "x.(e') in univ", "no none", "T'", false);
        compare("next-state static field endpoint", "x:T", "x.(stable') in B", "no none", "T'", true);
        compare("opaque surviving left column", "x:A->B", "x.B in A", "no none",
                "(M'+(A-A))->B", false);
        compare("opaque surviving right column", "x:A->B", "A.x in B", "no none",
                "A->(M'+(B-B))", false);
        compare("selector admits another source alternative", "x:A",
                "((A->C)+(B->D)).dAsC in A", "no none", "A", false);
        compare("no narrowing from an opaque result", "x:A", "oa in A", "no none", "A", false);
        compare("integer range operand", "x:A", "some ((#x) :> Int)", "some ((#x) :> Int)", "oa", true);
        projectedTupleBinder();
        System.out.println("ProjectedJoinSupportTest passed");
    }

    private static void projectedTupleBinder() throws Exception {
        String source = DECLARATIONS + "\npred original[] { some y:oa.tern | some y }";
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, source);
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of("original"), module);
        visitor.visit(new ModelUnit(null, module), null);
        var graph = visitor.getForest().get(visitor.getForestId("original"));
        String backtranslated = CanonicalBacktranslator.predicate("normalized", graph);
        var comparison = CompUtil.parseEverything_fromString(A4Reporter.NOP, source + "\n" + backtranslated + """
                run { no tern and original } for 3 but 1..3 steps
                run { no tern and normalized } for 3 but 1..3 steps
                run { some oa.tern and original } for 3 but 1..3 steps
                run { some oa.tern and normalized } for 3 but 1..3 steps
                """);
        boolean binaryBinder = false;
        for (var function : comparison.getAllFunc()) {
            if (function.label.equals("this/normalized") && function.getBody().deNOP() instanceof ExprQt quantifier) {
                binaryBinder = quantifier.decls.get(0).expr.type().arity() == 2;
            }
        }
        if (!binaryBinder) throw new AssertionError("Expected a projected binary binder: " + backtranslated);
        var options = new A4Options();
        options.solver = SATFactory.get("sat4j");
        // Negating an existential relation requires unskolemizable higher-order quantification.
        // Exercise both empty and inhabited domains with the original and emitted declarations.
        for (int i = 0; i < comparison.getAllCommands().size(); i++) {
            boolean sat = TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, comparison.getAllReachableSigs(),
                    comparison.getAllCommands().get(i), options).satisfiable();
            if (sat != (i >= 2)) throw new AssertionError("Projected tuple binder command " + i + ": " + backtranslated);
        }
    }

    private static void compare(String name, String parameters, String left, String right, String actual,
            boolean equivalent) throws Exception {
        String source = DECLARATIONS + "\npred lhs[" + parameters + "] { " + left + " }"
                + "\npred rhs[" + parameters + "] { " + right + " }"
                + "\ncheck { lhs[" + actual + "] iff rhs[" + actual + "] } for 3 but 1..3 steps";
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, source);
        var options = new A4Options();
        options.solver = SATFactory.get("sat4j");
        var counterexample = TranslateAlloyToKodkod.execute_command(A4Reporter.NOP,
                module.getAllReachableSigs(), module.getAllCommands().get(0), options).satisfiable();
        if (counterexample == equivalent) throw new AssertionError(name + " native SAT=" + counterexample);

        var visitor = new MASGVisitor(new GlobalVariables(), Set.of("lhs", "rhs"), module);
        visitor.visit(new ModelUnit(null, module), null);
        var lhs = Canonical.prepare(visitor.getForest().get(visitor.getForestId("lhs")));
        var rhs = Canonical.prepare(visitor.getForest().get(visitor.getForestId("rhs")));
        var certifiedLeft = CanonicalAlloyPipeline.prepare(lhs);
        var certifiedRight = CanonicalAlloyPipeline.prepare(rhs);
        int fast = Canonical.distance(lhs, rhs);
        int certified = CanonicalAlloyPipeline.distance(certifiedLeft, certifiedRight);
        if (fast != certified || (fast == 0) != equivalent || certifiedLeft.equivalentTo(certifiedRight) != equivalent) {
            throw new AssertionError(name + " Fast/Certified " + fast + "/" + certified + " " + Canonical.irTemporalFol(lhs));
        }
    }
}
