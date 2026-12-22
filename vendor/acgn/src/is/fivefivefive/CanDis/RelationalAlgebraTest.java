package is.fivefivefive.CanDis;

import java.util.Set;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import kodkod.engine.satlab.SATFactory;
import parser.ast.nodes.ModelUnit;

/** Checks the general algebraic schemas and their RexGen instances against exact relation values. */
public final class RelationalAlgebraTest {
    public static void main(String[] args) throws Exception {
        check("(~r) & (*r)", "(~r) & (^r)", "target", true);
        check("*((*r) - r)", "*((^r) - r)", "target", true);
        check("^(r.(^r))", "r.(^r)", "target", true);
        check("r.(N.r)", "r.N", "Slice", true);
        check("(~r).N", "N.r", "Slice", true);
        check("N -> N", "univ -> univ", "target", false);
        check("(~r) & (*s)", "(~r) & (^s)", "target", false);
        check("r.(Slice.r)", "r.Slice", "Slice", false);
        check("^(r.(^s))", "r.(^s)", "target", false);
        check("N.v", "N.v", "Int", true);
        check("*((*r) - s)", "*((^r) - s)", "target", true);
        check("*(r + iden)", "*r", "target", true);
        check("*(r - iden)", "*r", "target", true);
        check("*(r + (iden & s))", "*r", "target", true);
        check("*(r - (iden & s))", "*r", "target", true);
        check("*(r + (Slice <: iden))", "*r", "target", true);
        check("*(r - (iden :> Slice))", "*r", "target", true);
        check("*(r - ((Slice <: iden) + (iden & s)))", "*r", "target", true);
        check("*((Slice <: iden) + (iden :> N))", "iden", "target", true);
        check("*(iden - s)", "iden", "target", true);
        check("*(r + (iden + s))", "*r", "target", false);
        check("*(r - (s - iden))", "*r", "target", false);
        check("^((^r) & (*s))", "(^r) & (*s)", "target", true);
        check("^((^r) & s)", "(^r) & s", "target", false);
        check("~r & (*(r+s))", "~r & (^(r+s))", "target", true);
        check("r.(N.(r+s))", "r.N", "Slice", true);
        check("((r+s).N).r", "N.r", "Slice", true);
        check("p.(N.(p+q))", "p.Other", "Slice", true);
        check("((p+q).Other).p", "N.p", "Mark", true);
        check("p.(Slice.(p+q))", "p.Other", "Slice", false);
        check("p.(N.q)", "p.Other", "Slice", false);
        String changing = "var sig N { var r,s,target: set N } var sig M {}\n";
        check(changing, " for 3 but 1..3 steps", "*((*(r')) - s')", "*((^(r')) - s')", "target", true);
        check(changing, " for 3 but 1..3 steps", "*(((*r)') - s')", "*(((^r)') - s')", "target", false);
        check(changing, " for 3 but 1..3 steps", "*(r' - iden)", "*(r')", "target", true);
        check(changing, " for 3 but 1..3 steps", "*(r' + iden)", "*(r')", "target", true);
        check(changing, " for 3 but 1..3 steps", "*(r' + (iden & s'))", "*(r')", "target", true);
        check(changing, " for 3 but 1..3 steps", "*(r' - (iden & s'))", "*(r')", "target", true);
        check(changing, " for 3 but 1..3 steps", "*(r' + (iden' & s'))", "*(r')", "target", false);
        check(changing, " for 3 but 1..3 steps", "*(r' - (iden' & s'))", "*(r')", "target", false);
        check(changing, " for 3 but 1..3 steps", "*(r' + ((N <: iden)'))", "*(r')", "target", false);
        check(changing, " for 3 but 1..3 steps", "^((^(r')) & (*s))", "(^(r')) & (*s)", "target", true);
        check(changing, " for 3 but 1..3 steps", "(~(r')) & (*(r'+s))", "(~(r')) & (^(r'+s))", "target", true);
        System.out.println("RelationalAlgebraTest passed");
    }

    private static void check(String left, String right, String observer, boolean equal) throws Exception {
        String declarations = "sig N { r, s, target: set N, v: set Int, p, q: set Other } sig Slice in N {} sig Other {} sig Mark in Other {}\n";
        check(declarations, " for 3", left, right, observer, equal);
    }

    private static void check(String declarations, String scope, String left, String right, String observer, boolean equal) throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, declarations
                + "pred lhs { (" + left + ") = " + observer + " }\n"
                + "pred rhs { (" + right + ") = " + observer + " }\n"
                + "check { (" + left + ") = (" + right + ") }" + scope);
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of("lhs", "rhs"), module);
        visitor.visit(new ModelUnit(null, module), null);
        var a = Canonical.prepare(visitor.getForest().get(visitor.getForestId("lhs")));
        var b = Canonical.prepare(visitor.getForest().get(visitor.getForestId("rhs")));
        int fast = Canonical.distance(a, b);
        int certified = CanonicalAlloyPipeline.distance(CanonicalAlloyPipeline.prepare(a), CanonicalAlloyPipeline.prepare(b));
        if ((fast == 0) != equal || (certified == 0) != equal) {
            throw new AssertionError(left + " vs " + right + " distances " + fast + ", " + certified
                    + "\n" + Canonical.irTemporalFol(a) + "\n" + Canonical.irTemporalFol(b));
        }
        var options = new A4Options();
        options.solver = SATFactory.get("sat4j");
        boolean counterexample = TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, module.getAllReachableSigs(),
                module.getAllCommands().get(0), options).satisfiable();
        if (equal == counterexample) throw new AssertionError("Unexpected Alloy result for " + left + " = " + right);
    }
}
