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
import java.util.Set;
import parser.ast.nodes.ModelUnit;

/** Bounded source checks and independent key and distance controls. */
public final class TemporalReplayRegressionTest {
    private static final String FILES = """
            var sig File {}
            var sig Trash, Protected in File {}
            """;

    private TemporalReplayRegressionTest() { }

    public static void main(String[] args) throws Exception {
        check(FILES, "all f: File | (eventually f in Trash) iff (eventually f not in Trash)",
                "all f: File | (always f in Trash) or (always f not in Trash)", true);
        check(FILES, "all p: Protected | (always p in File - Protected) iff (after p in Trash)",
                "all p: Protected | (always p in File - Protected) iff (after p not in Trash)", true);
        check(FILES, "(some File) iff ((some Trash) until (some Protected))",
                "(no File) iff ((some Trash) until (some Protected))", true);
        String negative = check(FILES, "not (always some Trash)", "always some Trash", true);
        require(negative.contains("eventually"), "Single negative occurrence lost its legal dual");
        check(FILES, "all f: Protected | f not in Protected implies before f in Trash",
                "all f: File | before f in Trash", true);
        check(FILES, "always (all f: Protected | f not in Protected implies once f in Trash)",
                "always (all f: File | once f in Trash)", true);
        check("""
                sig User { posts: set Photo }
                sig Influencer extends User {}
                sig Photo { date: one Day }
                sig Day {}
                """, "all i: Influencer | i.posts.date - Day = none", "no Influencer", false);
        System.out.println("TemporalReplayRegressionTest passed");
    }

    private static String check(String declarations, String source, String control,
            boolean temporal) throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, declarations
                + "\npred original { " + source + " }\npred other { " + control + " }\n");
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of("original", "other"), module);
        visitor.visit(new ModelUnit(null, module), null);
        var original = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("original")));
        var other = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId("other")));
        String text = CanonicalBacktranslator.formula(original.normalizedForms());
        Expr before = CompUtil.parseOneExpression_fromString(module, "original[]");
        Expr after = CompUtil.parseOneExpression_fromString(module, text);
        Expr alternative = CompUtil.parseOneExpression_fromString(module, "other[]");
        require(sat(module, before.iff(alternative).not(), temporal), "Control not distinguished: " + control);
        require(!sat(module, before.iff(after).not(), temporal), source + " changed to " + text);
        var left = CanonicalAlloyPipeline.prepare(original);
        var right = CanonicalAlloyPipeline.prepare(other);
        require(!left.equivalentTo(right), "Canonical collision: " + source);
        int fast = Canonical.distance(original, other);
        int certified = CanonicalAlloyPipeline.distance(left, right);
        require(fast > 0 && fast == certified, source + " scored " + fast + " and " + certified);
        return text;
    }

    private static boolean sat(CompModule module, Expr difference, boolean temporal) throws Exception {
        var query = module.getAllReachableFacts().and(temporal ? difference.eventually() : difference);
        var command = temporal ? new Command(false, 3, 4, 3, 1, 3, null, query)
                : new Command(false, 3, 4, 3, null, query);
        var options = new A4Options();
        options.noOverflow = true;
        return TranslateAlloyToKodkod.execute_command(A4Reporter.NOP,
                module.getAllReachableSigs(), command, options).satisfiable();
    }

    private static void require(boolean condition, String detail) {
        if (!condition) throw new AssertionError(detail);
    }
}
