package is.fivefivefive.CanDis.ablation;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import is.fivefivefive.CanDis.Canonical;
import is.fivefivefive.CanDis.CanonicalAlloyPipeline;
import is.fivefivefive.CanDis.adapter.AlloyAstTermAdapter;
import is.fivefivefive.CanDis.core.egraph.*;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import kodkod.engine.satlab.SATFactory;
import parser.ast.nodes.BinaryFormula;
import parser.ast.nodes.ModelUnit;
import parser.ast.nodes.Node;
import parser.ast.nodes.SigExpr;
import parser.util.AlloyUtil;

/** State- and call-sensitive controls shared by the ablation and production comparators. */
public final class AblationUniverseMembershipTest {
    private static final String DYNAMIC = "var sig A {} sig B {} ";
    private static final String SCOPE = " for 3 but 1..3 steps";
    private static final List<AblationEngine> BASELINES = List.of(new RawEGraph(), new RawDeBruijnEGraph(),
            new JavaEgglog(), new JavaEgglogDeBruijn(), new SlottedEGraph());

    private static AlloyTerm term(ModelUnit tree, String name) {
        var pred = tree.getPredDeclList().stream().filter(p -> p.getName().equals(name)).findFirst().orElseThrow();
        return AlloyAstTermAdapter.fromPredicate(pred);
    }

    private static void compare(String source, String left, String right, boolean expectZero,
            boolean satisfiable, boolean inspectSnapshot) throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, source);
        var tree = new ModelUnit(null, module);
        var a = term(tree, left);
        var b = term(tree, right);
        var egg = JavaEgglog.normalForm(a);
        var slotted = SlottedEGraph.normalForm(a);
        if (egg.equals(JavaEgglog.normalForm(b)) != expectZero
                || slotted.equals(SlottedEGraph.normalForm(b)) != expectZero) {
            throw new AssertionError("Unexpected normal forms: " + a + " -> " + egg + ", " + slotted);
        }
        if (inspectSnapshot && !(egg.toString().contains("BF/NOT_IN") && slotted.toString().contains("BF/NOT_IN"))) {
            throw new AssertionError("Captured membership disappeared: " + egg + ", " + slotted);
        }
        for (AblationEngine engine : BASELINES) {
            int distance = engine.compare(a, b).distance;
            if ((distance == 0) != expectZero) throw new AssertionError(engine.getClass() + ": " + distance + " " + a);
        }
        var visitor = new MASGVisitor(new GlobalVariables(), module);
        visitor.visit(tree, null);
        var l = Canonical.prepare(visitor.getForest().get(visitor.getForestId(left)));
        var r = Canonical.prepare(visitor.getForest().get(visitor.getForestId(right)));
        int fast = Canonical.distance(l, r);
        int certified = CanonicalAlloyPipeline.distance(CanonicalAlloyPipeline.prepare(l), CanonicalAlloyPipeline.prepare(r));
        if ((fast == 0) != expectZero || (certified == 0) != expectZero) {
            throw new AssertionError("Production distances " + fast + "/" + certified + ": " + a);
        }
        var options = new A4Options();
        options.solver = SATFactory.get("sat4j");
        var command = module.getAllCommands().get(module.getAllCommands().size() - 1);
        if (TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, module.getAllReachableSigs(), command,
                options).satisfiable() != satisfiable) throw new AssertionError("Native Alloy disagrees: " + command);
    }

    private static void pair(String declarations, String lhs, String rhs, boolean equivalent) throws Exception {
        compare(declarations + " pred p {" + lhs + "} pred q {" + rhs + "} check {p iff q}" + SCOPE,
                "p", "q", equivalent, !equivalent, false);
    }

    private static void callable(String domain, String membership, String constant, String actual) throws Exception {
        compare(DYNAMIC + "pred p[x:" + domain + "] {" + membership + "} pred q[x:" + domain + "] {" + constant
                        + "} check {p[" + actual + "] iff q[" + actual + "]}" + SCOPE,
                "p", "q", false, true, false);
    }

    private static void checkParserAuthority() throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, DYNAMIC + "pred p {B in univ}");
        var tree = new ModelUnit(null, module);
        Node body = AlloyUtil.unwrapAst(tree.getPredDeclList().get(0).getBody());
        var formula = (BinaryFormula) body;
        var raw = AlloyAstTermAdapter.fromAst(formula);
        var truth = AlloyTerm.atom("CONST", "true");
        if (!JavaEgglog.normalForm(raw).equals(truth)) throw new AssertionError("Missing parser permission");
        // A parser-authenticated subtree cannot confer its source module's facts on a different root.
        var other = new ModelUnit(null, CompUtil.parseEverything_fromString(A4Reporter.NOP, DYNAMIC + "pred q {no none}"));
        other.getPredDeclList().get(0).setBody(tree.getPredDeclList().get(0).getBody());
        var graft = term(other, "q");
        if (!JavaEgglog.normalForm(graft).toString().contains("BF/IN")
                || !SlottedEGraph.normalForm(graft).toString().contains("BF/IN"))
            throw new AssertionError("Foreign parser membership was accepted");
        var wrapper = AlloyTerm.node("PREDICATE", raw);
        if (!JavaEgglog.normalForm(wrapper).toString().contains("BF/IN"))
            throw new AssertionError("Synthetic container conferred parser authority");
        ((SigExpr) AlloyUtil.unwrapAst(formula.getLeft())).setName("forged");
        if (JavaEgglog.normalForm(AlloyAstTermAdapter.fromAst(formula)).equals(truth))
            throw new AssertionError("Edited parser leaf retained the membership permission");
        var fabricated = raw.withChildren(List.of(AlloyTerm.atom("VAR", "fake"), AlloyTerm.atom("CONST", "univ")));
        if (JavaEgglog.normalForm(fabricated).equals(truth)) throw new AssertionError("Edited term retained permission");
    }

    public static void main(String[] args) throws Exception {
        for (boolean negative : List.of(false, true)) {
            String op = negative ? " not in univ" : " in univ";
            String constant = negative ? "some none" : "no none";
            pair(DYNAMIC, "A'" + op, constant, false);
            pair(DYNAMIC, "A" + op, constant, true);
            pair(DYNAMIC, "B'" + op, constant, true);
            pair(DYNAMIC, "let x = A' | x" + op, constant, false);
            callable("B", "x" + op, constant, "A'+B");
            for (String multiplicity : List.of("one", "some")) {
                callable(multiplicity + " A", negative ? "x not in none" : "x in none",
                        negative ? "no none" : "some none", "none");
            }
        }
        pair("sig A {} var sig Moving in A {} ", "all x:A | eventually (x in univ)", "all x:A | eventually (no none)", true);
        pair(DYNAMIC, "some x:A | eventually (x not in univ)", "some none", false);
        Path root = Path.of(System.getProperty("acgn.test.repoRoot", "."));
        String corpus = Files.readString(root.resolve("classified-data/trash_ltl/over/Eqz4jCpKro7rTzZhD_inv5.als"));
        compare(corpus + "\nrun {inv5}" + SCOPE, "inv5", "inv5c", false, true, true);
        var local = new ModelUnit(null, CompUtil.parseEverything_fromString(A4Reporter.NOP,
                DYNAMIC + "pred p {all x:A | x in univ}"));
        if (!SlottedEGraph.normalForm(term(local, "p")).toString().contains("BF/IN"))
            throw new AssertionError("Local variable support must be independently established in a changing universe");
        checkParserAuthority();
        System.out.println("AblationUniverseMembershipTest passed");
    }
}
