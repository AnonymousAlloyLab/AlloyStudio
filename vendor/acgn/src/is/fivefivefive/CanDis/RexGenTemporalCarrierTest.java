package is.fivefivefive.CanDis;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import parser.ast.nodes.ModelUnit;
import parser.util.AlloyUtil;

/** Native temporal witnesses for the current-state carrier and identity guards. */
final class RexGenTemporalCarrierTest {
    private record Pair(String lhs, String rhs, boolean equal) {}

    static void check() throws Exception {
        var pairs = List.of(
                new Pair("A' in A", "no none", false),
                new Pair("r'.A' in A", "no none", false),
                new Pair("r' in A->A", "no none", false),
                new Pair("after (A' in A)", "after (no none)", false),
                new Pair("always (after (r'.A' in A))", "always (after (no none))", false),
                new Pair("all x: A | after after (x in A)", "all x: A | after after (no none)", false),
                new Pair("ahead in A", "no none", false),
                new Pair("all x: A' | x in A", "no none", false),
                new Pair("A' in (A+B)", "no none", false),
                new Pair("r'.A' + A = A", "no none", false),
                new Pair("(A->A) + r' = A->A", "no none", false),
                new Pair("A' in univ", "no none", false),
                new Pair("A' not in univ", "some none", false),
                new Pair("A' + univ = univ", "no none", false),
                new Pair("A' & univ = A'", "no none", false),
                new Pair("no (A' - univ)", "no none", false),
                new Pair("iden.A' = A'", "no none", false),
                new Pair("r' :> univ = r'", "no none", false),
                new Pair("A <: r' = r'", "no none", false),
                new Pair("A'.(*(r' :> A')) = A'", "no none", false),
                new Pair("A.r in A", "no none", true),
                new Pair("A in univ", "no none", true),
                new Pair("B' in univ", "no none", true),
                new Pair("A.(*r) = A", "no none", true));
        checkPairs("var sig A {var r: set A} sig B {} fun ahead: set A {A'}", pairs);
        checkedNestedLatticeAbsorption();
    }

    private static void checkedNestedLatticeAbsorption() throws Exception {
        Path file = Path.of(System.getProperty("acgn.test.repoRoot", "."),
                "classified-data/trash_ltl/correct/4f48GoHsnP2knffog_inv17.als");
        var module = AlloyUtil.compileAlloyModule(file.toString());
        var visitor = new MASGVisitor(new GlobalVariables(), module);
        visitor.visit(new ModelUnit(null, module), null);
        var left = Canonical.prepare(visitor.getForest().get(visitor.getForestId("inv17")));
        var right = Canonical.prepare(visitor.getForest().get(visitor.getForestId("inv17c")));
        var certifiedLeft = CanonicalAlloyPipeline.prepare(left);
        var certifiedRight = CanonicalAlloyPipeline.prepare(right);
        if (!certifiedLeft.equivalentTo(certifiedRight) || Canonical.distance(left, right) != 0
                || CanonicalAlloyPipeline.distance(certifiedLeft, certifiedRight) != 0) {
            throw new AssertionError("Nested intersection lost the certified zero for " + file);
        }
        var replay = NativeOperationComparison.compare(left, right, certifiedLeft, certifiedRight);
        if (replay.status() != NativeOperationComparison.Status.MATCHED
                || !replay.evidence().getBoolean("sourceCertificatesChecked")
                || !replay.evidence().getBoolean("fixedChoiceReplaysChecked")) {
            throw new AssertionError(file + ": " + replay.reason());
        }
        var pairs = new ArrayList<Pair>();
        var terms = List.of("File'", "File", "Trash");
        for (String op : List.of("&", "+")) {
            String rhs = op.equals("&") ? "always no (Trash & File')" : "always no (File + File')";
            for (int i = 0; i < terms.size(); i++) {
                for (int j = 0; j < terms.size(); j++) {
                    if (i == j) continue;
                    String a = terms.get(i), b = terms.get(j), c = terms.get(3 - i - j);
                    pairs.add(new Pair("always no ((" + a + op + b + ")" + op + c + ")", rhs, true));
                    pairs.add(new Pair("always no (" + a + op + "(" + b + op + c + "))", rhs, true));
                }
            }
        }
        pairs.add(new Pair("always no ((File' & File) & Trash)", "always no Trash", false));
        pairs.add(new Pair("always no ((File' + File) + Trash)", "always no File'", false));
        checkPairs("var sig File {} var sig Trash in File {}", pairs);
    }

    private static void checkPairs(String signatures, List<Pair> pairs) throws Exception {
        StringBuilder model = new StringBuilder(signatures).append('\n');
        for (int i = 0; i < pairs.size(); i++) {
            model.append("pred left").append(i).append(" {").append(pairs.get(i).lhs).append("}\n")
                    .append("pred right").append(i).append(" {").append(pairs.get(i).rhs).append("}\n")
                    .append("check {left").append(i).append(" iff right").append(i)
                    .append("} for 3 but 1..3 steps\n");
        }
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, model.toString());
        var visitor = new MASGVisitor(new GlobalVariables(), module);
        visitor.visit(new ModelUnit(null, module), null);
        var options = new A4Options();
        options.solver = kodkod.engine.satlab.SATFactory.get("sat4j");
        for (int i = 0; i < pairs.size(); i++) {
            var pair = pairs.get(i);
            var left = Canonical.prepare(visitor.getForest().get(visitor.getForestId("left" + i)));
            var right = Canonical.prepare(visitor.getForest().get(visitor.getForestId("right" + i)));
            boolean fast = Canonical.distance(left, right) == 0;
            var certifiedLeft = CanonicalAlloyPipeline.prepare(left);
            var certifiedRight = CanonicalAlloyPipeline.prepare(right);
            boolean certified = CanonicalAlloyPipeline.distance(certifiedLeft, certifiedRight) == 0;
            boolean counterexample = TranslateAlloyToKodkod.execute_command(A4Reporter.NOP,
                    module.getAllReachableSigs(), module.getAllCommands().get(i), options).satisfiable();
            if (fast != pair.equal || certified != pair.equal || counterexample == pair.equal) {
                throw new AssertionError(pair + " fast=" + fast + " certified=" + certified + " SAT=" + counterexample);
            }
        }
        System.out.println("RexGen mutable carriers: " + pairs.size() + " pairs at scope 3, traces of 1 to 3 states");
    }
}
