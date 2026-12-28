package is.fivefivefive.CanDis;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import is.fivefivefive.CanDis.theory.CertificateVerifier;
import is.fivefivefive.CanDis.theory.GuardedJoinSourceFiber;
import is.fivefivefive.CanDis.theory.TheoryAlloyAdapter;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import parser.ast.nodes.ModelUnit;

/** Source occurrence accounting must survive the two local-domain passes. */
public final class AmbientJoinReplayRegressionTest {
    private static void check(boolean ok, String message) {
        if (!ok) throw new AssertionError(message);
    }

    private static MASGVisitor visit(CompModule module, boolean focused) {
        var visitor = focused
                ? new MASGVisitor(new GlobalVariables(), Set.of("inv15", "inv15c"), module)
                : new MASGVisitor(new GlobalVariables(), module);
        visitor.visit(new ModelUnit(null, module), null);
        return visitor;
    }

    private static Canonical.Prepared independent(CompModule module, String name) {
        var visitor = visit(module, false);
        return Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId(name)));
    }

    private static void checkSources(Canonical.Prepared student) {
        var forms = student.normalizedForms();
        var adapter = TheoryAlloyAdapter.adapt(forms, student.semanticProfile());
        adapter.requireRepairProjectionSources(forms);
        var artifact = adapter.semanticArtifact();
        Set<String> seen = new HashSet<>();
        for (var proof : artifact.guardedJoinConstructions()) {
            CertificateVerifier.verify(proof);
            String path = proof.sourceOccurrencePath();
            check(seen.add(path), "repeated JOIN proof at " + path);
            var parts = path.split("/");
            var node = forms.get(Integer.parseInt(parts[1])).getCertificationMatrixEGraph();
            for (int i = 3; i < parts.length; i += 2) {
                node = node.getChildren().get(Integer.parseInt(parts[i + 1]));
            }
            proof.requireOriginalMatches(node, path);
        }
        check(seen.size() == 6, "incomplete JOIN inventory " + seen);
        var domains = adapter.localBinderDescriptors().values().stream()
                .flatMap(d -> d.coordinates().stream()).map(c -> c.domain()).toList();
        check(domains.size() == 2 && !domains.get(0).equals(domains.get(1)),
                "distinct grade domains collapsed");
        GuardedJoinSourceFiber.bindWithEvidence(artifact, forms);

        var duplicate = new ArrayList<>(artifact.guardedJoinConstructions());
        duplicate.add(duplicate.get(0));
        try {
            GuardedJoinSourceFiber.bindWithEvidence(artifact.withGuardedJoinConstructions(duplicate), forms);
            throw new AssertionError("injected duplicate proof accepted");
        } catch (IllegalArgumentException expected) {
            // The artifact can already reject a changed construction ledger.
        }
    }

    private static void replay(Canonical.Prepared student, Canonical.Prepared target, boolean ranking) {
        checkSources(student);
        int fast = Canonical.distance(student, target);
        var a = CanonicalAlloyPipeline.prepare(student);
        var b = CanonicalAlloyPipeline.prepare(target);
        int certified = ranking
                ? CanonicalAlloyPipeline.distance(a.compactForComparison(), b.compactForComparison())
                : CanonicalAlloyPipeline.distance(a, b);
        check(fast == 89 && certified == fast, "inv15 baseline changed " + fast + "/" + certified);
        var result = NativeOperationComparison.compare(student, target, a, b);
        check(result.status() == NativeOperationComparison.Status.MATCHED, result.reason());
    }

    private static void groupedPrefix() {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, """
                sig A { r : set A }
                pred grouped[p : set A] { one x, y : p, z : y.r | x = y and z in x.r }
                pred separate[p, q : set A] { one x, y : p, z : q | x = y and z in y.r }
                """);
        for (String name : List.of("grouped", "separate")) {
            var prepared = independent(module, name);
            var adapter = TheoryAlloyAdapter.adapt(prepared.normalizedForms(), prepared.semanticProfile());
            var domains = adapter.localBinderDescriptors().values().stream()
                    .flatMap(d -> d.coordinates().stream()).map(c -> c.domain()).toList();
            check(domains.size() == 3 && new HashSet<>(domains).size() == 2,
                    "lost grouped or later domain in " + name);
            CanonicalAlloyPipeline.prepare(prepared);
        }
    }

    public static void main(String[] args) throws Exception {
        groupedPrefix();
        for (String id : List.of("rFL6zsFSZX8MDmRSz", "zgCqBbicoMkPiGot3")) {
            var file = Path.of("classified-data", "coursesOld", "both", id + "_inv15.als");
            var module = CompUtil.parseEverything_fromFile(A4Reporter.NOP, new HashMap<>(),
                    file.toRealPath().toString());
            var v = visit(module, true);
            var pair = Canonical.prepareTogether(v.getForest().get(v.getForestId("inv15")),
                    v.getForest().get(v.getForestId("inv15c")));
            replay(pair.left(), pair.right(), false);
            replay(independent(module, "inv15"), independent(module, "inv15c"), true);
        }
        System.out.println("Local JOIN domains passed joint and independent replay");
    }
}
