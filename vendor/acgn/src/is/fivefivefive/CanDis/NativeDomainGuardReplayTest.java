package is.fivefivefive.CanDis;

import java.util.ArrayDeque;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompUtil;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import is.fivefivefive.CanDis.core.EGraphNode;
import is.fivefivefive.CanDis.core.EGraphNode.Opcode;
import is.fivefivefive.CanDis.theory.GuardedJoinSourceFiber;
import is.fivefivefive.CanDis.theory.TheoryAlloyAdapter;
import parser.ast.nodes.ModelUnit;

/** Generated membership variables and relative proof paths through local set operands. */
public final class NativeDomainGuardReplayTest {
    private static int checks;

    private static void check(boolean condition, String message) {
        checks++;
        if (!condition) throw new AssertionError(message);
    }

    private static Canonical.Roots prepare(String text) throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, text);
        var visitor = new MASGVisitor(new GlobalVariables(), module);
        visitor.visit(new ModelUnit(null, module), null);
        var forest = visitor.getForest();
        return Canonical.prepareTogether(forest.get(visitor.getForestId("a")),
                forest.get(visitor.getForestId("b")));
    }

    private static String replay(Canonical.Prepared left, Canonical.Prepared right) {
        var a = CanonicalAlloyPipeline.prepare(left);
        var b = CanonicalAlloyPipeline.prepare(right);
        var fast = Canonical.distanceBreakdown(left, right);
        var cert = CanonicalAlloyPipeline.distanceEvaluation(a, b);
        var comparison = NativeOperationComparison.compare(left, right, a, b).bindScanCosts(
                new int[]{fast.distance(), fast.temporalDistance(), fast.quantifierDistance(), fast.matrixDistance()},
                new int[]{cert.distance(), cert.temporalDistance(), cert.quantifierDistance(), cert.matrixDistance()});
        check(comparison.status() == NativeOperationComparison.Status.MATCHED,
                "Unmatched replay " + comparison.status() + " " + comparison.reason());
        var evidence = comparison.evidence();
        check(evidence.getBoolean("sourceCertificatesChecked") && evidence.getBoolean("fixedChoiceReplaysChecked")
                && evidence.getBoolean("endpointCorrespondenceChecked"), "Missing source or replay check");
        if (left.normalizedForms().size() > 1 || right.normalizedForms().size() > 1) {
            check(evidence.getBoolean("orderedBlockEffectsEqual"), "Temporal action blocks differ");
        } else {
            check(evidence.getJSONArray("fastActions").similar(evidence.getJSONArray("certifiedActions")),
                    "Ordered actions differ");
        }
        check(!evidence.getBoolean("complete"), "Local checks cannot establish full certification");
        return a.digest() + "/" + b.digest() + "/" + fast.distance();
    }

    private static void relation(String model, int arity, Opcode polarity) throws Exception {
        var pair = prepare(model);
        var form = pair.left().normalizedForms().get(0);
        var slot = form.getMatrixQuantiVars().get(0);
        var exact = slot.getExactAlloyType();
        check(exact.hasParserAuthenticatedAncestry() && exact.relationArity() == arity, "Binding type");
        for (var root : List.of(form.getCertificationMatrixEGraph(), form.getMatrixEGraph())) {
            var pending = new ArrayDeque<EGraphNode>();
            pending.add(root);
            var lineages = new HashSet<Long>();
            int guards = 0;
            while (!pending.isEmpty()) {
                var node = pending.remove();
                pending.addAll(node.getChildren());
                if (node.getOpcode() == polarity && node.getSourceName() == null
                        && slot.getName().equals(node.getChildren().get(0).getAlphaName())) guards++;
                if (node.getOpcode() != Opcode.VARIABLE || !slot.getName().equals(node.getAlphaName())) continue;
                check(exact.sameOccurrenceEvidenceAs(node.getExactAlloyType()), "Lost columns or parser owner");
                check(node.getSemanticIdentity() != null && slot.getOriginalNames().contains(node.getSemanticIdentity()),
                        "Lost source resolution");
                check(lineages.add(node.getSourceOccurrenceLineage()), "Reused occurrence");
            }
            check(guards == 1 && lineages.size() >= 2, "Expected guard and body reads");
        }
        replay(pair.left(), pair.right());
        replay(pair.right(), pair.left());
    }

    private static String temporal(boolean swapFirst, boolean swapSecond) throws Exception {
        String first = swapFirst ? "Entry & *r.(t.p)" : "*r.(t.p) & Entry";
        String second = swapSecond ? "e.*r & *r.(t.p)" : "*r.(t.p) & e.*r";
        var pair = prepare("""
                sig A { r: set A }
                sig Entry in A {}
                sig B { var p: lone A }
                pred a {}
                pred b { all t:B | always (some t.p implies
                  some e: %s | all x: %s | once t.p = x) }
                """.formatted(first, second));
        var forms = pair.right().normalizedForms();
        var artifact = TheoryAlloyAdapter.adapt(forms, pair.right().semanticProfile()).semanticArtifact();
        var binding = GuardedJoinSourceFiber.bindWithEvidence(artifact, forms);
        check(artifact.guardedJoinConstructions().size() == 6, "Original proof count");
        check(binding.duplicates().size() == 2 && binding.erased().isEmpty(), "Two duplicates, no erasures");
        var accounted = new HashSet<>();
        for (var fiber : binding.live().values()) accounted.addAll(fiber.premises());
        for (var duplicate : binding.duplicates()) {
            duplicate.requireMatches(forms);
            check(duplicate.ownerPhase() == 1, "Wrong phase");
            check(duplicate.removedPremise().sourceOccurrenceLineage()
                    != duplicate.retainedPremise().sourceOccurrenceLineage(), "Guard occurrences identified");
            check(accounted.contains(duplicate.retainedPremise()), "Retained JOIN missing");
            check(accounted.add(duplicate.removedPremise()), "Duplicate receipt reused");
        }
        check(accounted.equals(Set.copyOf(artifact.guardedJoinConstructions())), "Missing source proof");
        return replay(pair.left(), pair.right()) + "/" + replay(pair.right(), pair.left());
    }

    public static void main(String[] args) throws Exception {
        relation("""
                sig A { r, s: set B } sig B {}
                pred a { all x: A<:r | x in x.(A<:s) }
                pred b { all y: A | y.r in y.s }
                """, 2, Opcode.NOT_IN);
        for (int arity : List.of(2, 3)) {
            String type = String.join(" -> ", java.util.Collections.nCopies(arity, "A"));
            relation("""
                    sig A {}
                    pred emptyRelation[r: %s] { no r }
                    pred a { some r: %s | emptyRelation[r] }
                    pred b { some A }
                    """.formatted(type, type), arity, Opcode.IN);
        }
        String control = temporal(false, false);
        for (int bits = 1; bits < 4; bits++) {
            check(control.equals(temporal((bits & 1) != 0, (bits & 2) != 0)), "Order changed keys or cost");
        }
        System.out.println("NativeDomainGuardReplayTest passed " + checks + " checks");
    }
}
