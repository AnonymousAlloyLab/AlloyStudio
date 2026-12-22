package is.fivefivefive.CanDis.core;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Map;

import parser.ast.nodes.ResolvedBindingOrigins;

import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import is.fivefivefive.CanDis.core.EGraphNode.DifferenceCoordinates;
import is.fivefivefive.CanDis.core.EGraphNode.EClassRef;
import is.fivefivefive.CanDis.core.EGraphNode.Opcode;
import is.fivefivefive.CanDis.theory.LeanVerifiedRewrite;

/** Wang et al., ABZ 2018, Tables 1 and 2. All nested operands are in the caller's slot map. */
final class RexGenSetRules {
    private RexGenSetRules() { }

    @LeanVerifiedRewrite("R0-REL-037")
    static EGraphNode rewrite(EGraphNode owner) {
        if (owner.getOpcode() != Opcode.MINUS && owner.getOpcode() != Opcode.PLUS) return null;
        if (owner.getExactAlloyType() == null || !owner.getExactAlloyType().hasParserAuthenticatedAncestry()) {
            return null;
        }
        try {
            EClassRef source = owner.getEClassRef();
            if (owner.getOpcode() == Opcode.PLUS) {
                List<EClassRef> terms = EGraphNode.subsetExpansionTerms(source, Opcode.PLUS);
                if (terms == null) return null;
                for (int i = 0; i < terms.size(); i++) {
                    DifferenceCoordinates removed = EGraphNode.parserCertifiedDifferenceCoordinates(terms.get(i));
                    if (removed == null) continue;
                    for (int j = 0; j < terms.size(); j++) {
                        if (i != j && subset(removed.right, terms.get(j))) {
                            var restored = new ArrayList<>(terms);
                            restored.set(i, removed.left);
                            return project(owner, lattice(owner, Opcode.PLUS, restored));
                        }
                    }
                }
                return null;
            }

            DifferenceCoordinates diff = EGraphNode.parserCertifiedDifferenceCoordinates(source);
            if (diff == null) return null;
            DifferenceCoordinates excluded = EGraphNode.parserCertifiedDifferenceCoordinates(diff.right);
            if (excluded != null && EGraphNode.sameCertifiedContainerInvocation(diff.left, excluded.right)) {
                return project(owner, diff.left);
            }
            // (a + b) - b and (a & b) - (a & c); delete one redundant occurrence.
            List<EClassRef> summands = EGraphNode.subsetExpansionTerms(diff.left, Opcode.PLUS);
            if (summands != null && summands.size() > 1) {
                for (int i = 0; i < summands.size(); i++) {
                    if (subset(summands.get(i), diff.right)) {
                        var rest = new ArrayList<>(summands);
                        rest.remove(i);
                        return difference(owner, lattice(owner, Opcode.PLUS, rest), diff.right);
                    }
                }
            }
            List<EClassRef> factors = EGraphNode.subsetExpansionTerms(diff.right, Opcode.INTERSECT);
            if (factors != null && factors.size() > 1) {
                for (int i = 0; i < factors.size(); i++) {
                    if (subset(diff.left, factors.get(i))) {
                        var rest = new ArrayList<>(factors);
                        rest.remove(i);
                        return difference(owner, diff.left, lattice(owner, Opcode.INTERSECT, rest));
                    }
                }
            }
        } catch (IllegalArgumentException | IllegalStateException rejected) {
            // A parser type mismatch, stale invocation, or cyclic source shape withholds the match.
        }
        return null;
    }

    private static EClassRef lattice(EGraphNode owner, Opcode opcode, List<EClassRef> terms) {
        return terms.size() == 1 ? terms.get(0) : EGraphNode.buildDerivedRelationLattice(owner, opcode, terms);
    }

    private static EGraphNode project(EGraphNode owner, EClassRef result) {
        EGraphNode projected = EGraphNode.identityInvocationRepresentative(result);
        return projected != null && owner.getExactAlloyType().sameOccurrenceEvidenceAs(projected.getExactAlloyType())
                ? projected : null;
    }

    private static EGraphNode difference(EGraphNode owner, EClassRef left, EClassRef right) {
        ExactAlloyType exact = ExactAlloyType.parserCertifiedRelationDifference(type(left), type(right));
        return owner.getExactAlloyType().sameOccurrenceEvidenceAs(exact)
                ? EGraphNode.buildDerivedBinaryRelation(owner, owner, Opcode.MINUS, left, right, exact) : null;
    }

    private static boolean subset(EClassRef left, EClassRef right) {
        return EGraphNode.parserCertifiedStructuralSubset(left, right, new HashSet<>());
    }

    private static EGraphNode node(EClassRef term) {
        return term.canonical().getEClass().getRepresentative();
    }

    private static ExactAlloyType type(EClassRef term) {
        return node(term).getExactAlloyType();
    }

    private static boolean binaryInModule(EClassRef term, ExactAlloyType module) {
        ExactAlloyType exact = type(term);
        return exact != null && (exact.kind() == ExactAlloyType.Kind.RELATION
                || exact.kind() == ExactAlloyType.Kind.EMPTY_RELATION)
                && exact.sharesParserModuleAuthorityWith(module) && exact.relationArity() == 2;
    }

    private static EClassRef child(EClassRef parent, int index) {
        return EGraphNode.composeInvocation(parent.canonical(), node(parent).getChildClasses().get(index));
    }

    /** Table 2.6–8, used by lattice absorption, subtraction and membership. */
    @LeanVerifiedRewrite("R0-REL-037")
    static boolean closureSubset(EClassRef left, EClassRef right,
            Map<String, List<ResolvedBindingOrigins.Slot>> bindings) {
        EGraphNode closure = node(right);
        boolean reflexive = closure.getOpcode() == Opcode.RCLOSURE;
        if ((!reflexive && closure.getOpcode() != Opcode.CLOSURE) || closure.getChildClasses().size() != 1) return false;
        ExactAlloyType module = type(right);
        if (!binaryInModule(right, module) || !binaryInModule(left, module)) return false;
        EClassRef edge = child(right, 0);
        if (!binaryInModule(edge, module)) return false;
        EGraphNode candidate = node(left);
        if (reflexive && candidate.getOpcode() == Opcode.CLOSURE && candidate.getChildClasses().size() == 1
                && binaryInModule(child(left, 0), module)
                && EGraphNode.sameCertifiedContainerInvocation(child(left, 0), edge)) return true;
        if (reflexive && candidate.getOpcode() == Opcode.ARROW && candidate.getChildClasses().size() == 2) {
            EClassRef a = child(left, 0), b = child(left, 1);
            if (!EGraphNode.sameCertifiedContainerInvocation(a, b)
                    || !type(left).sameOccurrenceEvidenceAs(ExactAlloyType.parserCertifiedCartesianProduct(
                            List.of(type(a), type(b))))) return false;
            var signature = node(a).authenticatedSignature();
            if (signature != null && signature.authenticatesExactType(module)
                    && signature.isSameParserSignatureAs(node(b).authenticatedSignature())) {
                return signature.isParserAtMostOneSignature();
            }
            // A quantified atom can come from a primed domain or an earlier
            // state. The identity in *r only contains this state's atoms.
            if (bindings.isEmpty() || !EGraphNode.hasCurrentUniverseEvidence(node(a))
                    || !EGraphNode.hasCurrentUniverseEvidence(node(b))) return false;
            var first = NormalForm.guardedReadSlot(EGraphNode.identityInvocationRepresentative(a), bindings);
            return first != null && (first.authorizesOne() || first.authorizesLone())
                    && first == NormalForm.guardedReadSlot(EGraphNode.identityInvocationRepresentative(b), bindings);
        }
        return positiveJoin(left, edge, module);
    }

    private static boolean positiveJoin(EClassRef term, EClassRef edge, ExactAlloyType module) {
        if (!binaryInModule(term, module)) return false;
        if (EGraphNode.sameCertifiedContainerInvocation(term, edge)) return true;
        EGraphNode join = node(term);
        if (join.getOpcode() != Opcode.JOIN || join.getChildClasses().size() < 2) return false;
        for (int i = 0; i < join.getChildClasses().size(); i++) {
            if (!positiveJoin(child(term, i), edge, module)) return false;
        }
        return true;
    }
}
