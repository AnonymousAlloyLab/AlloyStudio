package is.fivefivefive.CanDis.core;

import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import is.fivefivefive.ACGN.alloy.SigSymbol;
import is.fivefivefive.CanDis.core.EGraphNode.EClassRef;
import is.fivefivefive.CanDis.core.EGraphNode.Opcode;
import is.fivefivefive.CanDis.theory.LeanVerifiedRewrite;
import java.util.List;
import java.util.Map;
import parser.ast.nodes.ResolvedBindingOrigins.Slot;

/** Guarded join identities from Wang et al., ABZ 2018, Table 1. */
final class RexGenJoinRules {
    private RexGenJoinRules() {}

    @LeanVerifiedRewrite("R0-REL-036")
    static EGraphNode rewrite(EGraphNode owner, Map<String, List<Slot>> bindings) {
        if (!EGraphNode.isExactRelationNode(owner) || owner.getChildClasses().size() != 2
                || !owner.getExactAlloyType().hasParserAuthenticatedAncestry()) return null;
        EClassRef left = owner.getChildClasses().get(0).canonical();
        EClassRef right = owner.getChildClasses().get(1).canonical();
        try {
            if (owner.getOpcode() == Opcode.INTERSECT && owner.isSetFlexibleArity()
                    && node(left).getOpcode() == Opcode.JOIN && node(right).getOpcode() == Opcode.JOIN
                    && owner.getExactAlloyType().sameOccurrenceEvidenceAs(
                            ExactAlloyType.parserCertifiedRelationIntersection(List.of(type(left), type(right))))) {
                return singletonIntersection(owner, left, right, bindings);
            }
            if (owner.getOpcode() != Opcode.JOIN || !(isJoinOperand(left) || isJoinOperand(right))
                    || !owner.getExactAlloyType().sameOccurrenceEvidenceAs(
                    ExactAlloyType.parserCertifiedRelationalJoin(type(left), type(right)))) return null;
            EGraphNode result = oneSide(owner, left, right, true, bindings);
            return result != null ? result : oneSide(owner, right, left, false, bindings);
        } catch (IllegalArgumentException | IllegalStateException unsupportedType) {
            return null;
        }
    }

    private static boolean isJoinOperand(EClassRef ref) {
        return switch (node(ref).getOpcode()) {
            case ARROW, TRANSPOSE, CLOSURE, RCLOSURE -> true;
            default -> false;
        };
    }

    /** The boundary lies on the left for a.(b->c), on the right for (c->b).a. */
    private static EGraphNode oneSide(EGraphNode owner, EClassRef outside, EClassRef inside,
            boolean boundaryOnLeft, Map<String, List<Slot>> bindings) {
        EGraphNode inner = node(inside);
        if (inner.getOpcode() == Opcode.ARROW && inner.getChildClasses().size() == 2) {
            return joinProduct(owner, outside, inside, boundaryOnLeft, bindings);
        }
        if (arity(outside) != 1 || inner.getChildClasses().size() != 1 || arity(inside) != 2) return null;
        EClassRef relation = child(inside, 0);
        if (arity(relation) != 2) return null;
        if (inner.getOpcode() == Opcode.TRANSPOSE
                && type(inside).sameOccurrenceEvidenceAs(ExactAlloyType.parserCertifiedTranspose(type(relation)))) {
            return join(owner, outside, relation, !boundaryOnLeft, owner.getExactAlloyType());
        }
        if (inner.getOpcode() == Opcode.CLOSURE && (endpointBound(outside, relation, boundaryOnLeft)
                || endpointBound(outside, relation, !boundaryOnLeft))) {
            EGraphNode result = join(owner, outside, relation, boundaryOnLeft, null);
            if (result.getExactAlloyType().isParserCertifiedSetSubfamilyOf(owner.getExactAlloyType())) return result;
        }
        if (inner.getOpcode() == Opcode.RCLOSURE && EGraphNode.hasCurrentUniverseEvidence(node(outside))
                && endpointBound(outside, relation, !boundaryOnLeft)
                && type(outside).isParserCertifiedSetSubfamilyOf(owner.getExactAlloyType())) {
            return EGraphNode.identityInvocationRepresentative(outside);
        }
        return null;
    }

    private static EGraphNode joinProduct(EGraphNode owner, EClassRef outside, EClassRef inside,
            boolean boundaryOnLeft, Map<String, List<Slot>> bindings) {
        if (EGraphNode.isIdentityRelation(node(outside))) return null;
        EGraphNode inner = node(inside);
        EClassRef boundary = child(inside, boundaryOnLeft ? 0 : 1);
        EClassRef retained = child(inside, boundaryOnLeft ? 1 : 0);
        if (!type(inside).sameOccurrenceEvidenceAs(ExactAlloyType.parserCertifiedCartesianProduct(
                List.of(type(child(inside, 0)), type(child(inside, 1)))))) return null;
        if (arity(outside) == 1 && arity(boundary) == 1) {
            if (differenceRemoves(outside, boundary) || differenceRemoves(boundary, outside)) {
                EGraphNode empty = EGraphNode.derivedSetConstant(owner, owner.getId(), "none",
                        owner.getExactAlloyType());
                empty.preserveSourceOccurrenceLineageFrom(owner);
                return empty;
            }
            if (EGraphNode.sameCertifiedContainerInvocation(outside, boundary)
                    && (multiplicity(outside, boundary, bindings, true) || retainedWitness(outside, retained))
                    && owner.getExactAlloyType().sameOccurrenceEvidenceAs(type(retained))) {
                return EGraphNode.identityInvocationRepresentative(retained);
            }
            return null; // The proposed inner join would have arity zero.
        }
        // An already-disjoint static join records a typed-empty boundary
        // certificate. Retain that original boundary and its witnesses.
        if (owner.getExactAlloyType().kind() != ExactAlloyType.Kind.EMPTY_RELATION
                && arity(outside) + arity(boundary) > 2) {
            EGraphNode joined = join(owner, outside, boundary, boundaryOnLeft, null);
            List<EClassRef> factors = boundaryOnLeft ? List.of(joined.getEClassRef(), retained)
                    : List.of(retained, joined.getEClassRef());
            EGraphNode product = EGraphNode.buildDerivedPlainProduct(owner, inner, factors, 0);
            if (owner.getExactAlloyType().sameOccurrenceEvidenceAs(product.getExactAlloyType())) {
                product.preserveSourceOccurrenceLineageFrom(owner);
                return product;
            }
        }
        return null;
    }

    private static EGraphNode join(EGraphNode owner, EClassRef outside, EClassRef inside,
            boolean outsideFirst, ExactAlloyType expected) {
        return EGraphNode.buildDerivedJoin(owner, owner, outsideFirst ? outside : inside,
                outsideFirst ? inside : outside, expected);
    }

    private static boolean differenceRemoves(EClassRef candidate, EClassRef removed) {
        EGraphNode diff = node(candidate);
        return diff.getOpcode() == Opcode.MINUS && "BOPEXPR_MINUS".equals(diff.getSourceName())
                && diff.getChildClasses().size() == 2
                && type(candidate).sameOccurrenceEvidenceAs(ExactAlloyType.parserCertifiedRelationDifference(
                        type(child(candidate, 0)), type(child(candidate, 1))))
                && EGraphNode.sameCertifiedContainerInvocation(child(candidate, 1), removed);
    }

    /** Both reads of a matched variable must resolve to the very same issued
     * declaration at their actual invocation. Bare e-classes have no lexical facts. */
    private static boolean multiplicity(EClassRef first, EClassRef second, Map<String, List<Slot>> bindings,
            boolean nonempty) {
        SigSymbol signature = node(first).authenticatedSignature();
        if (signature != null) {
            SigSymbol repeated = node(second).authenticatedSignature();
            return repeated != null && signature.isSameParserSignatureAs(repeated)
                    && (nonempty ? signature.isParserNonemptySignature() : signature.isParserAtMostOneSignature());
        }
        Slot slot = NormalForm.guardedReadSlot(EGraphNode.identityInvocationRepresentative(first), bindings);
        if (slot == null || slot != NormalForm.guardedReadSlot(
                EGraphNode.identityInvocationRepresentative(second), bindings)) return false;
        return slot.authorizesOne() || (nonempty ? slot.authorizesSome() : slot.authorizesLone());
    }

    /** A primitive static carrier contains each certified subtype column in all states.
     * Subset signatures erase to their upper bound in Alloy Type. */
    private static boolean staticPrimitive(EClassRef carrier) {
        EGraphNode node = node(carrier);
        return EGraphNode.isParserAuthenticatedPrimitiveCarrier(node, type(carrier))
                && !node.authenticatedSignature().isParserVariableSignature();
    }

    /** A restriction or a Cartesian factor witnesses its own endpoint for
     * arbitrary unary carriers. A full primitive signature can also use the
     * parser's bound for that column, evaluated at the appropriate state. */
    static boolean endpointBound(EClassRef carrier, EClassRef relation, boolean domain) {
        if (arity(carrier) != 1 || arity(relation) != 2
                || !type(carrier).sharesParserModuleAuthorityWith(type(relation))) return false;
        EClassRef restriction = EGraphNode.certifiedEndpointRestriction(relation, domain);
        if (restriction != null && EGraphNode.sameCertifiedContainerInvocation(restriction, carrier)) return true;
        if (node(relation).getOpcode() == Opcode.ARROW && node(relation).getChildClasses().size() == 2) {
            EClassRef left = child(relation, 0), right = child(relation, 1);
            if (type(relation).sameOccurrenceEvidenceAs(ExactAlloyType.parserCertifiedCartesianProduct(
                    List.of(type(left), type(right))))
                    && EGraphNode.sameCertifiedContainerInvocation(domain ? left : right, carrier)) return true;
        }
        EGraphNode bound = node(carrier);
        int endpoint = domain ? 0 : 1;
        if (EGraphNode.isSetConstant(bound, "univ")) return EGraphNode.hasCurrentUniverseEvidence(node(relation), endpoint);
        if (bound.authenticatedSignature() != null
                && JoinColumnSupport.supports(node(relation), endpoint, bound.authenticatedSignature())) return true;
        if (!EGraphNode.hasSourceTypeBound(node(relation))
                || !EGraphNode.isParserAuthenticatedPrimitiveCarrier(bound, type(carrier))
                || bound.authenticatedSignature().isParserVariableSignature()
                        && !EGraphNode.hasCurrentCarrierEvidence(node(relation))) return false;
        return type(relation).ancestryAlternatives().stream()
                .allMatch(tuple -> tuple.get(endpoint).contains(bound.getSourceName()));
    }

    private static boolean retainedWitness(EClassRef carrier, EClassRef retained) {
        if (!staticPrimitive(carrier) || !type(carrier).sharesParserModuleAuthorityWith(type(retained))
                || type(retained).kind() != ExactAlloyType.Kind.RELATION) return false;
        if (!EGraphNode.hasSourceTypeBound(node(retained))) {
            for (int i = 0; i < type(retained).relationArity(); i++) {
                if (JoinColumnSupport.supports(node(retained), i, node(carrier).authenticatedSignature())) return true;
            }
            return false;
        }
        String name = node(carrier).getSourceName();
        return type(retained).ancestryAlternatives().stream()
                .allMatch(tuple -> tuple.stream().anyMatch(column -> column.contains(name)));
    }

    private static EGraphNode singletonIntersection(EGraphNode owner, EClassRef first, EClassRef second,
            Map<String, List<Slot>> bindings) {
        if (!certifiedJoin(first) || !certifiedJoin(second)) return null;
        for (int side = 0; side < 2; side++) {
            EClassRef boundary = child(first, side);
            EClassRef repeated = child(second, side);
            if (!multiplicity(boundary, repeated, bindings, false)
                    || !EGraphNode.sameCertifiedContainerInvocation(boundary, repeated)) continue;
            EClassRef intersection = EGraphNode.buildDerivedRelationLattice(owner, Opcode.INTERSECT,
                    List.of(child(first, 1 - side), child(second, 1 - side)));
            return join(owner, boundary, intersection, side == 0, owner.getExactAlloyType());
        }
        return null;
    }

    private static boolean certifiedJoin(EClassRef ref) {
        return node(ref).getOpcode() == Opcode.JOIN && node(ref).getChildClasses().size() == 2
                && type(ref).sameOccurrenceEvidenceAs(ExactAlloyType.parserCertifiedRelationalJoin(
                        type(child(ref, 0)), type(child(ref, 1))));
    }

    private static EGraphNode node(EClassRef ref) { return ref.getEClass().getRepresentative(); }
    private static ExactAlloyType type(EClassRef ref) {
        ExactAlloyType exact = node(ref).getExactAlloyType();
        if (exact == null || !exact.hasParserAuthenticatedAncestry()) {
            throw new IllegalArgumentException("A RexGen join coordinate requires a parser-authenticated type");
        }
        return exact;
    }
    private static int arity(EClassRef ref) { return EGraphNode.isExactRelationNode(node(ref)) ? type(ref).relationArity() : 0; }
    private static EClassRef child(EClassRef parent, int index) {
        return EGraphNode.composeInvocation(parent.canonical(), node(parent).getChildClasses().get(index)).canonical();
    }
}
