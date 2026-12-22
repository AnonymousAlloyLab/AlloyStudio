package is.fivefivefive.CanDis.core;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import is.fivefivefive.CanDis.core.EGraphNode.EClass;
import is.fivefivefive.CanDis.core.EGraphNode.EClassRef;
import is.fivefivefive.CanDis.core.EGraphNode.Opcode;
import is.fivefivefive.CanDis.theory.LeanVerifiedRewrite;

/** Relation-parametric forms of the path and projection equations illustrated by RexGen. */
final class RelationalAlgebraRules {
    private RelationalAlgebraRules() {}

    @LeanVerifiedRewrite("R0-REL-038")
    static EGraphNode rewrite(EGraphNode owner) {
        if (!EGraphNode.isExactRelationNode(owner) || !owner.getExactAlloyType().hasParserAuthenticatedAncestry()) {
            return null;
        }
        List<EClassRef> terms = owner.getChildClasses();
        try {
            return switch (owner.getOpcode()) {
                case INTERSECT -> removeUnobservedIdentity(owner, terms);
                case RCLOSURE -> terms.size() == 1 ? removeDiagonalChanges(owner, terms.get(0)) : null;
                case CLOSURE -> terms.size() == 1 && transitive(terms.get(0), owner.getExactAlloyType(), new HashSet<>())
                        ? retained(terms.get(0), owner.getExactAlloyType()) : null;
                case JOIN -> cancelSemijoin(owner, terms);
                default -> null;
            };
        } catch (IllegalArgumentException | IllegalStateException unsupportedEvidence) {
            return null;
        }
    }

    // For any diagonal pair seen by all the factors, one factor suffices to prove a positive path.
    private static EGraphNode removeUnobservedIdentity(EGraphNode owner, List<EClassRef> terms) {
        if (!owner.isSetFlexibleArity() || terms.size() < 2) return null;
        ExactAlloyType upper = owner.getExactAlloyType();
        for (int i = 0; i < terms.size(); i++) {
            EClassRef star = terms.get(i);
            if (!shape(star, Opcode.RCLOSURE, 1, 2, upper)) continue;
            EClassRef edge = child(star, 0);
            for (int j = 0; j < terms.size(); j++) {
                if (i == j) continue;
                EClassRef observed = terms.get(j);
                // A subrelation and its converse have exactly the same self-loops.
                if (shape(observed, Opcode.TRANSPOSE, 1, 2, upper)) observed = child(observed, 0);
                if (!included(observed, edge)) continue;
                EGraphNode positive = RexGenClosureRules.positive(node(star), edge);
                if (positive == null) return null;
                var factors = new ArrayList<>(terms);
                factors.set(i, positive.getEClassRef());
                return retained(EGraphNode.buildDerivedRelationLattice(owner, Opcode.INTERSECT, factors), upper);
            }
        }
        return null;
    }

    private static EGraphNode removeDiagonalChanges(EGraphNode owner, EClassRef operand) {
        ExactAlloyType upper = owner.getExactAlloyType();
        if (!binary(operand, upper)) return null;
        var difference = EGraphNode.parserCertifiedDifferenceCoordinates(operand);
        if (difference != null) {
            EClassRef left = difference.left, removed = difference.right;
            if (withinCurrentIdentity(removed, upper, new HashSet<>())) return starOf(owner, left);
            if (!shape(left, Opcode.RCLOSURE, 1, 2, upper)) {
                return withinCurrentIdentity(left, upper, new HashSet<>()) ? currentIdentity(owner) : null;
            }
            EGraphNode positive = RexGenClosureRules.positive(node(left), child(left, 0));
            if (positive == null) return null;
            ExactAlloyType exact = ExactAlloyType.parserCertifiedRelationDifference(positive.getExactAlloyType(), type(removed));
            EGraphNode diff = EGraphNode.buildDerivedBinaryRelation(owner, node(operand), Opcode.MINUS,
                    positive.getEClassRef(), removed, exact);
            return starOf(owner, diff.getEClassRef());
        }
        List<EClassRef> union = latticeTerms(operand, Opcode.PLUS, upper);
        if (union != null) {
            var remaining = new ArrayList<EClassRef>();
            for (EClassRef term : union) {
                if (!withinCurrentIdentity(term, upper, new HashSet<>())) remaining.add(term);
            }
            if (remaining.isEmpty()) return currentIdentity(owner);
            if (remaining.size() == union.size()) return null;
            EClassRef arg = remaining.size() == 1 ? remaining.get(0)
                    : EGraphNode.buildDerivedRelationLattice(owner, Opcode.PLUS, remaining);
            return starOf(owner, arg);
        }
        return withinCurrentIdentity(operand, upper, new HashSet<>()) ? currentIdentity(owner) : null;
    }

    private static List<EClassRef> latticeTerms(EClassRef ref, Opcode op, ExactAlloyType authority) {
        EGraphNode n = node(ref);
        String source = op == Opcode.PLUS ? "BOPEXPR_PLUS" : "BOPEXPR_INTERSECT";
        if (n.getOpcode() != op || !n.isSetFlexibleArity() || !source.equals(n.getSourceName())
                || n.getChildClasses().size() < 2 || !binary(ref, authority)) return null;
        var terms = new ArrayList<EClassRef>();
        for (int i = 0; i < n.getChildClasses().size(); i++) {
            EClassRef term = child(ref, i);
            if (!binary(term, authority)) return null;
            terms.add(term);
        }
        return terms;
    }

    private static EGraphNode currentIdentity(EGraphNode owner) {
        EGraphNode identity = EGraphNode.derivedIdentityRelation(owner, owner.getId(), owner.getExactAlloyType());
        identity.preserveSourceOccurrenceLineageFrom(owner);
        return identity;
    }

    /** Each accepted constructor can only retain pairs from the indicated child.
     * A prime stops the search because its identity belongs to a different state. */
    private static boolean withinCurrentIdentity(EClassRef ref, ExactAlloyType authority, Set<EClass> active) {
        if (!binary(ref, authority)) return false;
        EGraphNode n = node(ref);
        if (EGraphNode.isIdentityRelation(n)) return true;
        if (!active.add(n.getEClass())) return false;
        try {
            return switch (n.getOpcode()) {
                case INTERSECT, PLUS -> {
                    var terms = latticeTerms(ref, n.getOpcode(), authority);
                    if (terms == null) yield false;
                    yield n.getOpcode() == Opcode.PLUS
                            ? terms.stream().allMatch(term -> withinCurrentIdentity(term, authority, active))
                            : terms.stream().anyMatch(term -> withinCurrentIdentity(term, authority, active));
                }
                case DOMAIN, RANGE -> {
                    boolean domain = n.getOpcode() == Opcode.DOMAIN;
                    yield EGraphNode.certifiedEndpointRestriction(ref, domain) != null
                            && withinCurrentIdentity(child(ref, domain ? 1 : 0), authority, active);
                }
                case MINUS -> {
                    var difference = EGraphNode.parserCertifiedDifferenceCoordinates(ref);
                    yield difference != null && withinCurrentIdentity(difference.left, authority, active);
                }
                default -> false;
            };
        } finally {
            active.remove(n.getEClass());
        }
    }

    private static EGraphNode starOf(EGraphNode owner, EClassRef arg) {
        if (!binary(arg, owner.getExactAlloyType())) return null;
        EGraphNode result = EGraphNode.inOwningArena(owner, owner.getId(), Opcode.RCLOSURE, List.of(),
                false, 1, false, EGraphNode.Metatype.SET, owner.getSemanticProfile());
        result.setSourceName(owner.getSourceName());
        result.setSourceType(owner.getSourceType());
        result.setExactAlloyType(owner.getExactAlloyType());
        result.addChildInvocation(arg);
        result.preserveSourceOccurrenceLineageFrom(owner);
        return result;
    }

    private static boolean transitive(EClassRef ref, ExactAlloyType authority, Set<EClass> active) {
        if (!binary(ref, authority)) return false;
        EGraphNode relation = node(ref);
        switch (relation.getOpcode()) {
            case CLOSURE, RCLOSURE:
                return relation.getChildClasses().size() == 1 && binary(child(ref, 0), authority);
            case JOIN:
                if (relation.getChildClasses().size() != 2) return false;
                EClassRef edge = child(ref, 0), paths = child(ref, 1);
                return shape(paths, Opcode.CLOSURE, 1, 2, authority) && binary(edge, authority)
                        && type(edge).sameOccurrenceEvidenceAs(type(child(paths, 0)))
                        && EGraphNode.sameCertifiedContainerInvocation(edge, child(paths, 0));
            case INTERSECT:
                if (!relation.isSetFlexibleArity() || relation.getChildClasses().size() < 2
                        || !active.add(relation.getEClass())) return false;
                try {
                    for (int i = 0; i < relation.getChildClasses().size(); i++) {
                        if (!transitive(child(ref, i), authority, active)) return false;
                    }
                    return true;
                } finally {
                    active.remove(relation.getEClass());
                }
            default:
                return false;
        }
    }

    private static EGraphNode cancelSemijoin(EGraphNode owner, List<EClassRef> terms) {
        ExactAlloyType upper = owner.getExactAlloyType();
        if (terms.size() != 2 || upper.relationArity() != 1) return null;
        boolean domain = binary(terms.get(0), upper);
        EClassRef relation = terms.get(domain ? 0 : 1), image = terms.get(domain ? 1 : 0);
        if (!binary(relation, upper) || !shape(image, Opcode.JOIN, 2, 1, upper)) return null;
        EClassRef carrier = child(image, domain ? 0 : 1);
        if (!included(relation, child(image, domain ? 1 : 0))
                || !RexGenJoinRules.endpointBound(carrier, relation, domain)) return null;
        // Prefer the same carrier for a homogeneous relation. Otherwise use the
        // parser's actual range (or domain) and independently prove it covers that column.
        EClassRef opposite = carrier;
        if (!RexGenJoinRules.endpointBound(opposite, relation, !domain)) {
            var sig = type(relation).parserColumnCarrier(domain ? 1 : 0);
            if (sig == null) return null;
            opposite = EGraphNode.derivedParserSignature(owner, owner.getId(), sig).getEClassRef();
            if (!RexGenJoinRules.endpointBound(opposite, relation, !domain)) return null;
        }
        return EGraphNode.buildDerivedJoin(owner, owner, domain ? relation : opposite,
                domain ? opposite : relation, upper);
    }

    private static boolean included(EClassRef left, EClassRef right) {
        return type(right) != null && binary(left, type(right))
                && EGraphNode.parserCertifiedStructuralSubset(left, right, new HashSet<>());
    }

    private static EGraphNode retained(EClassRef ref, ExactAlloyType upper) {
        return type(ref).isParserCertifiedSetSubfamilyOf(upper) ? EGraphNode.identityInvocationRepresentative(ref) : null;
    }

    private static boolean binary(EClassRef ref, ExactAlloyType authority) {
        return EGraphNode.isExactRelationNode(node(ref)) && type(ref).relationArity() == 2
                && type(ref).sharesParserModuleAuthorityWith(authority);
    }

    private static boolean shape(EClassRef ref, Opcode op, int count, int arity, ExactAlloyType authority) {
        EGraphNode n = node(ref);
        return n.getOpcode() == op && n.getChildClasses().size() == count
                && EGraphNode.isExactRelationNode(n) && type(ref).relationArity() == arity
                && type(ref).sharesParserModuleAuthorityWith(authority);
    }

    private static EClassRef child(EClassRef parent, int index) {
        return EGraphNode.composeInvocation(parent.canonical(), node(parent).getChildClasses().get(index)).canonical();
    }

    private static EGraphNode node(EClassRef ref) { return ref.canonical().getEClass().getRepresentative(); }
    private static ExactAlloyType type(EClassRef ref) { return node(ref).getExactAlloyType(); }
}
