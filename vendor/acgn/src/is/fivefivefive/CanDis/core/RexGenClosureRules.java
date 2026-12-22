package is.fivefivefive.CanDis.core;

import java.util.List;

import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import is.fivefivefive.CanDis.core.EGraphNode.EClassRef;
import is.fivefivefive.CanDis.core.EGraphNode.Metatype;
import is.fivefivefive.CanDis.core.EGraphNode.Opcode;
import is.fivefivefive.CanDis.theory.LeanVerifiedRewrite;

/** Positive and reflexive path identities from Wang et al., ABZ 2018, Table 1. */
final class RexGenClosureRules {
    private RexGenClosureRules() {}

    @LeanVerifiedRewrite("R0-REL-035")
    static EGraphNode rewrite(EGraphNode owner) {
        Opcode op = owner.getOpcode();
        if ((op != Opcode.CLOSURE && op != Opcode.JOIN) || !binary(owner)) {
            return null;
        }
        List<EClassRef> children = owner.getChildClasses();
        try {
            if (op == Opcode.CLOSURE && children.size() == 1) {
                return positiveProduct(owner, children.get(0).canonical());
            }
            return op == Opcode.JOIN && children.size() == 2 ? join(owner, children) : null;
        } catch (IllegalArgumentException | IllegalStateException rejected) {
            return null;
        }
    }

    private static EGraphNode join(EGraphNode owner, List<EClassRef> children) {
        EClassRef left = children.get(0).canonical();
        EClassRef right = children.get(1).canonical();
        EGraphNode a = left.getEClass().getRepresentative();
        EGraphNode b = right.getEClass().getRepresentative();
        boolean aClosure = isClosure(a);
        boolean bClosure = isClosure(b);
        if ((!aClosure && b.getOpcode() != Opcode.RCLOSURE) || !binary(a) || !binary(b)
                || (aClosure && a.getChildClasses().size() != 1)
                || (bClosure && b.getChildClasses().size() != 1)) return null;

        EClassRef base = aClosure ? operand(left) : left;
        EClassRef otherBase = bClosure ? operand(right) : right;
        EGraphNode edge = base.getEClass().getRepresentative();
        EGraphNode otherEdge = otherBase.getEClass().getRepresentative();
        if (!binary(edge) || !binary(otherEdge)) return null;

        // Check the source JOIN before using its type as an upper bound. In
        // particular *r has type univ->univ even for r : Node->Node.
        ExactAlloyType ownerType = owner.getExactAlloyType();
        if (!ownerType.sharesParserModuleAuthorityWith(a.getExactAlloyType())
                || !ownerType.sharesParserModuleAuthorityWith(b.getExactAlloyType())
                || !ownerType.sharesParserModuleAuthorityWith(edge.getExactAlloyType())
                || !edge.getExactAlloyType().sameOccurrenceEvidenceAs(otherEdge.getExactAlloyType())
                || !EGraphNode.sameCertifiedContainerInvocation(base, otherBase)) return null;
        ExactAlloyType joined = ExactAlloyType.parserCertifiedRelationalJoin(
                a.getExactAlloyType(), b.getExactAlloyType());
        if (!joined.isParserCertifiedSetSubfamilyOf(ownerType)) return null;

        if (a.getOpcode() == Opcode.RCLOSURE || b.getOpcode() == Opcode.RCLOSURE) {
            // A left star needs the current identity at the starting atom; a
            // right star needs it at the ending atom. Two stars admit either.
            boolean supportedEndpoint = (a.getOpcode() == Opcode.RCLOSURE
                    && EGraphNode.hasCurrentUniverseEvidence(edge, 0) && EGraphNode.hasCurrentUniverseEvidence(otherEdge, 0))
                    || (b.getOpcode() == Opcode.RCLOSURE
                    && EGraphNode.hasCurrentUniverseEvidence(edge, 1) && EGraphNode.hasCurrentUniverseEvidence(otherEdge, 1));
            if (!supportedEndpoint) return null;
            if (aClosure && bClosure) {
                EClassRef keep = a.getOpcode() == Opcode.CLOSURE ? left : right;
                return retainedClosure(ownerType, keep);
            }
            return positive(owner, base);
        }
        // ^r.r and ^r.^r both become r.^r. Leave the oriented RHS stable.
        if (a.getOpcode() == Opcode.CLOSURE) {
            EClassRef positive = bClosure ? right : left;
            ExactAlloyType result = ExactAlloyType.parserCertifiedRelationalJoin(
                    edge.getExactAlloyType(), positive.getEClass().getRepresentative().getExactAlloyType());
            if (result.isParserCertifiedSetSubfamilyOf(ownerType)) {
                return EGraphNode.buildDerivedJoin(owner, owner, base, positive, result);
            }
        }
        return null;
    }

    private static EGraphNode positiveProduct(EGraphNode owner, EClassRef product) {
        EGraphNode p = product.getEClass().getRepresentative();
        if (p.getOpcode() != Opcode.ARROW || p.getChildClasses().size() != 2 || !binary(p)) return null;
        ExactAlloyType left = p.getChildren().get(0).getExactAlloyType();
        ExactAlloyType right = p.getChildren().get(1).getExactAlloyType();
        if (left == null || right == null || !left.sharesParserModuleAuthorityWith(right)
                || !p.getExactAlloyType().sharesParserModuleAuthorityWith(left)
                || !p.getExactAlloyType().sameOccurrenceEvidenceAs(owner.getExactAlloyType())) return null;
        ExactAlloyType productType = ExactAlloyType.parserCertifiedCartesianProduct(List.of(left, right));
        return p.getExactAlloyType().sameOccurrenceEvidenceAs(productType)
                ? EGraphNode.identityInvocationRepresentative(product) : null;
    }

    private static boolean binary(EGraphNode node) {
        ExactAlloyType t = node.getExactAlloyType();
        return t != null && t.kind() == ExactAlloyType.Kind.RELATION
                && t.relationArity() == 2 && t.hasParserAuthenticatedAncestry();
    }

    private static boolean isClosure(EGraphNode node) {
        return node.getOpcode() == Opcode.CLOSURE || node.getOpcode() == Opcode.RCLOSURE;
    }

    private static EClassRef operand(EClassRef closure) {
        return EGraphNode.composeInvocation(closure,
                closure.getEClass().getRepresentative().getChildClasses().get(0)).canonical();
    }

    private static EGraphNode retainedClosure(ExactAlloyType upper, EClassRef closure) {
        ExactAlloyType type = closure.getEClass().getRepresentative().getExactAlloyType();
        return type.isParserCertifiedSetSubfamilyOf(upper)
                ? EGraphNode.identityInvocationRepresentative(closure) : null;
    }

    static EGraphNode positive(EGraphNode owner, EClassRef base) {
        if (!binary(owner) || !binary(base.getEClass().getRepresentative())) return null;
        ExactAlloyType edge = base.getEClass().getRepresentative().getExactAlloyType();
        if (!owner.getExactAlloyType().sharesParserModuleAuthorityWith(edge)) return null;
        ExactAlloyType paths = ExactAlloyType.parserCertifiedPositiveClosure(edge);
        if (!paths.isParserCertifiedSetSubfamilyOf(owner.getExactAlloyType())) return null;
        EGraphNode result = EGraphNode.inOwningArena(owner, owner.getId(), Opcode.CLOSURE,
                List.of(), false, 1, false, Metatype.SET, owner.getSemanticProfile());
        result.setSourceName("UNOPE_CLOSURE");
        result.setSourceType("MIDDLENODE_UNOPE_CLOSURE");
        result.setExactAlloyType(paths);
        result.addChildInvocation(base);
        result.preserveSourceOccurrenceLineageFrom(owner);
        return result;
    }
}
