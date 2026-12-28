package is.fivefivefive.CanDis.core;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;

import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import is.fivefivefive.CanDis.core.EGraphNode.Opcode;

/** Recheck an enclosing relation when normalization changes a child's column family.
 * Both the original typing and the new typing must be derivable in the same parser module. */
final class NormalizedRelationType {
    private NormalizedRelationType() {}

    static List<ExactAlloyType> capture(EGraphNode parent, Map<EGraphNode, ExactAlloyType> originalTypes) {
        ExactAlloyType type = parent.getExactAlloyType();
        if (type == null || !type.hasParserAuthenticatedAncestry()) {
            return null;
        }
        switch (parent.getOpcode()) {
            case CLOSURE, TRANSPOSE, PRIME, ARROW, PLUS, PLUSPLUS, INTERSECT, JOIN, MINUS, DOMAIN, RANGE, ITE:
                // A shared child may already have been saturated through another parent.
                List<ExactAlloyType> before = new ArrayList<>(parent.getChildren().size());
                for (EGraphNode child : parent.getChildren()) {
                    before.add(originalTypes.getOrDefault(child, child.getExactAlloyType()));
                }
                return before;
            default:
                return null;
        }
    }

    private static List<ExactAlloyType> childTypes(EGraphNode parent) {
        List<ExactAlloyType> types = new ArrayList<>(parent.getChildren().size());
        for (EGraphNode child : parent.getChildren()) types.add(child.getExactAlloyType());
        return types;
    }

    static void refresh(EGraphNode parent, List<ExactAlloyType> before) {
        if (before == null || before.isEmpty() || before.size() != parent.getChildren().size()) return;
        boolean changed = false;
        boolean productCover = false;
        for (int i = 0; i < before.size(); i++) {
            ExactAlloyType earlier = before.get(i), now = parent.getChildren().get(i).getExactAlloyType();
            if (now == null || earlier == null) return;
            if (now == earlier || now.sameOccurrenceEvidenceAs(earlier)) continue;
            if (!now.isParserCertifiedSetSubfamilyOf(earlier)) {
                if (parent.getOpcode() != Opcode.ARROW) return;
                EGraphNode factor = parent.getChildren().get(i);
                if (factor.getOpcode() != Opcode.ARROW
                        && !EGraphNode.isParserAuthenticatedPrimitiveCarrier(factor, now)) return;
                if (!earlier.isParserCertifiedAbstractCoverOf(now)) return;
                productCover = true;
            }
            changed = true;
        }
        if (!changed) return;
        List<ExactAlloyType> after = childTypes(parent);
        try {
            ExactAlloyType recorded = parent.getExactAlloyType();
            ExactAlloyType original = derive(parent.getOpcode(), before);
            if (original == null || (!original.sameOccurrenceEvidenceAs(recorded)
                    && !original.parserCanonicalRelationFamily().sameOccurrenceEvidenceAs(recorded))) return;
            ExactAlloyType current = derive(parent.getOpcode(), after);
            if (current == null) return;
            current = current.parserCanonicalRelationFamily();
            if (!current.sameOccurrenceEvidenceAs(recorded)
                    && (productCover || current.isParserCertifiedSetSubfamilyOf(recorded)))
                parent.setExactAlloyType(current);
        } catch (IllegalArgumentException | IllegalStateException unsupported) {
            // An unsupported or unauthenticated source type grants no retyping.
        }
    }

    private static ExactAlloyType derive(Opcode op, List<ExactAlloyType> types) {
        ExactAlloyType left = types.get(0);
        if (types.size() == 1) {
            return switch (op) {
                case CLOSURE -> ExactAlloyType.parserCertifiedPositiveClosure(left);
                case TRANSPOSE -> ExactAlloyType.parserCertifiedTranspose(left);
                case PRIME -> left;
                default -> null;
            };
        }
        if (types.size() < 2) return null;
        ExactAlloyType right = types.get(1);
        return switch (op) {
            case ARROW -> ExactAlloyType.parserCertifiedCartesianProduct(types);
            case PLUS, PLUSPLUS -> ExactAlloyType.parserCertifiedRelationUnion(types);
            case INTERSECT -> ExactAlloyType.parserCertifiedRelationIntersection(types);
            case JOIN -> types.size() == 2 ? ExactAlloyType.parserCertifiedRelationalJoin(left, right) : null;
            case MINUS -> types.size() == 2 ? ExactAlloyType.parserCertifiedRelationDifference(left, right) : null;
            case DOMAIN -> types.size() == 2 ? ExactAlloyType.parserCertifiedDomainRestriction(left, right) : null;
            case RANGE -> types.size() == 2 ? ExactAlloyType.parserCertifiedRangeRestriction(left, right) : null;
            case ITE -> types.size() == 3 ? ExactAlloyType.parserCertifiedRelationUnion(types.subList(1, 3)) : null;
            default -> null;
        };
    }
}
