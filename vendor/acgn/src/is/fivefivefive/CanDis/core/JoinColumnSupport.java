package is.fivefivefive.CanDis.core;

import java.util.HashSet;
import java.util.Set;

import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import is.fivefivefive.ACGN.alloy.SigSymbol;
import is.fivefivefive.CanDis.core.EGraphNode.EClass;
import is.fivefivefive.CanDis.core.EGraphNode.Opcode;
import is.fivefivefive.CanDis.theory.LeanVerifiedRewrite;

/** A join selects a matching boundary and copies its other columns unchanged. */
final class JoinColumnSupport {
    private JoinColumnSupport() { }

    /** A null carrier denotes the universe at this state. */
    @LeanVerifiedRewrite({"R0-BIND-001", "R0-REL-032"})
    static boolean supports(EGraphNode join, int column, SigSymbol carrier) {
        if (join == null || join.getOpcode() != Opcode.JOIN) return false;
        return projected(join, column, carrier, new HashSet<>());
    }

    static boolean supportsProduct(EGraphNode join, ExactAlloyType product) {
        if (join == null || join.getOpcode() != Opcode.JOIN || product == null
                || product.kind() != ExactAlloyType.Kind.RELATION || product.alternatives().size() != 1
                || width(join) != product.relationArity()
                || !product.sharesParserModuleAuthorityWith(join.getExactAlloyType())) return false;
        for (int i = 0; i < product.relationArity(); i++) {
            SigSymbol carrier = product.parserColumnCarrier(i);
            if (carrier == null || !supports(join, i, carrier)) return false;
        }
        return true;
    }

    private static boolean projected(EGraphNode join, int column, SigSymbol carrier, Set<EClass> active) {
        if (column < 0 || column >= width(join) || !active.add(join.getEClass())) return false;
        try {
            for (EGraphNode alternative : join.getEClass().getNodes()) {
                if (alternative.getOpcode() != Opcode.JOIN || alternative.isCommutative()
                        || !"BOPEXPR_JOIN".equals(alternative.getSourceName())
                        || alternative.getChildClasses().size() != 2) return false;
                var children = alternative.getChildren();
                EGraphNode left = children.get(0), right = children.get(1);
                int leftWidth = width(left), rightWidth = width(right);
                if (leftWidth < 1 || rightWidth < 1 || column >= leftWidth + rightWidth - 2) return false;
                ExactAlloyType result = ExactAlloyType.parserCertifiedRelationalJoin(
                        left.getExactAlloyType(), right.getExactAlloyType());
                if (!result.sameOccurrenceEvidenceAs(alternative.getExactAlloyType())) return false;
                boolean fromLeft = column < leftWidth - 1;
                EGraphNode supplier = fromLeft ? left : right;
                int sourceColumn = fromLeft ? column : column - (leftWidth - 1) + 1;
                // Use every alternative of the supplying operand. An opaque selector
                // may match tuples that the nominal type of the join excluded.
                if (!direct(supplier, sourceColumn, carrier)
                        && (supplier.getOpcode() != Opcode.JOIN || !projected(supplier, sourceColumn, carrier, active))) return false;
            }
            return true;
        } catch (IllegalArgumentException | IllegalStateException unsupported) {
            return false;
        } finally {
            active.remove(join.getEClass());
        }
    }

    private static boolean direct(EGraphNode source, int column, SigSymbol carrier) {
        ExactAlloyType type = source.getExactAlloyType();
        if (carrier == null && type.hasFixedModuleUniverse()) return true;
        if (carrier != null && (!carrier.authenticatesExactType(type) || type.ancestryAlternatives().isEmpty()
                || !type.ancestryAlternatives().stream().allMatch(tuple -> tuple.get(column).contains(carrier.getName())))) return false;
        if (EGraphNode.hasCurrentCarrierEvidence(source)) return true;
        boolean stable = carrier == null ? type.hasStateInvariantUniverseBound(column) : !carrier.isParserVariableSignature();
        return stable && primeOfCertifiedValue(source, new HashSet<>());
    }

    private static boolean primeOfCertifiedValue(EGraphNode node, Set<EClass> active) {
        if (node.getOpcode() != Opcode.PRIME || !active.add(node.getEClass())) return false;
        try {
            for (EGraphNode alternative : node.getEClass().getNodes()) {
                if (alternative.getOpcode() != Opcode.PRIME || alternative.getChildClasses().size() != 1) return false;
                EGraphNode child = alternative.getChildren().get(0);
                if (!node.getExactAlloyType().sameOccurrenceEvidenceAs(child.getExactAlloyType())
                        || (!EGraphNode.hasCurrentCarrierEvidence(child) && !primeOfCertifiedValue(child, active))) return false;
            }
            return true;
        } finally {
            active.remove(node.getEClass());
        }
    }

    private static int width(EGraphNode node) {
        ExactAlloyType type = node.getExactAlloyType();
        return type != null && type.kind() == ExactAlloyType.Kind.RELATION
                && type.hasParserAuthenticatedAncestry() ? type.relationArity() : 0;
    }
}
