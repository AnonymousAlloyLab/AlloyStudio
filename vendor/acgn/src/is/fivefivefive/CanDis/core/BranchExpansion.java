package is.fivefivefive.CanDis.core;

import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Set;

import is.fivefivefive.CanDis.theory.SemanticProfile;

/** An explicit negative occurrence need not complement a test that can overflow. */
final class BranchExpansion {
    private final Set<EGraphNode> seen = Collections.newSetFromMap(new IdentityHashMap<>());
    private boolean checkedCall;
    private boolean opaqueBoundary;

    private BranchExpansion() { }

    static boolean retain(EGraphNode node) {
        return switch (node.getOpcode()) {
            case IMPLIES, IFF, ITE -> node.getSemanticProfile().overflowMode()
                    == SemanticProfile.OverflowMode.FORBID
                    && EGraphNode.hasBooleanFormulaType(node)
                    && new BranchExpansion().mayOverflow(node);
            default -> false;
        };
    }

    private boolean mayOverflow(EGraphNode node) {
        if (!seen.add(node)) return false;
        switch (node.getOpcode()) {
            case CALL:
                if (!node.isBranchSafeCall()) return true;
                checkedCall = true;
                break;
            case REF, SHADOW:
                // Do not extend the call permission across a hidden operand.
                opaqueBoundary = true;
                break;
            case CARDINALITY, SUM, CAST2INT, CAST2SIGINT,
                    IPLUS, IMINUS, MUL, DIV, REM, SHL, SHR, SHA,
                    GT, GTE, LT, LTE, NOT_GT, NOT_GTE, NOT_LT, NOT_LTE:
                return true;
            default:
                break;
        }
        if (checkedCall && opaqueBoundary) return true;
        for (var child : node.getChildren()) {
            if (mayOverflow(child)) return true;
        }
        return false;
    }
}
