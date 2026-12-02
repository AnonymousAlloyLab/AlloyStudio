package is.fivefivefive.CanDis.core;

import java.util.ArrayList;
import java.util.List;
import is.fivefivefive.CanDis.metric.TraceResources;

/** Flat paid edits involving a counting block or a source-issued disjoint block. */
final class FlatGroupedDeclarations {
    private FlatGroupedDeclarations() { }

    static boolean needsGroupedOrder(NormalForm form) {
        return form.getMatrixQuantiVars().stream().anyMatch(q ->
                q.getQuantifier() == QuantiVar.Quantifier.ONE || q.getDisjointnessClass() > 0);
    }

    static boolean hasNonUnitMultiplicity(NormalForm form) {
        return form.getMatrixQuantiVars().stream().anyMatch(q -> q.getCardinality() != QuantiVar.Cardinality.ONE);
    }

    static boolean admitsPrefix(NormalForm form) {
        var variables = form.getMatrixQuantiVars();
        if (variables.isEmpty() || variables.size() > FastGroupedDeclarationOrbit.MAX_BINDINGS
                || !form.getLocalQuantiVars().isEmpty() || !form.matrixDeclarationsMatchSource()) return false;
        var first = variables.get(0);
        var kind = first.getQuantifier();
        if (kind != QuantiVar.Quantifier.ALL && kind != QuantiVar.Quantifier.SOME && kind != QuantiVar.Quantifier.ONE) return false;
        if (first.getDeclarationFrames().size() != 1) return false;
        var domain = first.getDeclarationFrames().get(0).domain();
        try {
            for (var q : variables) {
                if (q.getQuantifier() != kind || q.getDeclarationFrames().size() != 1
                        || !sameCarrier(first, q)) return false;
                var frame = q.getDeclarationFrames().get(0);
                if (!frame.dependencies().isEmpty() || !frame.domain().equals(domain) || !form.retainedDeclarationDomain(frame)) return false;
            }
            return FastPaidDeclarationAlignment.supportsDeclarations(form, false, false)
                    && FastPaidDeclarationAlignment.declaredReadsMatchSource(form);
        } catch (TraceResources.Exhausted limit) {
            return false;
        }
    }

    private static boolean sameCarrier(QuantiVar left, QuantiVar right) {
        var a = left.getExactAlloyType();
        var b = right.getExactAlloyType();
        return a != null && b != null && a.equals(b)
                && a.ancestryAlternatives().equals(b.ancestryAlternatives());
    }

    static boolean admitsPair(NormalForm a, NormalForm b) {
        if (a == null || b == null || !(needsGroupedOrder(a) || needsGroupedOrder(b))
                || !(hasNonUnitMultiplicity(a) || hasNonUnitMultiplicity(b))
                || !admitsPrefix(a) || !admitsPrefix(b)) return false;
        var x = a.getMatrixQuantiVars().get(0);
        var y = b.getMatrixQuantiVars().get(0);
        return sameCarrier(x, y) && x.getDeclarationFrames().get(0).domain().equals(y.getDeclarationFrames().get(0).domain());
    }

    static List<PaidDeclarationPresentation> presentations(NormalForm left, NormalForm right) {
        if (!admitsPair(left, right)) return List.of();
        var result = new ArrayList<PaidDeclarationPresentation>();
        for (var a : endpointOrders(left)) for (var b : endpointOrders(right))
            if (!a.isEmpty() || !b.isEmpty())
                result.add(new PaidDeclarationPresentation(0, a, 0, b));
        return List.copyOf(result);
    }

    /** A counting declaration stays fixed. ALL/SOME may move independent declarations
     * as whole blocks. The two slots of a parsed disj declaration are symmetric. */
    private static List<List<Integer>> endpointOrders(NormalForm form) {
        var variables = form.getMatrixQuantiVars();
        if (variables.get(0).getQuantifier() == QuantiVar.Quantifier.ONE) return List.of(List.of());
        if (variables.size() == 2 && variables.stream().allMatch(q -> q.getDisjointnessClass() == 0))
            return List.of(List.of(), List.of(0, 1), List.of(1, 0));
        if (variables.size() != 3) return List.of(List.of());
        var grouped = new ArrayList<Integer>();
        int single = -1;
        for (int i = 0; i < variables.size(); i++) {
            if (variables.get(i).getDisjointnessClass() > 0) grouped.add(i);
            else single = i;
        }
        if (grouped.size() != 2) return List.of(List.of());
        int x = grouped.get(0), z = grouped.get(1);
        var a = variables.get(x);
        var b = variables.get(z);
        var af = a.getDeclarationFrames().get(0);
        var bf = b.getDeclarationFrames().get(0);
        if (a.getDisjointnessClass() != b.getDisjointnessClass() || af.declarationOccurrence() != bf.declarationOccurrence()
                || af.tupleSlot() != 0 || bf.tupleSlot() != 1 || a.getCardinality() != b.getCardinality()
                || variables.get(single).getDeclarationFrames().get(0).declarationOccurrence() == af.declarationOccurrence())
            return List.of(List.of());
        return List.of(List.of(), List.of(x, z, single), List.of(z, x, single),
                List.of(single, x, z), List.of(single, z, x));
    }
}
