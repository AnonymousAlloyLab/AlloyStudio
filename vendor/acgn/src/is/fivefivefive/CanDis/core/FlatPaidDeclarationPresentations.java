package is.fivefivefive.CanDis.core;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

/** Source orders for a paid edit next to a rigid quantifier or inside a retained local scope. */
public final class FlatPaidDeclarationPresentations {
    private FlatPaidDeclarationPresentations() { }

    public static List<PaidDeclarationPresentation> candidates(NormalForm left, NormalForm right) {
        var grouped = FlatGroupedDeclarations.presentations(left, right);
        if (!grouped.isEmpty()) return grouped;
        if (!(hasNonSingleton(left) || hasNonSingleton(right)) || !(hasScopeBoundary(left) || hasScopeBoundary(right))
                || !FastPaidDeclarationAlignment.supportsMultiplicityEndpoint(left)
                || !FastPaidDeclarationAlignment.supportsMultiplicityEndpoint(right)) return List.of();
        var a = alternate(left);
        var b = alternate(right);
        var candidates = new ArrayList<PaidDeclarationPresentation>();
        if (!b.isEmpty()) candidates.add(new PaidDeclarationPresentation(0, List.of(), 0, b));
        if (!a.isEmpty()) candidates.add(new PaidDeclarationPresentation(0, a, 0, List.of()));
        if (!a.isEmpty() && !b.isEmpty()) candidates.add(new PaidDeclarationPresentation(0, a, 0, b));
        return List.copyOf(candidates);
    }

    private static boolean hasNonSingleton(NormalForm form) {
        return form.getMatrixQuantiVars().stream().anyMatch(q -> q.getCardinality() != QuantiVar.Cardinality.ONE);
    }

    private static boolean hasScopeBoundary(NormalForm form) {
        return !form.getLocalQuantiVars().isEmpty() || form.getMatrixQuantiVars().stream().anyMatch(q ->
                q.getQuantifier() == QuantiVar.Quantifier.ONE || q.getQuantifier() == QuantiVar.Quantifier.LONE);
    }

    private static List<Integer> alternate(NormalForm form) {
        var prefix = form.getMatrixQuantiVars();
        var order = new ArrayList<>(CanonicalDistance.diagnosticDeclarationOrder(form, CanonicalDistance.MultiplicityOrder.LEXICAL));
        int selected = -1;
        for (int start = 0; start < prefix.size();) {
            var x = prefix.get(start);
            int end = start + 1;
            while (end < prefix.size() && prefix.get(end).getQuantifier() == x.getQuantifier()) end++;
            if (end - start > 1 && (x.getQuantifier() == QuantiVar.Quantifier.ALL || x.getQuantifier() == QuantiVar.Quantifier.SOME)) {
                if (end - start != 2 || selected >= 0) return List.of();
                var y = prefix.get(start + 1);
                if (!x.getExactAlloyType().equals(y.getExactAlloyType())
                        || !x.getExactAlloyType().ancestryAlternatives().equals(y.getExactAlloyType().ancestryAlternatives())
                        || x.getDeclarationFrames().size() != 1 || y.getDeclarationFrames().size() != 1) return List.of();
                var first = x.getDeclarationFrames().get(0);
                var second = y.getDeclarationFrames().get(0);
                if (!first.domain().equals(second.domain()) || !form.retainedDeclarationDomain(first)
                        || !form.retainedDeclarationDomain(second)) return List.of();
                selected = start;
            }
            start = end;
        }
        if (selected < 0) return List.of();
        Collections.swap(order, selected, selected + 1);
        return List.copyOf(order);
    }
}
