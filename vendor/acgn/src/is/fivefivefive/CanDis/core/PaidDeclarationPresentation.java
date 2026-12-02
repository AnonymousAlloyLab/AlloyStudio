package is.fivefivefive.CanDis.core;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import org.json.JSONArray;
import org.json.JSONObject;

/** Endpoint-local owner ordinals for a candidate paid declaration program. */
public record PaidDeclarationPresentation(int sourcePhase, List<Integer> sourceOriginalOrdinals,
        int targetPhase, List<Integer> targetOriginalOrdinals) {
    public PaidDeclarationPresentation {
        if (sourcePhase < 0 || targetPhase < 0) throw new IllegalArgumentException("Invalid declaration phase");
        sourceOriginalOrdinals = List.copyOf(sourceOriginalOrdinals);
        targetOriginalOrdinals = List.copyOf(targetOriginalOrdinals);
        requirePermutation(sourceOriginalOrdinals);
        requirePermutation(targetOriginalOrdinals);
        if (sourceOriginalOrdinals.isEmpty() && targetOriginalOrdinals.isEmpty())
            throw new IllegalArgumentException("An alternate declaration presentation must name an order");
    }

    private static void requirePermutation(List<Integer> order) {
        var seen = new boolean[order.size()];
        for (int slot : order) {
            if (slot < 0 || slot >= seen.length || seen[slot]) throw new IllegalArgumentException("Invalid original slot permutation");
            seen[slot] = true;
        }
    }

    /** A positional temporal candidate may also remove excess declaration charges when
     * it preserves or lowers the matrix cost. The existing binary swap keeps its tariff. */
    public boolean permitsTemporalCosts(int baseDeclarations, int baseMatrix, int declarations, int matrix) {
        if (isTernary())
            return matrix == 0 && declarations <= baseDeclarations;
        if (declarations == baseDeclarations) return true;
        return declarations < baseDeclarations && matrix <= baseMatrix
                && isOriginalOrder(sourceOriginalOrdinals) && isOriginalOrder(targetOriginalOrdinals);
    }

    private boolean isTernary() {
        return sourceOriginalOrdinals.size() == 3 && targetOriginalOrdinals.size() == 3;
    }

    /** On a tie, a source-issued minimum is preferred only when the two base
     * conventions order different cardinalities differently at the actual owner. */
    public boolean resolvesTemporalOrderTie(List<NormalForm> left, List<NormalForm> right) {
        return isTernary() && (distinctBaseOrders(left.get(sourcePhase)) || distinctBaseOrders(right.get(targetPhase)));
    }

    private static boolean distinctBaseOrders(NormalForm phase) {
        var variables = phase.getMatrixQuantiVars();
        for (var a : variables) for (var b : variables) {
            var x = a.getCardinality();
            var y = b.getCardinality();
            if ((x.compareTo(y) < 0) != (x.name().compareTo(y.name()) < 0)) return true;
        }
        return false;
    }

    private static boolean isOriginalOrder(List<Integer> order) {
        if (order.isEmpty()) return false;
        for (int i = 0; i < order.size(); i++) if (order.get(i) != i) return false;
        return true;
    }

    public JSONObject json() {
        return new JSONObject().put("sourcePhase", sourcePhase).put("targetPhase", targetPhase)
                .put("sourceOriginalOrdinals", new JSONArray(sourceOriginalOrdinals))
                .put("targetOriginalOrdinals", new JSONArray(targetOriginalOrdinals));
    }

    public static void bind(JSONObject trace, PaidDeclarationPresentation expected) {
        if (expected != null) trace.put("selectedPaidDeclarationPresentation", expected.json());
    }

    public static void verify(JSONObject trace, PaidDeclarationPresentation expected) {
        String key = "selectedPaidDeclarationPresentation";
        if (trace.has(key) != (expected != null) || expected != null && !expected.json().similar(trace.optJSONObject(key)))
            throw new IllegalArgumentException("Changed selected paid declaration presentation");
    }

    /** JSON serialization turns enum-valued role fields into strings at the trace boundary. */
    public static void verifyContexts(JSONObject trace, JSONArray source, JSONArray target) {
        for (boolean left : List.of(true, false)) {
            var actual = trace.optJSONArray(left ? "sourceBindingContexts" : "targetBindingContexts");
            var expected = left ? source : target;
            if (actual == null || !new JSONArray(expected.toString()).similar(new JSONArray(actual.toString())))
                throw new IllegalArgumentException("Changed paid declaration source binding context");
        }
    }

    private boolean keepsUnchangedSlots(NormalForm source, NormalForm target) {
        return keepsUnchangedSlots(sourceOriginalOrdinals, source.getMatrixQuantiVars(), target.getMatrixQuantiVars())
                && keepsUnchangedSlots(targetOriginalOrdinals, target.getMatrixQuantiVars(), source.getMatrixQuantiVars());
    }

    /** A charge in another declaration does not license swapping two unchanged non-singleton slots.
     * Equal tuples occur in original order in every stable metric base presentation. */
    private static boolean keepsUnchangedSlots(List<Integer> order, List<QuantiVar> own, List<QuantiVar> other) {
        for (int i = 0; i < order.size(); i++) for (int j = i + 1; j < order.size(); j++) {
            if (order.get(i) < order.get(j)) continue;
            var a = own.get(order.get(i));
            var b = own.get(order.get(j));
            if (a.getCardinality() == QuantiVar.Cardinality.ONE || !sameSlotPayload(a, b)) continue;
            // A separate quantifier run may gain the same payload while both of these
            // original slots survive unchanged. Its payment cannot fund this exchange.
            if (retainsOriginalSlot(other, a) && retainsOriginalSlot(other, b)) return false;
            int start = order.get(j), end = order.get(i) + 1;
            while (start > 0 && own.get(start - 1).getQuantifier() == a.getQuantifier()) start--;
            while (end < own.size() && own.get(end).getQuantifier() == a.getQuantifier()) end++;
            long from = own.subList(start, end).stream().filter(q -> sameSlotPayload(a, q)).count();
            for (int k = 0; k < other.size();) {
                int next = k + 1;
                var kind = other.get(k).getQuantifier();
                while (next < other.size() && other.get(next).getQuantifier() == kind) next++;
                if (kind == a.getQuantifier() && other.subList(k, next).stream().filter(q -> sameSlotPayload(a, q)).count() == from)
                    return false;
                k = next;
            }
        }
        return true;
    }

    private static boolean retainsOriginalSlot(List<QuantiVar> other, QuantiVar q) {
        var slot = q.getDeclarationFrames().get(0).tupleSlot();
        return other.stream().anyMatch(x -> q.getBindingPath().equals(x.getBindingPath())
                && sameSlotPayload(q, x) && x.getDeclarationFrames().get(0).tupleSlot() == slot);
    }

    private static boolean sameSlotPayload(QuantiVar a, QuantiVar b) {
        var x = a.getDeclarationFrames();
        var y = b.getDeclarationFrames();
        return a.getQuantifier() == b.getQuantifier() && a.getCardinality() == b.getCardinality()
                && a.getDisjointnessClass() == b.getDisjointnessClass()
                && a.getExactAlloyType() != null && a.getExactAlloyType().equals(b.getExactAlloyType())
                && a.getExactAlloyType().ancestryAlternatives().equals(b.getExactAlloyType().ancestryAlternatives())
                && x.size() == 1 && y.size() == 1 && x.get(0).domain().equals(y.get(0).domain());
    }

    public static List<PaidDeclarationPresentation> candidates(List<NormalForm> left, List<NormalForm> right) {
        if (left.size() == 1 && right.size() == 1) {
            return FlatPaidDeclarationPresentations.candidates(left.get(0), right.get(0)).stream()
                    .filter(p -> p.keepsUnchangedSlots(left.get(0), right.get(0))).toList();
        }
        var issued = TemporalMultiplicityOwner.presentationOwner(left, right);
        if (issued == null) return List.of();
        int owner = issued.phase();
        if (issued.presentation() != TemporalMultiplicityOwner.Presentation.BINARY_PERMUTATION) {
            int width = left.get(owner).getMatrixQuantiVars().size();
            var original = java.util.stream.IntStream.range(0, width).boxed().toList();
            if (issued.presentation() == TemporalMultiplicityOwner.Presentation.TERNARY_MINIMUM) {
                var a = left.get(owner).getMatrixQuantiVars();
                var b = right.get(owner).getMatrixQuantiVars();
                // These are the closure of the two adjacent exchanges among
                // three original, same-carrier ONE declarations. Identity wins ties.
                var orders = List.of(original, List.of(0, 2, 1), List.of(1, 0, 2),
                        List.of(1, 2, 0), List.of(2, 0, 1), List.of(2, 1, 0));
                if (a.stream().allMatch(q -> q.getCardinality() == QuantiVar.Cardinality.ONE))
                    return orders.stream().map(order -> new PaidDeclarationPresentation(owner, order, owner, original)).toList();
                if (b.stream().allMatch(q -> q.getCardinality() == QuantiVar.Cardinality.ONE))
                    return orders.stream().map(order -> new PaidDeclarationPresentation(owner, original, owner, order)).toList();
            }
            return List.of(new PaidDeclarationPresentation(owner, original, owner, original));
        }
        var prefix = right.get(owner).getMatrixQuantiVars();
        // The two relative bijections exhaust the binary block. Keep the source's
        // lexical presentation and visit the opposite target correspondence once.
        var target = new ArrayList<>(List.of(0, 1));
        target.sort(java.util.Comparator.comparing(slot -> prefix.get(slot).getCardinality().name()));
        Collections.reverse(target);
        var candidate = new PaidDeclarationPresentation(owner, List.of(), owner, target);
        return candidate.keepsUnchangedSlots(left.get(owner), right.get(owner)) ? List.of(candidate) : List.of();
    }
}
