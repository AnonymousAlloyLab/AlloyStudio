package is.fivefivefive.CanDis.core;

import is.fivefivefive.CanDis.WorkBudget;

import is.fivefivefive.CanDis.metric.TraceResources;
import is.fivefivefive.CanDis.theory.StructuralKey;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/** Original-slot alignment witnessed by source-dependent declaration domains. */
public final class SourceDependencyScope {
    // Positional replay only builds a quadratic declaration table. The orbit
    // and changed-range searches keep their separate, smaller width budget.
    private static final int MAX_POSITIONAL_BINDINGS = 64;
    private SourceDependencyScope() { }

    public static boolean exceedsOrbitBudget(int width) {
        return width > FastGroupedDeclarationOrbit.MAX_BINDINGS;
    }

    public static boolean admits(NormalForm left, NormalForm right) {
        return alignment(left, right) != null
                && CanonicalDistance.originalDeclarationPathIsMinimum(left.getMatrixQuantiVars(), right.getMatrixQuantiVars());
    }

    public static boolean admitsGapped(NormalForm left, NormalForm right) {
        var a = left.getMatrixQuantiVars();
        var b = right.getMatrixQuantiVars();
        if (a.size() < 2 || a.size() != b.size() || a.size() > FastGroupedDeclarationOrbit.MAX_BINDINGS
                || !(FastPaidDeclarationAlignment.hasMixedRun(left) || FastPaidDeclarationAlignment.hasMixedRun(right))
                || CanonicalDistance.originalDeclarationPathIsMinimum(a, b)
                || alignment(left, right) == null) return false;
        var first = a.get(0);
        for (var q : a) {
            if (q.getQuantifier() != first.getQuantifier() || !q.getTypeName().equals(first.getTypeName())
                    || !q.getExactAlloyType().equals(first.getExactAlloyType())
                    || !q.getExactAlloyType().ancestryAlternatives().equals(first.getExactAlloyType().ancestryAlternatives()))
                return false;
        }
        // The original presentation authenticated each corresponding carrier and range. A shifted tuple also requires each projected guard.
        return GuardedDomainCarriers.checkedEndpoint(left, true) && GuardedDomainCarriers.checkedEndpoint(right, true);
    }

    /** Changed ranges also require native receipts for their original membership guards. */
    public static boolean admitsChangedRanges(NormalForm left, NormalForm right) {
        return !exceedsOrbitBudget(left.getMatrixQuantiVars().size()) && alignment(left, right) == Alignment.CHANGED
                && CanonicalDistance.originalDeclarationPathIsMinimum(left.getMatrixQuantiVars(), right.getMatrixQuantiVars());
    }

    private enum Alignment { UNCHANGED, CHANGED }

    private static Alignment alignment(NormalForm left, NormalForm right) {
        var a = left.getMatrixQuantiVars();
        var b = right.getMatrixQuantiVars();
        if (a.size() < 2 || a.size() > MAX_POSITIONAL_BINDINGS || a.size() != b.size())
            return null;
        boolean mixed = FastPaidDeclarationAlignment.hasMixedRun(left) || FastPaidDeclarationAlignment.hasMixedRun(right);
        if (!mixed && a.get(0).getCardinality() == b.get(0).getCardinality()) return null;
        var source = slots(left);
        var target = slots(right);
        if (source == null || target == null) return null;
        int multiplicityEdits = 0;
        boolean changed = false;
        for (int i = 0; i < source.size(); i++) {
            var before = source.get(i);
            var after = target.get(i);
            if (!before.sameCarrier(after)) return null;
            if (!before.frame.domain().equals(after.frame.domain()) || !before.owners.equals(after.owners)) changed = true;
            if (before.binding.getCardinality() != after.binding.getCardinality()) multiplicityEdits++;
        }
        boolean sameScope = oneQuantifier(source) && oneQuantifier(target);
        if (exceedsOrbitBudget(a.size())) {
            if (!sameScope || changed || multiplicityEdits == 0 || !distinguishedByPredecessors(source))
                return null;
            return Alignment.UNCHANGED;
        }
        if (!mixed && (!changed || multiplicityEdits != a.size())) return null;
        if (changed) {
            if (!sameScope || !uniqueRangeEdits(source, target)
                    || !GuardedDomainCarriers.checkedEndpoint(left, true) || !GuardedDomainCarriers.checkedEndpoint(right, true)) return null;
            return Alignment.CHANGED;
        }
        // The previous predecessor-chain rule permits up to two edits across nested quantifiers.
        if (!sameScope && (multiplicityEdits > 2 || !isPredecessorChain(source))) return null;
        return hasOtherOwnerMapping(source, 0, new int[source.size()], new boolean[source.size()], false)
                ? null : Alignment.UNCHANGED;
    }

    private record Slot(QuantiVar binding, NormalForm.DeclarationFrame frame, List<Integer> owners) {
        private boolean sameCarrier(Slot other) {
            var type = binding.getExactAlloyType();
            var otherType = other.binding.getExactAlloyType();
            return binding.getQuantifier() == other.binding.getQuantifier()
                    && binding.getTypeName().equals(other.binding.getTypeName())
                    && type.equals(otherType) && type.ancestryAlternatives().equals(otherType.ancestryAlternatives());
        }

        private boolean sameDomain(Slot other) {
            return sameCarrier(other) && frame.domain().equals(other.frame.domain());
        }
    }

    private static List<Slot> slots(NormalForm form) {
        var bindings = form.getMatrixQuantiVars();
        // Independent, grouped and locally owned declarations have their own admission rules.
        if (!form.getLocalQuantiVars().isEmpty()
                || bindings.stream().noneMatch(q -> q.getDeclarationFrames().stream()
                    .anyMatch(frame -> !frame.dependencies().isEmpty()))
                || !form.matrixDeclarationsMatchSource() || form.hasIssuedGroupedDeclarations()) return null;

        var ordinals = new IdentityHashMap<QuantiVar, Integer>();
        var slots = new ArrayList<Slot>();
        try {
            if (!FastPaidDeclarationAlignment.supportsDeclarations(form, false, false)
                    || !FastPaidDeclarationAlignment.declaredReadsMatchSource(form)) return null;
            for (var q : bindings) {
                if ((q.getQuantifier() != QuantiVar.Quantifier.ALL && q.getQuantifier() != QuantiVar.Quantifier.SOME)
                        || q.getDisjointnessClass() != 0 || q.getDeclarationFrames().size() != 1) return null;
                var frame = q.getDeclarationFrames().get(0);
                if (form.retainedDeclarationDomainEvidence(frame, true) == null) return null;
                var owners = new ArrayList<Integer>();
                for (var dependency : frame.dependencies()) {
                    var owner = ordinals.get(dependency);
                    if (owner == null) return null;
                    owners.add(owner);
                }
                ordinals.put(q, slots.size());
                slots.add(new Slot(q, frame, List.copyOf(owners)));
            }
        } catch (TraceResources.Exhausted limit) {
            return null;
        }
        return slots;
    }

    private static boolean oneQuantifier(List<Slot> slots) {
        var first = slots.get(0).frame;
        return slots.stream().allMatch(slot -> first.sharesParsedQuantifierWith(slot.frame));
    }

    private static boolean isPredecessorChain(List<Slot> slots) {
        for (int position = 1; position < slots.size(); position++)
            if (!slots.get(position).owners.contains(position - 1)) return false;
        return true;
    }

    // Roots must be distinct. Once every predecessor is fixed, the next
    // binder is fixed if no other declaration has its domain and owner list.
    private static boolean distinguishedByPredecessors(List<Slot> slots) {
        WorkBudget.charge(1L + (long) slots.size() * slots.size());
        for (int i = 0; i < slots.size(); i++) {
            var slot = slots.get(i);
            for (int j = 0; j < i; j++) {
                var other = slots.get(j);
                if (slot.owners.equals(other.owners) && slot.sameDomain(other)) return false;
            }
        }
        return true;
    }

    // Rigidity at each endpoint does not by itself identify an owner across an edited range.
    // Exhibit edits under identity, then compare their cost with a lower bound for every
    // other carrier bijection. This identifies the source presentation. The native engines
    // separately choose and execute the declaration and matrix edits.
    private static boolean uniqueRangeEdits(List<Slot> source, List<Slot> target) {
        var left = new ArrayList<Range>();
        var right = new ArrayList<Range>();
        int edits = 0;
        for (int i = 0; i < source.size(); i++) {
            var a = source.get(i);
            var b = target.get(i);
            if (a.owners.isEmpty() != b.owners.isEmpty() || a.owners.isEmpty() && !a.sameDomain(b)) return false;
            var x = rangeTree(a.frame.domain(), a.owners);
            var y = rangeTree(b.frame.domain(), b.owners);
            if (x == null || y == null) return false;
            if (!x.equals(y)) {
                try {
                    edits += OrderedTreeEditDistance.alignment(x, y, RANGE_ADAPTER).cost();
                } catch (TraceResources.Exhausted limit) {
                    return false;
                }
            }
            left.add(new Range(a, x, source.size()));
            right.add(new Range(b, y, source.size()));
        }
        return !new RangeComparison(left, right, edits).hasAlternative(0, new int[source.size()],
                new boolean[source.size()], false);
    }

    private static final Set<String> RANGE_OPERATORS = Set.of("VARIABLE", "GLOBALBINDING", "JOIN", "PLUS", "INTERSECT");
    private static final OrderedTreeEditDistance.Adapter<StructuralKey> RANGE_ADAPTER =
            new OrderedTreeEditDistance.Adapter<>() {
                public String label(StructuralKey node) { return labelKey(node).stableString(); }
                public List<StructuralKey> children(StructuralKey node) { return node.children(); }
            };

    private static StructuralKey labelKey(StructuralKey node) {
        return StructuralKey.of(node.tag(), node.scalars(), List.of());
    }

    // Use original ordinals before any commutation or idempotence. Thus y+y may
    // reduce to y, while two distinct owners with the same carrier cannot collapse.
    private static StructuralKey rangeTree(StructuralKey key, List<Integer> owners) {
        WorkBudget.charge(1L + key.scalars().size() + key.children().size());
        if (!RANGE_OPERATORS.contains(key.tag())) return null;
        var parts = new ArrayList<>(key.scalars());
        if (key.tag().equals("VARIABLE")) {
            String ref = parts.get(0);
            if (!ref.startsWith("dependency/")) return null;
            parts.set(0, Integer.toString(owners.get(Integer.parseInt(ref.substring("dependency/".length())))));
        }
        var children = new ArrayList<StructuralKey>();
        for (var child : key.children()) {
            var tree = rangeTree(child, owners);
            if (tree == null) return null;
            children.add(tree);
        }
        boolean union = key.tag().equals("PLUS");
        if (union || key.tag().equals("INTERSECT")) children.sort(null);
        if (union && !children.isEmpty() && children.stream().allMatch(children.get(0)::equals))
            return children.get(0);
        return StructuralKey.of(key.tag(), parts, children);
    }

    private record Range(Slot slot, int[] reads, Map<StructuralKey, Integer> labels) {
        Range(Slot slot, StructuralKey tree, int width) {
            this(slot, new int[width], new HashMap<>());
            count(tree);
        }

        private void count(StructuralKey key) {
            WorkBudget.charge(1);
            if (key.tag().equals("VARIABLE")) reads[Integer.parseInt(key.scalars().get(0))]++;
            else labels.merge(labelKey(key), 1, Integer::sum);
            for (var child : key.children()) count(child);
        }

        private int missingLabels(Range other) {
            WorkBudget.charge(1L + labels.size());
            int count = 0;
            for (var entry : labels.entrySet())
                count += Math.max(0, entry.getValue() - other.labels.getOrDefault(entry.getKey(), 0));
            return count;
        }
    }

    private record RangeComparison(List<Range> left, List<Range> right, int identityCost) {
        // A unit label update can cover one missing source label and one missing target
        // label. Insertions and deletions can cover only one. Counts include every read,
        // including repeated occurrences, after transporting the candidate's owner map.
        private boolean couldTie(int[] map) {
            WorkBudget.charge(1L + (long) map.length * map.length);
            int bound = 0;
            for (int i = 0; i < map.length; i++) {
                var a = left.get(i);
                var b = right.get(map[i]);
                int deleted = a.missingLabels(b), inserted = b.missingLabels(a);
                for (int owner = 0; owner < map.length; owner++) {
                    int difference = a.reads[owner] - b.reads[map[owner]];
                    deleted += Math.max(difference, 0);
                    inserted += Math.max(-difference, 0);
                }
                bound += Math.max(deleted, inserted);
                if (bound > identityCost) return false;
            }
            return true;
        }

        private boolean hasAlternative(int position, int[] map, boolean[] used, boolean moved) {
            WorkBudget.charge(1L + map.length);
            if (position == map.length) return moved && couldTie(map);
            for (int j = 0; j < map.length; j++) {
                if (used[j] || !left.get(position).slot.sameCarrier(right.get(j).slot)) continue;
                map[position] = j;
                used[j] = true;
                if (hasAlternative(position + 1, map, used, moved || position != j)) return true;
                used[j] = false;
            }
            return false;
        }
    }

    // Identity already matches both endpoints. A second domain-preserving bijection
    // would make source position an arbitrary choice between owners. Dependencies
    // precede their consumer, so their mappings are known at every recursive step.
    private static boolean hasOtherOwnerMapping(List<Slot> slots, int position, int[] mapping,
            boolean[] used, boolean moved) {
        WorkBudget.charge(1L + slots.size());
        if (position == slots.size()) return moved;
        var source = slots.get(position);
        for (int i = 0; i < slots.size(); i++) {
            var target = slots.get(i);
            if (used[i] || !source.sameDomain(target) || !mappedOwnersEqual(source, target, mapping)) continue;
            mapping[position] = i;
            used[i] = true;
            if (hasOtherOwnerMapping(slots, position + 1, mapping, used, moved || i != position)) return true;
            used[i] = false;
        }
        return false;
    }

    private static boolean mappedOwnersEqual(Slot source, Slot target, int[] mapping) {
        if (source.owners.size() != target.owners.size()) return false;
        for (int i = 0; i < source.owners.size(); i++)
            if (mapping[source.owners.get(i)] != target.owners.get(i)) return false;
        return true;
    }
}
