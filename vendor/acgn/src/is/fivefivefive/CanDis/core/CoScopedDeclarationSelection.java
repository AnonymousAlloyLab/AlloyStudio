package is.fivefivefive.CanDis.core;

import is.fivefivefive.CanDis.WorkBudget;
import is.fivefivefive.CanDis.metric.DeclarationReplay;
import is.fivefivefive.CanDis.metric.TraceResources;
import java.util.ArrayList;
import java.util.List;
import java.util.function.ToIntFunction;
import org.json.JSONObject;

/** Coordinate selection for one rectangular ALL/SOME telescope lowered to guarded carriers. */
public final class CoScopedDeclarationSelection {
    private final List<QuantiVar> source;
    private final List<QuantiVar> target;
    private final int[] leftCounts = new int[QuantiVar.Cardinality.values().length];
    private final int[] rightCounts = new int[leftCounts.length];
    private final int[] current;
    private final boolean[] used;
    private final ToIntFunction<int[]> matrixCost;
    private long visits;
    private int bestCost = Integer.MAX_VALUE;
    private int[] best;

    private CoScopedDeclarationSelection(NormalForm a, NormalForm b, ToIntFunction<int[]> matrixCost) {
        source = a.getMatrixQuantiVars();
        target = b.getMatrixQuantiVars();
        DeclarationReplay.requireBounded(source.size(), target.size());
        this.matrixCost = matrixCost;
        current = new int[source.size()];
        used = new boolean[target.size()];
        for (var q : source) leftCounts[q.getCardinality().ordinal()]++;
        for (var q : target) rightCounts[q.getCardinality().ordinal()]++;
    }

    // There are P(max(L,R),min(L,R)) ways to retain every equal-cardinality
    // pair within a class. After that, an injection pairs the remaining excess
    // copies. Every visited prefix extends to a complete optimum. Width times
    // the leaf count therefore bounds the visits in either direction.
    static boolean withinBudget(NormalForm a, NormalForm b) {
        var xs = a.getMatrixQuantiVars();
        var ys = b.getMatrixQuantiVars();
        try {
            DeclarationReplay.requireBounded(xs.size(), ys.size());
        } catch (TraceResources.Exhausted tooLarge) {
            return false;
        }
        long budget = FastPaidDeclarationAlignment.MAX_VISITS / Math.max(1, Math.max(xs.size(), ys.size()));
        int[] left = new int[QuantiVar.Cardinality.values().length];
        int[] right = new int[left.length];
        for (var q : xs) left[q.getCardinality().ordinal()]++;
        for (var q : ys) right[q.getCardinality().ordinal()]++;
        int equal = 0;
        for (int i = 0; i < left.length && budget > 0; i++) {
            int keep = Math.min(left[i], right[i]);
            equal += keep;
            budget = remainingBudget(budget, Math.max(left[i], right[i]), keep);
        }
        return budget > 0 && remainingBudget(budget, Math.max(xs.size(), ys.size()) - equal,
                Math.min(xs.size(), ys.size()) - equal) > 0;
    }

    private static long remainingBudget(long budget, int choices, int count) {
        for (int i = 0; i < count && budget > 0; i++) budget /= choices - i;
        return budget;
    }

    public static PaidDeclarationPresentation select(NormalForm source, NormalForm target, ToIntFunction<int[]> cost) {
        var search = new CoScopedDeclarationSelection(source, target, cost);
        search.search();
        var a = new ArrayList<Integer>();
        var b = new ArrayList<Integer>();
        boolean[] linked = new boolean[search.target.size()];
        for (int i = 0; i < search.best.length; i++) if (search.best[i] >= 0) {
            a.add(i);
            b.add(search.best[i]);
            linked[search.best[i]] = true;
        }
        for (int i = 0; i < search.best.length; i++) if (search.best[i] < 0) a.add(i);
        for (int j = 0; j < linked.length; j++) if (!linked[j]) b.add(j);
        return new PaidDeclarationPresentation(0, a, 0, b);
    }

    // At the minimum declaration tariff every possible equal-payload pair must
    // be retained. Only excess source copies can go to excess target copies.
    // Original-ordinal traversal breaks equal matrix-cost ties reproducibly.
    private void search() {
        int depth = 0;
        int deletes = Math.max(0, source.size() - target.size());
        int[] next = new int[current.length + 1];
        while (depth >= 0 && bestCost != 0) {
            WorkBudget.charge(1);
            if (depth == current.length) {
                int cost = matrixCost.applyAsInt(current);
                if (cost < bestCost) {
                    bestCost = cost;
                    best = current.clone();
                }
            } else {
                int from = source.get(depth).getCardinality().ordinal();
                boolean advanced = false;
                while (next[depth] <= target.size()) {
                    WorkBudget.charge(1);
                    int j = next[depth]++;
                    if (j == target.size()) {
                        if (deletes == 0 || leftCounts[from] <= rightCounts[from]) continue;
                        current[depth] = -1;
                        deletes--;
                    } else {
                        if (used[j]) continue;
                        int to = target.get(j).getCardinality().ordinal();
                        if (from != to && (leftCounts[from] <= rightCounts[from] || rightCounts[to] <= leftCounts[to])) continue;
                        current[depth] = j;
                        rightCounts[to]--;
                        used[j] = true;
                    }
                    if (++visits > FastPaidDeclarationAlignment.MAX_VISITS)
                        throw new TraceResources.Exhausted("COSCOPED_DECLARATION_SEARCH_BUDGET");
                    leftCounts[from]--;
                    next[++depth] = 0;
                    advanced = true;
                    break;
                }
                if (advanced) continue;
            }
            if (--depth < 0) break;
            leftCounts[source.get(depth).getCardinality().ordinal()]++;
            int j = current[depth];
            if (j < 0) deletes++;
            else {
                rightCounts[target.get(j).getCardinality().ordinal()]++;
                used[j] = false;
            }
        }
    }

    public static JSONObject domains(NormalForm a, NormalForm b) {
        return new JSONObject().put("source", GuardedDomainCarriers.slots(a, true))
                .put("target", GuardedDomainCarriers.slots(b, true));
    }

    public static void verify(JSONObject program, JSONObject expected) {
        if (program.has("coScopedDeclarationDomains") != (expected != null)
                || expected != null && !expected.similar(program.optJSONObject("coScopedDeclarationDomains")))
            throw new IllegalArgumentException("Changed co-scoped original declaration domains");
    }
}
