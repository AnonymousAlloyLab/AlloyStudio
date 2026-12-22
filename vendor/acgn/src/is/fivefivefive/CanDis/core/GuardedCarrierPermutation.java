package is.fivefivefive.CanDis.core;

import is.fivefivefive.CanDis.metric.MatrixDecision;
import is.fivefivefive.CanDis.metric.ReplayValidationException;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Set;
import org.json.JSONArray;
import org.json.JSONObject;

/** A permutation of projected ONE carriers, with each original range still owned by its matrix guard. */
final class GuardedCarrierPermutation {
    private GuardedCarrierPermutation() { }

    static QuantiVar root(NormalForm form) {
        QuantiVar root = null;
        for (var variable : form.getMatrixQuantiVars()) {
            if (variable.getDeclarationFrames().size() != 1) return null;
            if (variable.getDeclarationFrames().get(0).dependencies().isEmpty()) {
                if (root != null) return null;
                root = variable;
            }
        }
        return root;
    }

    static boolean projectsIssuedGuards(NormalForm original, NormalForm view) {
        if (view.comparisonSource() != original
                || !GuardedDomainCarriers.checkedEndpoint(original, true) || !GuardedDomainCarriers.checkedEndpoint(view, true))
            return false;
        var origins = GuardedDomainCarriers.slots(original, true);
        var compared = GuardedDomainCarriers.slots(view, true);
        for (int i = 0; i < origins.length(); i++) {
            var a = origins.getJSONObject(i);
            var b = compared.getJSONObject(i);
            if (!a.getString("kind").equals(b.getString("kind"))
                    || original.getMatrixQuantiVars().get(i) != view.getMatrixQuantiVars().get(i)) return false;
            if (!"matrix-membership".equals(a.getString("kind"))) continue;
            var source = GuardedDomainCarriers.guardAt(original, a);
            var projected = GuardedDomainCarriers.guardAt(view, b);
            if (source.getSourceOccurrenceLineage() != projected.getSourceOccurrenceLineage()
                    || source.getChildren().get(0).getSourceOccurrenceLineage() != projected.getChildren().get(0).getSourceOccurrenceLineage())
                return false;
        }
        return true;
    }

    private record BodyStep(EGraphNode source, EGraphNode target, String kind, int charge, int leftIndex, int rightIndex) { }

    // The retained native paths must differ only inside their issued ranges.
    // Partition by occurrence, so a user-written identical membership remains a body operation.
    static int preservedBodySteps(NormalForm source, NormalForm target,
            MatrixDecision<EGraphNode> baseline, MatrixDecision<EGraphNode> candidate) {
        var leftGuards = guards(source);
        var rightGuards = guards(target);
        var before = body(baseline, leftGuards, rightGuards);
        if (before == null) return -1;
        var after = body(candidate, leftGuards, rightGuards);
        return before.equals(after) ? before.size() : -1;
    }

    private static Set<EGraphNode> guards(NormalForm form) {
        var result = java.util.Collections.newSetFromMap(new IdentityHashMap<EGraphNode, Boolean>());
        for (Object raw : GuardedDomainCarriers.slots(form, true)) {
            var slot = (JSONObject) raw;
            if ("matrix-membership".equals(slot.getString("kind"))) result.add(GuardedDomainCarriers.guardAt(form, slot));
        }
        return result;
    }

    private static List<BodyStep> body(MatrixDecision<EGraphNode> root, Set<EGraphNode> leftGuards, Set<EGraphNode> rightGuards) {
        var left = new HashSet<>(leftGuards);
        var right = new HashSet<>(rightGuards);
        var steps = new ArrayList<BodyStep>();
        return append(root, -1, -1, left, right, steps) && left.isEmpty() && right.isEmpty() ? steps : null;
    }

    private static boolean append(MatrixDecision<EGraphNode> op, int i, int j, Set<EGraphNode> leftGuards,
            Set<EGraphNode> rightGuards, List<BodyStep> steps) {
        boolean left = leftGuards.remove(op.source()), right = rightGuards.remove(op.target());
        if (left || right) return (left || op.source() == null) && (right || op.target() == null);
        if (op.kind().equals("select")) return false;
        int charge = op.kind().equals("node") ? op.headCost() : op.cost();
        steps.add(new BodyStep(op.source(), op.target(), op.kind(), charge, i, j));
        for (var edge : op.children())
            if (!append(edge.decision(), edge.leftIndex(), edge.rightIndex(), leftGuards, rightGuards, steps)) return false;
        return true;
    }

    static JSONArray guardActions(NormalForm original, NormalForm view, List<QuantiVar> order, int[] permutation,
            JSONArray operations, String side) {
        var origins = GuardedDomainCarriers.slots(original, true);
        var slots = GuardedDomainCarriers.slots(view, true);
        var position = new IdentityHashMap<QuantiVar, Integer>();
        for (int i = 0; i < permutation.length; i++) position.put(order.get(permutation[i]), i);
        var result = new JSONArray();
        for (int i = 0; i < slots.length(); i++) {
            var slot = slots.getJSONObject(i);
            if (!"matrix-membership".equals(slot.getString("kind"))) continue;
            var source = origins.getJSONObject(i);
            var originalGuard = GuardedDomainCarriers.guardAt(original, source);
            var viewGuard = GuardedDomainCarriers.guardAt(view, slot);
            var q = original.getMatrixQuantiVars().get(i);
            if (q != view.getMatrixQuantiVars().get(i) || originalGuard.getSourceOccurrenceLineage() != viewGuard.getSourceOccurrenceLineage()
                    || originalGuard.getChildren().get(0).getSourceOccurrenceLineage() != viewGuard.getChildren().get(0).getSourceOccurrenceLineage())
                throw new ReplayValidationException("Foreign projected carrier guard or binding read");
            var owners = new JSONArray();
            for (var owner : q.getDeclarationFrames().get(0).dependencies()) owners.put(position.get(owner).intValue());
            int index = -1;
            for (int op = 0; op < operations.length(); op++) {
                var edit = operations.getJSONObject(op);
                if (edit.isNull(side)) continue;
                var cell = edit.getJSONObject(side.equals("source") ? "before" : "after");
                var nativeEvidence = new JSONObject(cell.getString("nativeEvidence"));
                if (nativeEvidence.getLong("sourceOccurrenceLineage") == viewGuard.getSourceOccurrenceLineage()) {
                    if (index != -1) throw new ReplayValidationException("Repeated projected guard matrix operation");
                    index = op;
                }
            }
            if (index < 0) throw new ReplayValidationException("Missing projected guard matrix operation");
            result.put(new JSONObject().put("ordinal", i).put("coordinate", position.get(q).intValue())
                    .put("ownerOrdinals", slot.getJSONArray("ownerOrdinals")).put("ownerCoordinates", owners)
                    .put("guardOccurrence", viewGuard.getSourceOccurrenceLineage())
                    .put("readOccurrence", viewGuard.getChildren().get(0).getSourceOccurrenceLineage())
                    .put("originalGuardPath", source.getString("path"))
                    .put("matrixPath", operations.getJSONObject(index).getString(side)).put("matrixAction", index));
        }
        return result;
    }
}
