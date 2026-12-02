package is.fivefivefive.CanDis.core;

import java.util.ArrayDeque;
import java.util.Collections;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Objects;
import is.fivefivefive.CanDis.metric.ReplayValidationException;
import is.fivefivefive.CanDis.metric.TraceResources;
import org.json.JSONArray;
import org.json.JSONObject;

/** Carrier ordering after a flat ALL/SOME declaration range becomes a checked membership guard. */
public final class GuardedDomainCarriers {
    private GuardedDomainCarriers() { }

    public static boolean admits(NormalForm left, NormalForm right) {
        var a = left.getMatrixQuantiVars();
        var b = right.getMatrixQuantiVars();
        if (a.size() != b.size() || a.size() < 2 || a.size() > FastGroupedDeclarationOrbit.MAX_BINDINGS
                || !(FastPaidDeclarationAlignment.hasMixedRun(left) || FastPaidDeclarationAlignment.hasMixedRun(right)))
            return false;
        boolean leftDependent = dependent(a);
        if (leftDependent == dependent(b)) return false;
        var quantifier = a.get(0).getQuantifier();
        if (quantifier != QuantiVar.Quantifier.ALL && quantifier != QuantiVar.Quantifier.SOME) return false;
        // An additional carrier can offer another equally cheap paid alignment.
        // On wider prefixes only distinct, unchanged tuples force the complete
        // declaration correspondence independently of the guarded matrix.
        var widerTuples = new HashSet<List<String>>();
        for (int i = 0; i < a.size(); i++) {
            var x = a.get(i);
            var y = b.get(i);
            var type = x.getExactAlloyType();
            if (x.getQuantifier() != quantifier || y.getQuantifier() != quantifier
                    || x.getDisjointnessClass() != 0 || y.getDisjointnessClass() != 0
                    || !Objects.equals(x.getTypeName(), y.getTypeName())
                    || type == null || !type.equals(y.getExactAlloyType())
                    || !type.ancestryAlternatives().equals(y.getExactAlloyType().ancestryAlternatives())
                    || x.getDeclarationFrames().size() != 1 || y.getDeclarationFrames().size() != 1) return false;
            if (a.size() > 2 && (x.getCardinality() != y.getCardinality()
                    || !widerTuples.add(List.of(x.getTypeName(), x.getCardinality().name())))) return false;
            var fx = x.getDeclarationFrames().get(0);
            var fy = y.getDeclarationFrames().get(0);
            if (fx.dependencies().isEmpty() && fy.dependencies().isEmpty() && !fx.domain().equals(fy.domain())) return false;
        }
        return checkedEndpoint(left) && checkedEndpoint(right);
    }

    /** Original domains and their owners survive carrier sorting through source ordinals. */
    public static JSONObject certificate(NormalForm left, NormalForm right) {
        boolean dependentScope = !admits(left, right);
        if (dependentScope && !SourceDependencyScope.admitsChangedRanges(left, right)
                && !SourceDependencyScope.admitsGapped(left, right)) return null;
        return new JSONObject().put("source", slots(left, dependentScope)).put("target", slots(right, dependentScope));
    }

    public static JSONArray slots(NormalForm form) {
        return slots(form, false);
    }

    public static JSONArray slots(NormalForm form, boolean dependentScope) {
        var slots = new JSONArray();
        var variables = form.getMatrixQuantiVars();
        for (int i = 0; i < variables.size(); i++) {
            var frame = variables.get(i).getDeclarationFrames().get(0);
            var domain = form.retainedDeclarationDomainEvidence(frame, dependentScope);
            if (domain == null) throw new ReplayValidationException("Missing original declaration guard");
            var dependencies = new JSONArray();
            for (var dependency : frame.dependencies()) {
                int j = 0;
                while (j < i && variables.get(j) != dependency) j++;
                if (j == i) throw new ReplayValidationException("Foreign declaration dependency");
                dependencies.put(j);
            }
            slots.put(domain.put("ordinal", i).put("ownerOrdinals", dependencies)
                    .put("declarationOccurrence", frame.declarationOccurrence()).put("variableOccurrence", frame.variableOccurrence()));
        }
        return slots;
    }

    public static void verify(JSONObject program, JSONObject expected) {
        if (expected == null ? program.has("guardedCarrierDomains")
                : !expected.similar(program.optJSONObject("guardedCarrierDomains")))
            throw new ReplayValidationException("Guarded carrier domains differ from the prepared declarations");
    }

    private static boolean dependent(List<QuantiVar> bindings) {
        return bindings.stream().flatMap(q -> q.getDeclarationFrames().stream())
                .anyMatch(frame -> !frame.dependencies().isEmpty());
    }

    public static EGraphNode guardAt(NormalForm form, JSONObject slot) {
        var node = form.getMatrixEGraph();
        var path = slot.getString("path").split("/");
        for (int i = 2; i < path.length; i += 2) node = node.getChildren().get(Integer.parseInt(path[i]));
        return node;
    }

    // The projection retains an exact source pointer on variable reads. Its
    // membership parent is then identified by polarity and this exclusive read.
    private static boolean ownsMembershipRead(NormalForm form, EGraphNode guard) {
        var read = guard.getChildren().get(0);
        var seen = Collections.newSetFromMap(new IdentityHashMap<EGraphNode,Boolean>());
        var pending = new ArrayDeque<EGraphNode>();
        pending.add(form.getMatrixEGraph());
        while (!pending.isEmpty()) {
            var node = pending.removeFirst();
            if (!seen.add(node)) continue;
            if (node != guard && node.getOpcode() == guard.getOpcode() && !node.getChildren().isEmpty()
                    && node.getChildren().get(0) == read) return false;
            pending.addAll(node.getChildren());
        }
        return true;
    }

    private static boolean checkedEndpoint(NormalForm form) {
        return checkedEndpoint(form, false);
    }

    static boolean checkedEndpoint(NormalForm form, boolean dependentScope) {
        if (!form.getLocalQuantiVars().isEmpty() || form.hasIssuedGroupedDeclarations() || !form.matrixDeclarationsMatchSource()) return false;
        try {
            if (!FastPaidDeclarationAlignment.supportsDeclarations(form, false, false)
                    || !FastPaidDeclarationAlignment.declaredReadsMatchSource(form)) return false;
            for (var q : form.getMatrixQuantiVars()) {
                var frame = q.getDeclarationFrames().get(0);
                var retained = form.retainedDeclarationDomainEvidence(frame, dependentScope);
                if (retained == null || !retained.getString("kind").equals(frame.dependencies().isEmpty()
                        ? "declaration-carrier" : "matrix-membership")) return false;
                if (!frame.dependencies().isEmpty() && !ownsMembershipRead(form, guardAt(form, retained))) return false;
            }
            return true;
        } catch (TraceResources.Exhausted limit) {
            return false;
        }
    }
}
