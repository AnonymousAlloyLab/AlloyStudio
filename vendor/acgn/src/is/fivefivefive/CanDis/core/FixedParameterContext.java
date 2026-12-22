package is.fivefivefive.CanDis.core;

import is.fivefivefive.CanDis.metric.DeclarationReplay;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;

/** Source-authenticated predicate parameters. Their declaration order is fixed, including across gaps. */
public final class FixedParameterContext {
    private FixedParameterContext() { }

    public static boolean admits(NormalForm a, NormalForm b) {
        var x = a.getParams();
        var y = b.getParams();
        if (x.isEmpty() || x.size() != y.size()) return false;
        for (int i = 0; i < x.size(); i++) {
            var l = x.get(i);
            var r = y.get(i);
            if (!a.authenticFixedParameter(l, i) || !b.authenticFixedParameter(r, i)
                    || l.getQuantifier() != r.getQuantifier() || l.getCardinality() != r.getCardinality()
                    || !l.getExactAlloyType().equals(r.getExactAlloyType())
                    || !l.getExactAlloyType().ancestryAlternatives().equals(r.getExactAlloyType().ancestryAlternatives())
                    || !l.getDeclarationFrames().get(0).domain().equals(r.getDeclarationFrames().get(0).domain())) return false;
        }
        return true;
    }

    static boolean independentParameters(NormalForm form) {
        if (form.getTemporalOp() != NormalForm.TemporalOp.NONE || !form.getTemporalChildren().isEmpty()
                || !form.getInheritedQuantiVars().isEmpty() || !form.getPhaseLocalBindingImports().isEmpty()) return false;
        for (int i = 0; i < form.getParams().size(); i++)
            if (!form.authenticFixedParameter(form.getParams().get(i), i)) return false;
        return true;
    }

    /** At an empty endpoint the complete ordered path consists of forced gaps. */
    public static boolean oneSided(NormalForm a, NormalForm b) {
        return a.getParams().isEmpty() != b.getParams().isEmpty() && independentParameters(a) && independentParameters(b);
    }

    public static boolean admitsNativePath(NormalForm a, NormalForm b, CanonicalDistance.MultiplicityOrder order) {
        return oneSided(a, b) || selectsPath(a, b, order);
    }

    static boolean selectsPath(NormalForm a, NormalForm b, CanonicalDistance.MultiplicityOrder order) {
        return !a.getParams().isEmpty() && !b.getParams().isEmpty()
                && (!admits(a, b) || order == CanonicalDistance.MultiplicityOrder.LEGACY
                    && (!a.getMatrixQuantiVars().isEmpty() || !b.getMatrixQuantiVars().isEmpty()))
                && independentParameters(a) && independentParameters(b)
                && a.getLocalQuantiVars().isEmpty() && b.getLocalQuantiVars().isEmpty()
                && a.matrixDeclarationsMatchSource() && b.matrixDeclarationsMatchSource()
                && FastPaidDeclarationAlignment.declaredReadsMatchSource(a, true)
                && FastPaidDeclarationAlignment.declaredReadsMatchSource(b, true);
    }

    static int gapCost(List<NormalForm> left, List<NormalForm> right) {
        if (left.size() != 1 || right.size() != 1) return 0;
        var a = left.get(0);
        var b = right.get(0);
        if (admits(a, b) || !admitsNativePath(a, b, CanonicalDistance.MultiplicityOrder.LEGACY)) return 0;
        return CanonicalDistance.originalDeclarationMinimum(left.get(0).getParams(), right.get(0).getParams());
    }

    public static boolean parameterOnly(NormalForm f) {
        return !f.getParams().isEmpty() && f.getTemporalOp() == NormalForm.TemporalOp.NONE
                && f.getTemporalChildren().isEmpty() && f.getInheritedQuantiVars().isEmpty()
                && f.getPhaseLocalBindingImports().isEmpty() && f.getMatrixQuantiVars().isEmpty()
                && f.getLocalQuantiVars().isEmpty() && f.matrixDeclarationsMatchSource()
                && FastPaidDeclarationAlignment.declaredReadsMatchSource(f, true);
    }

    static boolean admitsParameterOnly(List<NormalForm> as, List<NormalForm> bs) {
        if (as.size() != 1 || bs.size() != 1) return false;
        var a = as.get(0);
        var b = bs.get(0);
        return admits(a, b) && parameterOnly(a) && parameterOnly(b);
    }

    static void link(NormalForm a, NormalForm b, Map<String, String> mapping) {
        for (int i = 0; i < a.getParams().size(); i++)
            mapping.put(a.getParams().get(i).getName(), b.getParams().get(i).getName());
    }

    public static List<DeclarationReplay.Atom> atoms(NormalForm form) {
        var atoms = new ArrayList<DeclarationReplay.Atom>();
        var parameters = form.getParams();
        for (int i = 0; i < parameters.size(); i++) {
            var q = parameters.get(i);
            if (!form.authenticFixedParameter(q, i)) throw new IllegalArgumentException("Foreign parameter declaration");
            var frame = q.getDeclarationFrames().get(0);
            var admission = new org.json.JSONArray().put(q.getName()).put(q.getBindingPath())
                    .put(frame.declarationOccurrence()).put(frame.variableOccurrence()).put(frame.domain().stableString());
            atoms.add(new DeclarationReplay.Atom("parameter/" + i, List.of(q.getQuantifier().name(),
                    q.getRepairTypeName(), q.getCardinality().name(), "0"), admission.toString()));
        }
        return List.copyOf(atoms);
    }
}
