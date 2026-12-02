package is.fivefivefive.CanDis.core;

import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;

/** Source scopes for presenting independent ALL/SOME declarations in a temporal comparison. */
public final class TemporalMultiplicityOwner {
    private TemporalMultiplicityOwner() { }

    enum Presentation { BINARY_PERMUTATION, ORIGINAL_ORDER, TERNARY_MINIMUM }
    record Owner(int phase, Presentation presentation) { }

    /** Phase of the existing binary, uniform-carrier paid permutation, if present. */
    public static int sharedOwner(List<NormalForm> left, List<NormalForm> right) {
        var owner = presentationOwner(left, right);
        return owner != null && owner.presentation() == Presentation.BINARY_PERMUTATION ? owner.phase() : -1;
    }

    static Owner presentationOwner(List<NormalForm> left, List<NormalForm> right) {
        int index = sharedIndependentOwner(left, right);
        if (index < 0) return null;
        var a = left.get(index);
        var b = right.get(index);
        var x = a.getMatrixQuantiVars();
        var y = b.getMatrixQuantiVars();
        if (uniformCardinality(x) && uniformCardinality(y) || x.get(0).getQuantifier() != y.get(0).getQuantifier()
                || !independentCarrierRun(a, x) || !independentCarrierRun(b, y)) return null;
        for (int i = 0; i < x.size(); i++) if (!sameCarrier(x.get(i), y.get(i))) return null;
        boolean uniformDomain = x.stream().allMatch(q -> sameDomain(x.get(0), q));
        if (x.size() == 2 && uniformDomain) return new Owner(index, Presentation.BINARY_PERMUTATION);
        // A position-preserving presentation cannot exchange two different range guards.
        if (x.size() == 2) {
            // This source order must attain the minimum declaration charge. Each equal
            // cardinality saves one update; a delete/insert pair already costs two.
            int original = equalCards(x.get(0), y.get(0)) + equalCards(x.get(1), y.get(1));
            int exchanged = equalCards(x.get(0), y.get(1)) + equalCards(x.get(1), y.get(0));
            return original >= exchanged ? new Owner(index, Presentation.ORIGINAL_ORDER) : null;
        }
        if (x.size() != 3 || !uniformDomain) return null;
        // Equal payloads bound the number of free declaration diagonals. An
        // identity order attains the minimum iff it realizes every such diagonal.
        int freeDiagonals = 0;
        for (var card : QuantiVar.Cardinality.values()) {
            int shared = Math.min(count(x, card), count(y, card));
            if (shared > 1) return null;
            freeDiagonals += shared;
        }
        int original = equalCards(x.get(0), y.get(0)) + equalCards(x.get(1), y.get(1)) + equalCards(x.get(2), y.get(2));
        return original == freeDiagonals ? new Owner(index, Presentation.TERNARY_MINIMUM) : null;
    }

    private static int count(List<QuantiVar> variables, QuantiVar.Cardinality card) {
        return (int) variables.stream().filter(q -> q.getCardinality() == card).count();
    }

    private static int equalCards(QuantiVar x, QuantiVar y) {
        return x.getCardinality() == y.getCardinality() ? 1 : 0;
    }

    private static boolean uniformCardinality(List<QuantiVar> variables) {
        return variables.stream().allMatch(q -> q.getCardinality() == variables.get(0).getCardinality());
    }

    /** The two original phase trees must agree and have one corresponding declaration owner.
     * Callers additionally check the original domains before issuing a presentation. */
    private static int sharedIndependentOwner(List<NormalForm> left, List<NormalForm> right) {
        if (left.size() < 2 || left.size() != right.size()) return -1;
        int owner = -1;
        for (int phase = 0; phase < left.size(); phase++) {
            var a = left.get(phase);
            var b = right.get(phase);
            if (!a.getPhasePath().equals(b.getPhasePath()) || a.getTemporalOp() != b.getTemporalOp()
                    || !a.matrixDeclarationsMatchSource() || !b.matrixDeclarationsMatchSource()
                    || !plainPhase(a) || !plainPhase(b) || !childPaths(a).equals(childPaths(b))) return -1;
            var x = a.getMatrixQuantiVars();
            var y = b.getMatrixQuantiVars();
            if (x.isEmpty() && y.isEmpty()) continue;
            if (owner >= 0 || x.isEmpty() || x.size() != y.size()) return -1;
            owner = phase;
        }
        return owner >= 0 && inheritsFromOwner(left, owner) && inheritsFromOwner(right, owner) ? owner : -1;
    }

    /** Present each issuing phase's own independent prefix in lexical order. The
     * flat and temporal owners need not correspond; this grants no cross-phase exchange. */
    static boolean flatTemporalOrder(List<NormalForm> left, List<NormalForm> right) {
        if (left.isEmpty() || right.isEmpty() || (left.size() == 1) == (right.size() == 1)) return false;
        var a = singleIndependentPrefix(left);
        var b = singleIndependentPrefix(right);
        return !a.isEmpty() && a.size() == b.size() && a.get(0).getQuantifier() == b.get(0).getQuantifier()
                && sameCarrier(a.get(0), b.get(0));
    }

    private static List<QuantiVar> singleIndependentPrefix(List<NormalForm> phases) {
        if (phases.get(0).getTemporalOp() != NormalForm.TemporalOp.NONE) return List.of();
        int owner = -1;
        for (int i = 0; i < phases.size(); i++) {
            var phase = phases.get(i);
            if (!plainPhase(phase) || !phase.matrixDeclarationsMatchSource()
                    || phase.comparisonTemporalChildren().size() != phase.comparisonSource().getTemporalChildren().size())
                return List.of();
            var variables = phase.getMatrixQuantiVars();
            if (variables.isEmpty()) continue;
            if (owner >= 0 || !independentRun(phase, variables)) return List.of();
            owner = i;
        }
        return owner >= 0 && inheritsFromOwner(phases, owner) ? phases.get(owner).getMatrixQuantiVars() : List.of();
    }

    private static boolean plainPhase(NormalForm phase) {
        return phase.getParams().isEmpty() && phase.getLocalQuantiVars().isEmpty()
                && phase.getPhaseLocalBindingImports().isEmpty()
                && sameVariables(phase.getInheritedQuantiVars(), phase.comparisonSource().getInheritedQuantiVars());
    }

    private static List<String> childPaths(NormalForm phase) {
        return phase.comparisonTemporalChildren().stream().map(NormalForm::getPhasePath).toList();
    }

    private static boolean inheritsFromOwner(List<NormalForm> forms, int ownerIndex) {
        var positions = new IdentityHashMap<NormalForm, Integer>();
        var paths = new HashSet<String>();
        int[] parents = new int[forms.size()];
        java.util.Arrays.fill(parents, -1);
        for (int i = 0; i < forms.size(); i++) {
            var form = forms.get(i);
            if (positions.put(form.comparisonSource(), i) != null || !paths.add(form.getPhasePath())) return false;
        }
        for (int i = 0; i < forms.size(); i++) {
            var form = forms.get(i);
            for (var child : form.comparisonTemporalChildren()) {
                var original = child.comparisonSource();
                var index = positions.get(original);
                if (index == null || index <= i || parents[index] >= 0
                        || form.comparisonSource().getTemporalChildren().stream().noneMatch(c -> c == original)) return false;
                parents[index] = i;
            }
        }
        var owner = forms.get(ownerIndex);
        for (int i = 0; i < forms.size(); i++) {
            if (i > 0 && parents[i] < 0) return false;
            int ancestor = parents[i];
            while (ancestor >= 0 && ancestor != ownerIndex) ancestor = parents[ancestor];
            var expected = ancestor == ownerIndex ? owner.getMatrixQuantiVars() : List.<QuantiVar>of();
            if (!sameVariables(forms.get(i).getInheritedQuantiVars(), expected)) return false;
        }
        return true;
    }

    static boolean sameVariables(List<QuantiVar> left, List<QuantiVar> right) {
        if (left.size() != right.size()) return false;
        for (int i = 0; i < left.size(); i++) if (left.get(i) != right.get(i)) return false;
        return true;
    }

    private static boolean independentRun(NormalForm phase, List<QuantiVar> variables) {
        return independentCarrierRun(phase, variables)
                && variables.stream().allMatch(v -> sameDomain(variables.get(0), v));
    }

    private static boolean independentCarrierRun(NormalForm phase, List<QuantiVar> variables) {
        if (variables.size() < 2 || variables.size() > FastGroupedDeclarationOrbit.MAX_BINDINGS) return false;
        var first = variables.get(0);
        if (first.getQuantifier() != QuantiVar.Quantifier.ALL && first.getQuantifier() != QuantiVar.Quantifier.SOME)
            return false;
        var owners = new HashSet<String>();
        for (var variable : variables) {
            var frames = variable.getDeclarationFrames();
            if (variable.getQuantifier() != first.getQuantifier() || variable.getDisjointnessClass() != 0
                    || !owners.add(variable.getBindingPath()) || frames.size() != 1 || !frames.get(0).dependencies().isEmpty()
                    || !phase.retainedDeclarationDomain(frames.get(0)) || !sameType(first, variable)
                    || !first.getExactAlloyType().sharesParserModuleAuthorityWith(variable.getExactAlloyType())) return false;
        }
        return true;
    }

    private static boolean sameCarrier(QuantiVar a, QuantiVar b) {
        return sameType(a, b) && sameDomain(a, b);
    }

    private static boolean sameDomain(QuantiVar a, QuantiVar b) {
        return a.getDeclarationFrames().get(0).domain().equals(b.getDeclarationFrames().get(0).domain());
    }

    private static boolean sameType(QuantiVar a, QuantiVar b) {
        var x = a.getExactAlloyType();
        var y = b.getExactAlloyType();
        return x != null && y != null && x.hasParserAuthenticatedAncestry() && y.hasParserAuthenticatedAncestry()
                && x.equals(y) && x.ancestryAlternatives().equals(y.ancestryAlternatives());
    }
}
