package is.fivefivefive.CanDis;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.Map;
import java.util.WeakHashMap;
import java.util.ArrayDeque;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Set;
import java.util.List;

import is.fivefivefive.ACGN.asg.Multigraph;
import is.fivefivefive.ACGN.visitor.MASGVisitor.PredicateGraph;
import is.fivefivefive.CanDis.augmentation.rules.PredicateNormalizer;
import is.fivefivefive.CanDis.core.CanonicalDistance;
import is.fivefivefive.CanDis.core.NormalForm;
import is.fivefivefive.CanDis.ir.IRAgent;
import is.fivefivefive.CanDis.theory.SemanticProfile;

/** Alloy/MASG adapter for the parser-independent canonical-distance core. */
public final class Canonical {
    private Canonical() {
    }

    public static int distance(Multigraph left, Multigraph right) {
        var roots = prepareTogether(left,right);
        return distance(roots.left(), roots.right());
    }

    /** A finite class of selected declarations. Besides direct Lean edges,
     * either retained root can already be equal under the IR normalizer.
     * Neither command scopes nor solver answers enter this closure. */
    private record Component(PredicateGraph best, boolean containsTarget, List<String> rules) {}

    // Keep only ordinal links, never source graphs or mutable prepared values.
    // The first root is unique to the traversal. A larger forest or different
    // semantic profile invalidates the cached links.
    private record AliasIndex(SemanticProfile profile, BitSet[] neighbors) {}
    private static final Map<PredicateGraph,AliasIndex> ALIASES =
            Collections.synchronizedMap(new WeakHashMap<>());

    private static BitSet[] aliasIndex(List<PredicateGraph> roots, SemanticProfile profile) {
        var cached = ALIASES.get(roots.get(0));
        if (cached != null && cached.neighbors.length == roots.size() && cached.profile.equals(profile))
            return cached.neighbors;
        var links = new BitSet[roots.size()];
        var values = new Prepared[roots.size()];
        for (int i=0; i<roots.size(); i++) {
            links[i] = new BitSet();
            try {
                values[i] = independent(roots.get(i),profile);
            } catch (IllegalArgumentException | UnsupportedOperationException
                    | is.fivefivefive.CanDis.theory.CanonicalizationDomainException unsupported) {
                // An unavailable sibling contributes no IR equality edge.
                // Preparing that declaration itself still propagates its error.
                continue;
            }
            for (int j=0; j<i; j++) {
                if (values[j] != null && retainedIntersection(values[i],values[j])) {
                    links[i].set(j);
                    links[j].set(i);
                }
            }
        }
        ALIASES.put(roots.get(0),new AliasIndex(profile,links));
        return links;
    }

    private static Component component(PredicateGraph start, PredicateGraph target, SemanticProfile profile) {
        var remaining = new ArrayList<>(start.roots());
        var rules = new java.util.TreeSet<String>();
        var roots = start.roots();
        var aliases = roots.size()>2 ? aliasIndex(roots,profile) : null;
        remaining.remove(start);
        var queue = new ArrayDeque<PredicateGraph>();
        queue.add(start);
        var best = start;
        while (!queue.isEmpty()) {
            var root = queue.remove();
            var it = remaining.iterator();
            while (it.hasNext()) {
                var other = it.next();
                var edge = PredicateNormalizer.structural(start.module,root.source,other.source,profile);
                if (edge.isEmpty()) {
                    // Two-root callers handle this witness directly. For a
                    // larger forest it can connect two different proof paths.
                    if (aliases == null || !aliases[roots.indexOf(root)].get(roots.indexOf(other))) continue;
                }
                rules.addAll(edge);
                int order = PredicateNormalizer.compare(other.source,best.source);
                if (order < 0 || (order == 0 && other.source.label.compareTo(best.source.label)<0))
                    best = other;
                queue.add(other);
                it.remove();
            }
        }
        return new Component(best, target != null && start.roots().contains(target)
                && !remaining.contains(target), List.copyOf(rules));
    }

    private static boolean sameRoot(Prepared a, Prepared b) {
        return canonicalFormSize(a) == canonicalFormSize(b)
                && CanonicalDistance.distance(a.delegate,b.delegate) == 0;
    }

    private static boolean retainedIntersection(Prepared a, Prepared b) {
        if (a.original == null && b.original == null) return false;
        return sameRoot(a.originalRoot(),b.originalRoot()) || sameRoot(a,b)
                || (a.original != null && b.original != null
                    && (sameRoot(a,b.original) || sameRoot(a.original,b)));
    }

    public record Roots(Prepared left, Prepared right, List<String> jointRules,
                        List<String> leftRules, List<String> rightRules, boolean originalWitness) {}

    /** Joint extraction also retains any meeting point of the two original
     * normal forms. Independently rebuild both arms from the chosen root. */
    public static Roots prepareTogether(Multigraph left, Multigraph right) {
        var a = prepareIndependent(left);
        var b = prepareIndependent(right);
        if (left instanceof PredicateGraph x && right instanceof PredicateGraph y
                && x.module != null && x.module == y.module && x.source != null && y.source != null) {
            var rules = PredicateNormalizer.structural(x.module,x.source,y.source);
            PredicateGraph selected = null;
            if (x.roots().size()>2 && x.roots().contains(y)) {
                var closure = component(x,y,a.semanticProfile);
                if (closure.containsTarget()) {
                    selected = closure.best();
                    if (rules.isEmpty()) rules = closure.rules();
                }
            } else if (!rules.isEmpty()) {
                selected = PredicateNormalizer.compare(x.source,y.source)<=0 ? x : y;
            }
            if (selected != null) {
                return new Roots(selected==x ? a : prepareIndependent(selected),
                        selected==y ? b : prepareIndependent(selected),rules,a.predicateRules,b.predicateRules,false);
            }
        }
        return extractRetained(a,b);
    }

    private static Roots extractRetained(Prepared a, Prepared b) {
        if (originalRootsMatch(a,b))
            return new Roots(a.originalRoot(),b.originalRoot(),List.of(),a.predicateRules,b.predicateRules,true);
        if (a.original != null && b.original != null && !sameRoot(a,b)) {
            if (sameRoot(a.original,b))
                return new Roots(a.original,b,List.of(),a.predicateRules,b.predicateRules,true);
            if (sameRoot(a,b.original))
                return new Roots(a,b.original,List.of(),a.predicateRules,b.predicateRules,true);
        }
        return new Roots(a,b,List.of(),a.predicateRules,b.predicateRules,false);
    }

    // A checked whole-predicate step adds a second member to the root class.
    // Keep the earlier member: asymmetric extraction must not destroy an
    // equality already obtained by the relational and binder normalizer.
    static boolean originalRootsMatch(Prepared left, Prepared right) {
        if (left.original == null && right.original == null) return false;
        return sameRoot(left.originalRoot(),right.originalRoot()) && !sameRoot(left,right);
    }

    public static int distance(Prepared left, Prepared right) {
        if (originalRootsMatch(left,right)) {
            left = left.originalRoot();
            right = right.originalRoot();
        }
        return CanonicalDistance.distance(left.delegate, right.delegate);
    }

    public static CanonicalDistance.DistanceBreakdown distanceBreakdown(
            Prepared left,
            Prepared right) {
        if (originalRootsMatch(left,right)) {
            left = left.originalRoot();
            right = right.originalRoot();
        }
        return CanonicalDistance.evaluate(left.delegate, right.delegate);
    }

    public static List<String> edits(Multigraph left, Multigraph right) {
        var roots = prepareTogether(left,right);
        return edits(roots.left(), roots.right());
    }

    public static List<String> edits(Prepared left, Prepared right) {
        if (originalRootsMatch(left,right)) {
            left = left.originalRoot();
            right = right.originalRoot();
        }
        return CanonicalDistance.edits(left.delegate, right.delegate);
    }

    public static is.fivefivefive.CanDis.metric.NativeRepairTrace evaluateWithTrace(Prepared left,Prepared right) {
        if (originalRootsMatch(left,right)) {
            left = left.originalRoot();
            right = right.originalRoot();
        }
        return CanonicalDistance.evaluateWithTrace(left.delegate,right.delegate);
    }

    public static List<String> irTemporalFol(Multigraph graph) {
        return irTemporalFol(prepare(graph));
    }

    public static List<String> irTemporalFol(Prepared prepared) {
        return CanonicalDistance.irTemporalFol(prepared.delegate);
    }

    static List<String> certificationIrTemporalFol(Prepared prepared) {
        return CanonicalDistance.sourceIrTemporalFol(prepared.normalizedForms);
    }

    public static int canonicalFormSize(Multigraph graph) {
        return canonicalFormSize(prepare(graph));
    }

    public static int canonicalFormSize(Prepared prepared) {
        return CanonicalDistance.canonicalFormSize(prepared.delegate);
    }

    public static long eclassCount(Prepared prepared) {
        return prepared.delegate.eclassCount();
    }

    public static long enodeCount(Prepared prepared) {
        return prepared.delegate.enodeCount();
    }

    public static Prepared prepare(Multigraph graph) {
        return prepare(graph, SemanticProfile.alloyOverflowForbidding());
    }

    public static Prepared prepare(Multigraph graph, SemanticProfile semanticProfile) {
        if (graph instanceof PredicateGraph p && p.source != null && p.roots().size()>1) {
            var closure = component(p,null,semanticProfile);
            var selected = closure.best();
            var prepared = independent(selected,semanticProfile);
            // When exactly two roots were submitted, preserve the existing
            // relational equality even if only one template shortened a body.
            if (p.roots().size()==2 && selected==p && prepared.original!=null) {
                var other = p.roots().get(0)==p ? p.roots().get(1) : p.roots().get(0);
                if (closure.rules().isEmpty()) {
                    var sibling = independent(other,semanticProfile);
                    return p.roots().get(0)==p ? extractRetained(prepared,sibling).left()
                            : extractRetained(sibling,prepared).right();
                }
            }
            return prepared;
        }
        return independent(graph,semanticProfile);
    }

    /** Replay an original IR witness that names pre-extraction declarations
     * and paid edits. This is the retained member, before predicate rewrites. */
    public static Prepared prepareOriginal(Multigraph graph) {
        var profile = SemanticProfile.alloyOverflowForbidding();
        return prepare(IRAgent.originalRoot(graph,profile),profile,null);
    }

    /** Use only the selected source when comparing across independent modules
     * (e.g. reference retrieval). Still saturates the single root's templates. */
    public static Prepared prepareIndependent(Multigraph graph) {
        return independent(graph,SemanticProfile.alloyOverflowForbidding());
    }

    private static Prepared independent(Multigraph graph, SemanticProfile semanticProfile) {
        if (graph == null) {
            throw new IllegalArgumentException("Multigraph cannot be null");
        }
        SemanticProfile profile = java.util.Objects.requireNonNull(
                semanticProfile, "semanticProfile");
        IRAgent agent = new IRAgent(graph, profile);
        Prepared original = agent.predicateRules().isEmpty() ? null :
                prepare(IRAgent.originalRoot(graph,profile),profile,null);
        return prepare(agent,profile,original);
    }

    private static Prepared prepare(IRAgent agent, SemanticProfile profile, Prepared original) {
        agent.computeNormalForm();
        List<NormalForm> normalized = Collections.unmodifiableList(
                new ArrayList<>(agent.normalForms()));
        return new Prepared(CanonicalDistance.prepare(normalized), normalized, profile, original, agent.predicateRules());
    }

    /** Compatibility wrapper that keeps Alloy-specific code out of the core API. */
    public static final class Prepared {
        private final CanonicalDistance.Prepared delegate;
        private final List<NormalForm> normalizedForms;
        private final CallStats callStats;
        private final SemanticProfile semanticProfile;

        private final Prepared original;
        private final List<String> predicateRules;

        Prepared originalRoot() { return original == null ? this : original; }
        public List<String> predicateRules() { return predicateRules; }

        private Prepared(
                CanonicalDistance.Prepared delegate,
                List<NormalForm> normalizedForms,
                SemanticProfile semanticProfile, Prepared original, List<String> predicateRules) {
            this.original = original;
            this.predicateRules = predicateRules;
            this.delegate = delegate;
            this.normalizedForms = normalizedForms;
            this.callStats = countCalls(normalizedForms);
            this.semanticProfile = semanticProfile;
        }

        List<NormalForm> normalizedForms() {
            return normalizedForms;
        }

        CanonicalDistance.MultiplicityOrder multiplicityOrderWith(Prepared other) {
            return delegate.multiplicityOrderWith(other.delegate);
        }

        boolean hasMixedMultiplicityPrefix() { return delegate.hasMixedMultiplicityPrefix(); }

        public CallStats callStats() {
            return callStats;
        }

        public SemanticProfile semanticProfile() {
            return semanticProfile;
        }
    }

    public static final class CallStats {
        private final long occurrences;
        private final long containingCalls;

        private CallStats(long occurrences, long containingCalls) {
            this.occurrences = occurrences;
            this.containingCalls = containingCalls;
        }

        public long occurrences() {
            return occurrences;
        }

        public long containingCalls() {
            return containingCalls;
        }
    }

    private static CallStats countCalls(List<NormalForm> normalForms) {
        long occurrences = 0;
        long containingCalls = 0;
        Set<is.fivefivefive.CanDis.core.EGraphNode> seen =
                Collections.newSetFromMap(new IdentityHashMap<>());
        ArrayDeque<is.fivefivefive.CanDis.core.EGraphNode> pending = new ArrayDeque<>();
        for (NormalForm normalForm : normalForms) {
            if (normalForm.getMatrixEGraph() != null) {
                pending.add(normalForm.getMatrixEGraph());
            }
        }
        while (!pending.isEmpty()) {
            is.fivefivefive.CanDis.core.EGraphNode node = pending.removeFirst();
            if (!seen.add(node)) {
                continue;
            }
            if (node.getOpcode()
                    == is.fivefivefive.CanDis.core.EGraphNode.Opcode.CALL) {
                is.fivefivefive.CanDis.core.CallMetadata.require(node);
                occurrences++;
                if (containsCallDescendant(node)) {
                    containingCalls++;
                }
            }
            pending.addAll(node.getChildren());
        }
        return new CallStats(occurrences, containingCalls);
    }

    private static boolean containsCallDescendant(
            is.fivefivefive.CanDis.core.EGraphNode root) {
        Set<is.fivefivefive.CanDis.core.EGraphNode> seen =
                Collections.newSetFromMap(new IdentityHashMap<>());
        ArrayDeque<is.fivefivefive.CanDis.core.EGraphNode> pending = new ArrayDeque<>();
        pending.addAll(root.getChildren());
        while (!pending.isEmpty()) {
            is.fivefivefive.CanDis.core.EGraphNode node = pending.removeFirst();
            if (!seen.add(node)) {
                continue;
            }
            if (node.getOpcode()
                    == is.fivefivefive.CanDis.core.EGraphNode.Opcode.CALL) {
                return true;
            }
            pending.addAll(node.getChildren());
        }
        return false;
    }
}
