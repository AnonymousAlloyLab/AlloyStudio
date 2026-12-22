package is.fivefivefive.CanDis.core;

import is.fivefivefive.CanDis.WorkBudget;

import java.util.*;
import is.fivefivefive.CanDis.theory.*;

/** Closure of source-authenticated homogeneous-prefix transpositions. */
final class FastGroupedDeclarationOrbit {
    static final int MAX_BINDINGS=6;
    static final class Budget {
        private final long limit;
        private long used;
        Budget(){this(100_000);}
        Budget(long limit){if(limit<=0)throw new IllegalArgumentException("Positive orbit budget required");this.limit=limit;}
        void spend(){is.fivefivefive.CanDis.WorkBudget.charge(1);if(used>=limit)throw new is.fivefivefive.CanDis.metric.TraceResources.Exhausted("FAST_GROUPED_ORBIT_BUDGET");used++;}
    }
    private FastGroupedDeclarationOrbit() { }
    static int[] identity(int n){return java.util.stream.IntStream.range(0,n).toArray();}
    static boolean isIdentity(int[] p){for(int i=0;i<p.length;i++)if(p[i]!=i)return false;return true;}

    // Prefer transport supported by paid endpoints over an unrelated exchange.
    static boolean paidSupported(List<QuantiVar> order,Collection<String> paid,int[] p) {
        for(int i=0;i<p.length;i++)if(p[i]!=i
                && !paid.contains(order.get(i).getName())
                && !paid.contains(order.get(p[i]).getName()))return false;
        return true;
    }

    static List<int[]> orders(NormalForm source,NormalForm comparison,List<QuantiVar> order) {
        if(order.size()>MAX_BINDINGS
                || !FastPaidDeclarationAlignment.supportsPrefixScope(source)
                || !FastPaidDeclarationAlignment.supportsPrefixScope(comparison)) return List.of(identity(order.size()));
        return orders(source, comparison, order, List.of());
    }

    static List<int[]> fixedParameterPrefixOrders(NormalForm source, NormalForm comparison, List<QuantiVar> order) {
        if (order.size() > MAX_BINDINGS || source.getParams().isEmpty()
                || !FixedParameterContext.independentParameters(source) || !FixedParameterContext.independentParameters(comparison)
                || !source.matrixDeclarationsMatchSource() || !comparison.matrixDeclarationsMatchSource()
                || !FastPaidDeclarationAlignment.declaredReadsMatchSource(source, true)
                || !FastPaidDeclarationAlignment.declaredReadsMatchSource(comparison, true))
            return List.of(identity(order.size()));
        // Use the original checked prefix descriptor. Parameter ordinals are outside its permutation.
        return orders(source, comparison, order, Collections.nCopies(order.size(), 0));
    }

    static List<int[]> dependentOrders(NormalForm source, NormalForm comparison, List<QuantiVar> order, boolean projectedCarriers) {
        if (projectedCarriers && FastPaidDeclarationAlignment.hasMixedRun(source)
                && GuardedCarrierPermutation.projectsIssuedGuards(source, comparison)) {
            var projected = java.util.Collections.nCopies(order.size(), 0);
            return orders(source, comparison, order, projected);
        }
        var blocks = SourceDependencyScope.dependencyBlocks(source, order);
        if (blocks.isEmpty() || !blocks.equals(SourceDependencyScope.dependencyBlocks(comparison, order)))
            return List.of(identity(order.size()));
        return orders(source, comparison, order, blocks);
    }

    private static List<int[]> orders(NormalForm source, NormalForm comparison, List<QuantiVar> order, List<Integer> blocks) {
        var result=new ArrayList<int[]>();result.add(identity(order.size()));
        require(source.getCertificationMatrixEGraph()==comparison.getCertificationMatrixEGraph(),"Foreign grouped source ledger");
        var original=source.getMatrixQuantiVars();var current=comparison.getMatrixQuantiVars();
        require(original.size()==current.size()&&order.size()==original.size(),"Grouped occurrence coverage");
        var indices=new IdentityHashMap<QuantiVar,Integer>();
        for(int i=0;i<original.size();i++) {
            require(original.get(i)==current.get(i),"Foreign grouped comparison binding");
            require(indices.put(original.get(i),i)==null,"Repeated grouped source binding");
        }
        Set<QuantiVar> seen=Collections.newSetFromMap(new IdentityHashMap<>());
        for(var q:order)require(indices.containsKey(q)&&seen.add(q),"Foreign grouped order binding");
        var candidates=new ArrayList<int[]>();
        for(int i=0;i<order.size();i++)for(int j=i+1;j<order.size();j++)
            if ((blocks.isEmpty() || blocks.get(i).equals(blocks.get(j))) && sameBlock(order,i,j) && samePayload(order.get(i),order.get(j))) {
                var p=identity(order.size());p[i]=j;p[j]=i;candidates.add(p);
            }
        if(candidates.isEmpty())return List.copyOf(result);
        var evidence=!blocks.isEmpty() ? TheoryAlloyAdapter.prefixBinderPlan(source)
                : FastPrefixSource.checkedPlan(source,comparison);
        // supports() checks retained local owners against the original source.
        // This certified outer permutation transports references, not local slots.
        var descriptor=evidence.descriptor();
        for(var proof:descriptor.automorphisms().generatorCertificates())CertificateVerifier.verify(proof);
        var coordinates=evidence.sourceToCoordinate();var slots=new ArrayList<TypedSlot>();
        var payloads=new ArrayList<BinderCoordinateDescriptor>();
        for(var q:order) {
            var coordinate=descriptor.coordinates().get(coordinates.get(indices.get(q)));
            require(coordinate.quantifier().equals(q.getQuantifier().name())
                    &&coordinate.multiplicity().equals(q.getCardinality().name()),"Grouped source payload");
            if(!coordinate.dependencies().isEmpty())return List.copyOf(result);
            slots.add(coordinate.canonicalSlot());
            payloads.add(coordinate);
        }
        for(var p:candidates) {
            // Separate declaration paths are only a candidate. Actual source
            // domain/type/exchange-class evidence and the full certificate below
            // authorize the move; equal carrier text does not.
            boolean compatible=true;
            for(int i=0;i<p.length;i++)if(i!=p[i]) {
                var x=payloads.get(i);var y=payloads.get(p[i]);
                compatible &= x.type().equals(y.type())&&x.domain().equals(y.domain())
                        &&x.exchangeClass()==y.exchangeClass()&&x.quantifier().equals(y.quantifier())
                        &&x.multiplicity().equals(y.multiplicity())&&x.disjointnessClass()==y.disjointnessClass();
            }
            if(!compatible)continue;
            var mapping=new LinkedHashMap<TypedSlot,TypedSlot>();
            for(var slot:descriptor.boundContext())mapping.put(slot,slot);
            for(int i=0;i<p.length;i++)mapping.put(slots.get(i),slots.get(p[i]));
            var permutation=TypedPermutation.of(descriptor.boundContext(),mapping);
            if(!descriptor.hasCertifiedAutomorphisms()||!descriptor.automorphisms().contains(permutation))continue;
            CertificateVerifier.verify(descriptor.automorphisms().derivationFor(descriptor,permutation));
            result.add(p);
        }
        return closure(result);
    }

    // Composition preserves the checked owner, type, domain and exchange class.
    // Keep generators first so existing equal-cost witness order stays stable.
    private static List<int[]> closure(List<int[]> generators) {
        var result = new ArrayList<>(generators);
        var seen = new HashSet<List<Integer>>();
        for (var order : generators) seen.add(Arrays.stream(order).boxed().toList());
        for (int index = 0; index < result.size(); index++) for (var generator : generators) {
            WorkBudget.charge(1L + generator.length);
            var order = result.get(index);
            var composed = new int[order.length];
            for (int i = 0; i < order.length; i++) composed[i] = generator[order[i]];
            var key = Arrays.stream(composed).boxed().toList();
            if (!seen.contains(key)) {
                WorkBudget.allocate(1L + composed.length);
                seen.add(key);
                result.add(composed);
            }
        }
        return List.copyOf(result);
    }

    static void requireOrder(NormalForm source,NormalForm comparison,List<QuantiVar> order,int[] p,boolean projectedCarriers) {
        require(orders(source,comparison,order).stream().anyMatch(q->Arrays.equals(p,q))
                || dependentOrders(source,comparison,order,projectedCarriers).stream().anyMatch(q->Arrays.equals(p,q)),
                "Unadmitted grouped permutation");
    }
    static List<int[]> quotientSources(List<QuantiVar> a,List<QuantiVar> b,
            Map<String,String> links,Map<String,String> paid,List<int[]> left,List<int[]> right) {
        var ai=new HashMap<String,Integer>();var bi=new HashMap<String,Integer>();
        for(int i=0;i<a.size();i++)ai.put(a.get(i).getName(),i);
        for(int i=0;i<b.size();i++)bi.put(b.get(i).getName(),i);
        var pairs=new HashMap<Integer,Integer>();var charged=new HashSet<Integer>();
        for(var e:links.entrySet())pairs.put(ai.get(e.getKey()),bi.get(e.getValue()));
        for(var name:paid.keySet())charged.add(ai.get(name));
        boolean[] fixed=is.fivefivefive.CanDis.metric.DeclarationOrbitQuotient.fixedSources(
                a.size(),b.size(),pairs,charged,(i,j)->hasSwap(left,i,j),(i,j)->hasSwap(right,i,j));
        return left.stream().filter(p->{for(int i=0;i<p.length;i++)if(fixed[i]&&p[i]!=i)return false;return true;}).toList();
    }
    record PairedOrder(int[] source, int[] target) {}

    /** The edit DP can sort by type. Visit survivors in original occurrence order, trying
     * identity first, then increasing original indices. Keep every admitted permutation. */
    static List<PairedOrder> pairedOrders(List<QuantiVar> source, List<QuantiVar> target,
            List<QuantiVar> sourceOccurrences, List<QuantiVar> targetOccurrences,
            Map<String, String> links, List<int[]> left, List<int[]> right, Budget budget) {
        var pairs = new ArrayList<PairedOrder>();
        for (int[] p : left) for (int[] q : right) {
            budget.spend();
            WorkBudget.allocate(1);
            pairs.add(new PairedOrder(p, q));
        }
        if (pairs.size() < 2) return pairs;
        var targetPositions = new HashMap<String, Integer>();
        for (int j = 0; j < target.size(); j++) targetPositions.put(target.get(j).getName(), j);
        int[] positions = new int[source.size()];
        Arrays.fill(positions, -1);
        for (int i = 0; i < source.size(); i++) {
            String name = links.get(source.get(i).getName());
            if (name != null) positions[i] = targetPositions.get(name);
        }
        var sourceOrder = new CoordinateOrder(source, sourceOccurrences);
        var targetOrder = new CoordinateOrder(target, targetOccurrences);
        pairs.sort((a, b) -> {
            WorkBudget.charge(1L + source.size() + target.size());
            for (int i : sourceOrder.canonicalAtOriginal) {
                int j = positions[i];
                if (j < 0) continue;
                int order = sourceOrder.comparePosition(a.source(), b.source(), i);
                if (order == 0) order = targetOrder.comparePosition(a.target(), b.target(), j);
                if (order != 0) return order;
            }
            int order = sourceOrder.compareCompletion(a.source(), b.source());
            return order == 0 ? targetOrder.compareCompletion(a.target(), b.target()) : order;
        });
        return pairs;
    }

    private static final class CoordinateOrder {
        private final int[] originalAtCanonical;
        private final int[] canonicalAtOriginal;

        CoordinateOrder(List<QuantiVar> canonical, List<QuantiVar> original) {
            require(canonical.size() == original.size(), "Declaration occurrence count");
            var ordinal = new IdentityHashMap<QuantiVar,Integer>();
            for (int i = 0; i < original.size(); i++)
                require(ordinal.put(original.get(i), i) == null, "Duplicate original occurrence");
            originalAtCanonical = new int[canonical.size()];
            canonicalAtOriginal = new int[canonical.size()];
            for (int i = 0; i < canonical.size(); i++) {
                var slot = ordinal.remove(canonical.get(i));
                require(slot != null, "Foreign or duplicate canonical occurrence");
                originalAtCanonical[i] = slot;
                canonicalAtOriginal[slot] = i;
            }
        }

        int comparePosition(int[] a, int[] b, int i) {
            return Integer.compare(a[i] == i ? -1 : originalAtCanonical[a[i]],
                    b[i] == i ? -1 : originalAtCanonical[b[i]]);
        }

        int compareCompletion(int[] a, int[] b) {
            for (int i : canonicalAtOriginal)
                if ((a[i] == i) != (b[i] == i)) return a[i] == i ? -1 : 1;
            for (int i : canonicalAtOriginal) {
                int order = Integer.compare(originalAtCanonical[a[i]], originalAtCanonical[b[i]]);
                if (order != 0) return order;
            }
            return 0;
        }
    }

    private static boolean hasSwap(List<int[]> orders,int a,int b) {
        for(var p:orders) {
            boolean same=true;
            for(int i=0;i<p.length;i++)same &= p[i]==(i==a?b:i==b?a:i);
            if(same)return true;
        }
        return false;
    }
    static Map<String,String> transport(List<QuantiVar> a,List<QuantiVar> b,Map<String,String> paid,int[] p,int[] q) {
        var left=names(a,p);var right=names(b,q);var result=new LinkedHashMap<String,String>();
        for(var e:paid.entrySet()) {
            String x=left.get(e.getKey()),y=right.get(e.getValue());
            require(x!=null&&y!=null&&!result.containsKey(x)&&!result.containsValue(y),"Grouped paid link coverage/injectivity");
            result.put(x,y);
        }
        return Map.copyOf(result);
    }
    private static Map<String,String> names(List<QuantiVar> qs,int[] p) {
        require(p.length==qs.size(),"Grouped permutation size");var result=new HashMap<String,String>();var seen=new HashSet<Integer>();
        for(int i=0;i<p.length;i++) {
            require(p[i]>=0&&p[i]<p.length&&seen.add(p[i]),"Grouped permutation bijection");
            require(result.put(qs.get(i).getName(),qs.get(p[i]).getName())==null,"Duplicate grouped name");
        }
        return result;
    }
    private static boolean samePayload(QuantiVar a,QuantiVar b) {
        return a.getCardinality()==QuantiVar.Cardinality.ONE && b.getCardinality()==QuantiVar.Cardinality.ONE
                &&a.getQuantifier()==b.getQuantifier()&&Objects.equals(a.getTypeName(),b.getTypeName())
                &&a.getDisjointnessClass()==b.getDisjointnessClass()
                &&(a.getDisjointnessClass()==0||a.getBindingPath().equals(b.getBindingPath()));
    }
    private static boolean sameBlock(List<QuantiVar> order,int i,int j) {
        var kind=order.get(i).getQuantifier();
        if(kind!=QuantiVar.Quantifier.ALL&&kind!=QuantiVar.Quantifier.SOME)return false;
        for(int k=i+1;k<=j;k++)if(order.get(k).getQuantifier()!=kind)return false;
        return true;
    }
    private static void require(boolean b,String why){if(!b)throw new IllegalArgumentException(why);}
}
