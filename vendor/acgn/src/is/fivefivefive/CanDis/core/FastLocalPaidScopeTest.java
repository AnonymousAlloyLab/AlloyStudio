package is.fivefivefive.CanDis.core;

import java.nio.file.*;
import java.util.*;
import java.util.function.Consumer;
import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompUtil;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import is.fivefivefive.CanDis.ir.IRAgent;
import parser.ast.nodes.ModelUnit;

/** Actual source lineage, lexical ownership and immutable local seeds. */
public final class FastLocalPaidScopeTest {
    private static final Path REPO = Path.of(System.getProperty("acgn.test.repoRoot", "."));
    private static int checks;
    private static void check(boolean value,String why) { checks++; if(!value) throw new AssertionError(why); }
    private static void reject(Runnable action,String why) {
        checks++; try { action.run(); } catch(IllegalArgumentException | IllegalStateException expected) { return; }
        throw new AssertionError(why);
    }
    private static List<NormalForm> prepare(edu.mit.csail.sdg.parser.CompModule m,String name) {
        var v=new MASGVisitor(new GlobalVariables(),Set.of(name),m);v.visit(new ModelUnit(null,m),null);
        var a=IRAgent.originalRoot(v.getForest().get(v.getForestId(name)),
                is.fivefivefive.CanDis.theory.SemanticProfile.alloyOverflowForbidding());a.computeNormalForm();
        var result=List.copyOf(a.normalForms());result.forEach(NormalForm::freezeForCertification);return result;
    }
    private static void field(Object target,String name,Object value) {
        try { var f=target.getClass().getDeclaredField(name); f.setAccessible(true);f.set(target,value); }
        catch(ReflectiveOperationException e) { throw new AssertionError(e); }
    }
    private static List<EGraphNode> nodes(EGraphNode root) {
        var out=new ArrayList<EGraphNode>(); out.add(root);
        for(var c:root.getChildren()) out.addAll(nodes(c));return out;
    }
    private static EGraphNode binder(NormalForm form) {
        return nodes(form.getMatrixEGraph()).stream().filter(n->n.getOpcode()==EGraphNode.Opcode.EXISTS).findFirst().orElseThrow();
    }
    private static void corrupt(List<NormalForm> original,Consumer<NormalForm> change,String why) {
        var copy=NormalForm.fastComparisonViews(original);change.accept(copy.get(0));
        boolean accepted;
        try { accepted=FastPaidDeclarationAlignment.supports(copy); }
        catch(IllegalArgumentException | IllegalStateException expected) { accepted=false; }
        check(!accepted,why);
    }
    private static EGraphNode domain(NormalForm form) {
        return binder(form).getChildren().get(0).getChildren().get(0);
    }
    private static List<EGraphNode.EClassRef> invocationPath(EGraphNode root,EGraphNode target) {
        if(root==target)return new ArrayList<>();
        for(var edge:root.getChildClasses()) {
            var rest=invocationPath(edge.getEClass().getRepresentative(),target);
            if(rest!=null){rest.add(0,edge);return rest;}
        }
        return null;
    }
    private static void refreshAncestors(EGraphNode root,EGraphNode target) {
        var path=Objects.requireNonNull(invocationPath(root,target));
        for(int i=path.size()-1;i>=0;i--) {
            var edge=path.get(i);field(edge.getEClass(),"slotsDirty",true);
            var map=new LinkedHashMap<String,String>();
            for(var slot:edge.getEClass().getSlots())map.put(slot,edge.getSlotMap().getOrDefault(slot,slot));
            field(edge,"slotMap",edge.getEClass().invoke(map).getSlotMap());
        }
        field(root.getEClass(),"slotsDirty",true);
    }
    private static void retainedDisjointGroup(edu.mit.csail.sdg.parser.CompModule module) throws Exception {
        var source = prepare(module, "disjoint");
        var original = source.get(0);
        var comparison = NormalForm.fastComparisonViews(source);
        var owner = binder(original);
        var decl = owner.getChildren().get(0);
        check(owner.getOpcode() == EGraphNode.Opcode.EXISTS && decl.getOpcode() == EGraphNode.Opcode.DISJ
                && decl.getChildren().size() == 3, "Original existential owns one disjoint pair");
        // Normalization also retains inactive seeds. Resolve the two declared occurrences by their actual slots.
        var locals = new ArrayList<QuantiVar>();
        for (var slot : decl.getChildren().subList(1, 3)) {
            var binding = original.getLocalQuantiVars().stream().filter(q -> q.getName().equals(slot.getAlphaName()))
                    .findFirst().orElseThrow();
            locals.add(binding);
        }
        check(locals.get(0) != locals.get(1) && original.getMatrixQuantiVars().stream()
                .noneMatch(q -> q == locals.get(0) || q == locals.get(1)), "Local slots remain outside the paid prefix");
        int group = locals.get(0).getDisjointnessClass();
        check(group > 0 && locals.get(1).getDisjointnessClass() == group, "One positive original disjoint class");
        var issued = original.originalDeclarationTransport(decl);
        check(issued != null && issued.frames().size() == locals.size(), "Retained declaration has its original slot frames");
        for (int i = 0; i < locals.size(); i++) {
            var q = locals.get(i);
            var frame = issued.frames().get(i);
            check(original.ownsDeclarationFrame(frame) && frame.variable() == q && frame.tupleSlot() == i
                    && original.matchesOriginalDeclarationDomain(frame, decl),
                    "Each slot belongs to this declaration owner and its original domain");
            check(q.getQuantifier() == QuantiVar.Quantifier.SOME && q.getCardinality() == QuantiVar.Cardinality.ONE
                    && q.getName().equals(decl.getChildren().get(i + 1).getAlphaName())
                    && q.getBindingPath().equals(locals.get(0).getBindingPath()),
                    "The original disjoint declaration contains each ordered local slot");
        }
        check(FastLocalPaidScope.checkedOwnerCount(original) == 1
                && FastLocalPaidScope.checkedOwnerCount(comparison.get(0)) == 1
                && FastPaidDeclarationAlignment.supports(source) && FastPaidDeclarationAlignment.supports(comparison),
                "One source-authenticated disjoint owner authorizes outer paid alignment");
        corrupt(source, f -> field(binder(f).getChildren().get(0), "opcode", EGraphNode.Opcode.GENERICRELDECL),
                "The comparison cannot erase the local disjoint guard");
        corrupt(source, f -> {
            var slots = binder(f).getChildren().get(0).getChildren();
            field(slots.get(2), "sourceOccurrenceLineage", slots.get(1).getSourceOccurrenceLineage());
        }, "A same-typed sibling cannot stand in for the second disjoint declaration occurrence");
        try {
            field(locals.get(1), "disjointnessClass", group + 1);
            check(!FastPaidDeclarationAlignment.supports(source), "Mixed disjoint groups rejected");
            field(locals.get(1), "disjointnessClass", 0);
            check(!FastPaidDeclarationAlignment.supports(comparison), "A zeroed group member is rejected");
        } finally {
            field(locals.get(1), "disjointnessClass", group);
        }
        check(FastPaidDeclarationAlignment.supports(source), "Original disjoint authority restored");

        var options = new edu.mit.csail.sdg.translator.A4Options();
        options.solver = kodkod.engine.satlab.SATFactory.get("sat4j");
        var counterexample = edu.mit.csail.sdg.translator.TranslateAlloyToKodkod.execute_command(
                A4Reporter.NOP, module.getAllReachableSigs(), module.getAllCommands().get(0), options);
        check(counterexample.satisfiable(), "With one T the ordinary tuple may reuse it and the disjoint tuple cannot");
    }

    private static void retainedInvocationMaps() throws Exception {
        byte[] bytes=Files.readAllBytes(REPO.resolve("docs/distance-parity-20261107/retained-domain-maps.als"));
        check(HexFormat.of().formatHex(java.security.MessageDigest.getInstance("SHA-256").digest(bytes))
                .equals("fc175f27271e72d12ef8c0dcf2715b0807da318628e40a78b74686f53ba761a1"),"shared Lean map witness source");
        var module=CompUtil.parseEverything_fromString(A4Reporter.NOP,new String(bytes,java.nio.charset.StandardCharsets.UTF_8));
        var source=prepare(module,"retained");var target=prepare(module,"reference");
        for(String kind:List.of("identity","equivalent-renaming","changed-owned-slot","missing-live-slot","obsolete-slot","foreign-local-alias")) {
            var compared=NormalForm.fastComparisonViews(source);var form=compared.get(0);
            var selected=domain(form);var call=selected.getChildren().get(0);var edge=selected.getChildClasses().get(0);
            var before=new ArrayList<>(nodes(form.getMatrixEGraph()));
            if(kind.equals("equivalent-renaming")) {
                var old=new LinkedHashMap<>(edge.getSlotMap());
                for(var child:call.getChildClasses()) {
                    var map=new LinkedHashMap<String,String>();child.getSlotMap().forEach((k,v)->map.put(k,"middle:"+v));
                    field(child,"slotMap",Map.copyOf(map));
                }
                field(call.getEClass(),"slotsDirty",true);
                var inverse=new LinkedHashMap<String,String>();old.forEach((k,v)->inverse.put("middle:"+k,v));
                field(edge,"slotMap",call.getEClass().invoke(inverse).getSlotMap());
            } else if(kind.equals("changed-owned-slot")) {
                var map=new LinkedHashMap<>(edge.getSlotMap());check(map.size()==1,"single exposed CALL domain slot");
                var q=form.getMatrixQuantiVars().stream().filter(x->map.containsValue(x.getName())).findFirst().orElseThrow();
                var other=form.getMatrixQuantiVars().stream().filter(x->x!=q&&x.getExactAlloyType().sameOccurrenceEvidenceAs(q.getExactAlloyType())).findFirst().orElseThrow();
                map.replaceAll((k,v)->other.getName());field(edge,"slotMap",call.getEClass().invoke(map).getSlotMap());
                refreshAncestors(form.getMatrixEGraph(),call);
            } else if(kind.equals("missing-live-slot"))field(edge,"slotMap",Map.of());
            else if(kind.equals("obsolete-slot")) {
                var map=new LinkedHashMap<>(edge.getSlotMap());map.put("obsolete","unused");field(edge,"slotMap",Map.copyOf(map));
            } else if(kind.equals("foreign-local-alias")) {
                var local=nodes(binder(form).getChildren().get(1)).stream()
                    .filter(n->n.getOpcode()==EGraphNode.Opcode.VARIABLE&&n.getAlphaName().startsWith("@fast-local:")).findFirst().orElseThrow();
                var refs=invocationPath(form.getMatrixEGraph(),local);var incoming=refs.get(refs.size()-1);
                var map=new LinkedHashMap<>(incoming.getSlotMap());map.replaceAll((k,v)->"foreign-local");field(incoming,"slotMap",Map.copyOf(map));
                refreshAncestors(form.getMatrixEGraph(),local);
            }
            check(before.equals(nodes(form.getMatrixEGraph())),kind+" preserves all representative objects");
            boolean valid=Set.of("identity","equivalent-renaming","obsolete-slot").contains(kind);
            check(FastPaidDeclarationAlignment.supportsPair(compared,target)==valid,kind+" forward paid admission");
            check(FastPaidDeclarationAlignment.supportsPair(target,compared)==valid,kind+" reverse paid admission");
        }
        check(FastPaidDeclarationAlignment.supportsPair(source,target),"original map authority unchanged");
    }

    private static void siblingOwnerNames() throws Exception {
        byte[] bytes=Files.readAllBytes(REPO.resolve("classified-data/lts/both/4z8ZaMtoPgQmEBZrD_inv7.als"));
        check(HexFormat.of().formatHex(java.security.MessageDigest.getInstance("SHA-256").digest(bytes))
                .equals("56db843ecbc8042d5f61db6f31287f3d1ae483a5ab2076fd10ee8783e86a1cce"),"event248 source bound to Lean witness");
        var module=CompUtil.parseEverything_fromString(A4Reporter.NOP,new String(bytes,java.nio.charset.StandardCharsets.UTF_8));
        var endpoints=new ArrayList<List<NormalForm>>();
        for(String predicate:List.of("inv7","inv7c")) {
            var originals=prepare(module,predicate);endpoints.add(originals);
            var source=originals.get(0);var view=NormalForm.fastComparisonViews(originals).get(0);
            int owners=predicate.equals("inv7")?2:4;
            check(FastLocalPaidScope.checkedOwnerCount(source)==owners,"original lexical owner census "+predicate);
            check(FastLocalPaidScope.checkedOwnerCount(view)==owners,"comparison lexical owner census "+predicate);

            var names=new HashMap<String,QuantiVar>();
            for(var q:source.getMatrixQuantiVars())names.put(q.getName(),q);
            for(var q:source.getLocalQuantiVars())names.put(q.getName(),q);
            var variables=new HashMap<Long,QuantiVar>();
            for(var n:nodes(source.getCertificationMatrixEGraph()))if(n.getOpcode()==EGraphNode.Opcode.VARIABLE) {
                var q=names.get(n.getAlphaName());check(q!=null,"source-issued variable binding");
                var previous=variables.putIfAbsent(n.getSourceOccurrenceLineage(),q);
                check(previous==null||previous==q,"original occurrence has one binding identity");
            }
            var globalNames=new HashMap<String,QuantiVar>();boolean oldRejects=false;
            for(var n:nodes(view.getMatrixEGraph()))if(n.getOpcode()==EGraphNode.Opcode.VARIABLE) {
                var q=variables.get(n.getSourceOccurrenceLineage());check(q!=null,"comparison retains original occurrence");
                var previous=globalNames.putIfAbsent(n.getAlphaName(),q);
                if(previous!=null&&previous!=q)oldRejects=true;
            }
            check(oldRejects==predicate.equals("inv7c"),"exact old global-name collision branch "+predicate);

            for(String kind:List.of("wrong-same-type-slot","foreign-local-name","sibling-occurrence")) {
                var changed=NormalForm.fastComparisonViews(originals).get(0);
                var owner=nodes(changed.getMatrixEGraph()).stream()
                        .filter(n->n.getOpcode()==EGraphNode.Opcode.COMPREHENSION).findFirst().orElseThrow();
                var declaration=owner.getChildren().get(0);
                var first=declaration.getChildren().get(1);var second=declaration.getChildren().get(2);
                check(first.getExactAlloyType().equals(second.getExactAlloyType()),"negative swaps same-type slots");
                var use=nodes(owner.getChildren().get(owner.getChildren().size()-1)).stream()
                        .filter(n->n.getOpcode()==EGraphNode.Opcode.VARIABLE&&n.getAlphaName().equals(first.getAlphaName()))
                        .findFirst().orElseThrow();
                if(kind.equals("sibling-occurrence"))field(use,"sourceOccurrenceLineage",second.getSourceOccurrenceLineage());
                else {
                    var route=Objects.requireNonNull(invocationPath(changed.getMatrixEGraph(),use));
                    var edge=route.get(route.size()-1);var map=new LinkedHashMap<>(edge.getSlotMap());
                    map.replaceAll((k,v)->kind.equals("wrong-same-type-slot")?second.getAlphaName():"foreign-local");
                    field(edge,"slotMap",Map.copyOf(map));refreshAncestors(changed.getMatrixEGraph(),use);
                }
                check(FastLocalPaidScope.checkedOwnerCount(changed)==0,"reject actual invocation corruption "+predicate+" "+kind);
                check(!FastPaidDeclarationAlignment.supportsSupplementalPair(List.of(changed),List.of(view))
                        && !FastPaidDeclarationAlignment.supportsSupplementalPair(List.of(view),List.of(changed)),
                        "supplemental admission rejects either corrupt endpoint "+predicate+" "+kind);
            }
            check(FastLocalPaidScope.checkedOwnerCount(view)==owners,"negative copies preserve original authority");
        }
        check(FastPaidDeclarationAlignment.supportsSupplementalPair(endpoints.get(0),endpoints.get(1))
                && FastPaidDeclarationAlignment.supportsSupplementalPair(endpoints.get(1),endpoints.get(0)),
                "both retained-local endpoints admit supplemental paid paths in both directions");
        System.out.println("LEXICAL_EVENT248 owners=2,4 forwardPaid="
                +FastPaidDeclarationAlignment.supportsPair(endpoints.get(0),endpoints.get(1))
                +" reversePaid="+FastPaidDeclarationAlignment.supportsPair(endpoints.get(1),endpoints.get(0))
                +"; owner admission only, no selected-path acceptance claimed");
    }
    private static void retainedCallDomain() throws Exception {
        byte[] bytes=Files.readAllBytes(REPO.resolve("classified-data/productionLine_v1/over/qigwXZtriNfcmSNkQ_inv4.als"));
        check(HexFormat.of().formatHex(java.security.MessageDigest.getInstance("SHA-256").digest(bytes))
                .equals("25767bf1348b465e7fe4765f16acc3457db759331e418c5d40ecc76c1788a677"),"Lean witness source hash");
        var module=CompUtil.parseEverything_fromString(A4Reporter.NOP,new String(bytes,java.nio.charset.StandardCharsets.UTF_8));
        var source=prepare(module,"inv4");var target=prepare(module,"inv4c");
        check(FastPaidDeclarationAlignment.supportsPair(source,target),"retained CALL domain admits paid candidate");
        check(FastPaidDeclarationAlignment.supportsPair(target,source),"reverse retained CALL domain admission");
        check(FastPaidDeclarationAlignment.supportsPair(NormalForm.fastComparisonViews(source),NormalForm.fastComparisonViews(target)),
                "independent comparison domains admit paid candidate");
        check(FastPaidDeclarationAlignment.supportsPair(NormalForm.fastComparisonViews(target),NormalForm.fastComparisonViews(source)),
                "reverse independent comparison admission");
        check(domain(source.get(0)).getChildren().get(0).getOpcode()==EGraphNode.Opcode.CALL,"old GLOBAL/MINUS opcode gate rejects this source shape");
        corrupt(source,f->field(domain(f).getChildren().get(0),"callSourceAnchor",new Object()),"same-metadata foreign CALL anchor");
        corrupt(source,f->field(domain(f).getChildren().get(0),"callOccurrenceId",-1L),"foreign CALL occurrence");
        corrupt(source,f->field(domain(f),"exactAlloyType",null),"missing domain wrapper type");
        corrupt(source,f->field(domain(f).getChildren().get(0),"exactAlloyType",null),"missing domain expression type");
        corrupt(source,f->field(domain(f),"sourceOccurrenceLineage",-1L),"foreign retained domain occurrence");
        corrupt(source,f->field(binder(f),"sourceOccurrenceLineage",-1L),"foreign retained owner");
        corrupt(source,f->field(binder(f),"opcode",EGraphNode.Opcode.FORALL),"changed retained quantifier");
        corrupt(source,f->field(domain(f).getChildren().get(0).getChildren().get(0),"maxArity",1),"changed JOIN head arity");
        corrupt(source,f->{
            var variable=nodes(domain(f)).stream().filter(n->n.getOpcode()==EGraphNode.Opcode.VARIABLE).findFirst().orElseThrow();
            field(variable,"alphaName","foreign-sibling-slot");
        },"otherwise typed dependency outside enclosing scope");
        corrupt(source,f->{
            var variable=nodes(domain(f)).stream().filter(n->n.getOpcode()==EGraphNode.Opcode.VARIABLE).findFirst().orElseThrow();
            field(variable,"alphaName",binder(f).getChildren().get(0).getChildren().get(1).getAlphaName());
        },"domain cannot capture its newly introduced slot");
        check(FastPaidDeclarationAlignment.supportsPair(source,target),"source and prior candidate authority remain unchanged");
    }

    // Repeat an already-issued conjunct, including its actual invocation map. AND is idempotent.
    // The real source now distributes the membership before issuing its two separate comprehensions.
    private static EGraphNode repeatConjunct(EGraphNode root, long owner) {
        var children = new ArrayList<>(root.getChildren());
        for (int i = 0; i < children.size(); i++) {
            var child = children.get(i);
            if (nodes(child).stream().noneMatch(n -> n.getSourceOccurrenceLineage() == owner)) continue;
            if (root.getOpcode() == EGraphNode.Opcode.AND) {
                var indices = new ArrayList<Integer>();
                for (int j = 0; j < children.size(); j++) indices.add(j);
                indices.add(i);
                children.add(EGraphNode.comparisonRenameSubtree(child, Map.of(), new int[]{4096}));
                return EGraphNode.comparisonWithChildren(root, children, indices);
            }
            children.set(i, repeatConjunct(child, owner));
            return EGraphNode.comparisonWithChildren(root, children);
        }
        throw new AssertionError("No enclosing source conjunction for the repeated comprehension");
    }

    private static NormalForm revisit(List<NormalForm> source, long owner) {
        var form = NormalForm.fastComparisonViews(source).get(0);
        field(form, "certificationMatrixEGraphRoot", repeatConjunct(form.getCertificationMatrixEGraph(), owner));
        field(form, "matrixEGraphRoot", repeatConjunct(form.getMatrixEGraph(), owner));
        return form;
    }

    private static void repeatedSourceOwners() throws Exception {
        var source = REPO.resolve("classified-data/lts/both/hFtGTLM2gs79Rewif_inv4.als");
        var bytes = Files.readAllBytes(source);
        check(HexFormat.of().formatHex(java.security.MessageDigest.getInstance("SHA-256").digest(bytes))
                .equals("f4718370b6661156be755ecab3317b7d7d6f04d465a13d21566f9d679a6599fd"), "revisit Lean source binding");
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, new String(bytes, java.nio.charset.StandardCharsets.UTF_8));
        var originals = prepare(module, "inv4");
        for (var forms : List.of(originals, prepare(module, "inv4c"))) {
            int expected = forms == originals ? 4 : 2;
            var view = NormalForm.fastComparisonViews(forms).get(0);
            check(FastLocalPaidScope.checkedOwnerCount(forms.get(0)) == expected
                    && FastLocalPaidScope.checkedOwnerCount(view) == expected, "Original and selected lexical owner census");
        }
        var owners = nodes(originals.get(0).getCertificationMatrixEGraph()).stream()
                .filter(n -> n.getOpcode() == EGraphNode.Opcode.COMPREHENSION).toList();
        check(owners.size() == 2 && owners.get(0).getSourceOccurrenceLineage() != owners.get(1).getSourceOccurrenceLineage(),
                "Separate memberships have separately issued comprehension owners");
        long lineage = owners.get(0).getSourceOccurrenceLineage();
        var intact = revisit(originals, lineage);
        for (var root : List.of(intact.getCertificationMatrixEGraph(), intact.getMatrixEGraph())) {
            var repeated = nodes(root).stream().filter(n -> n.getSourceOccurrenceLineage() == lineage).toList();
            check(repeated.size() == 2 && repeated.get(0) != repeated.get(1), "Distinct invocations of one issued owner");
        }
        check(FastLocalPaidScope.checkedOwnerCount(intact) == 4, "A valid revisit retains the original four owners");
        for (String kind : List.of("owner", "declaration", "variable", "domain", "kind", "body-read")) {
            var form = revisit(originals, lineage);
            var repeated = nodes(form.getMatrixEGraph()).stream().filter(n -> n.getSourceOccurrenceLineage() == lineage).toList();
            check(repeated.size() == 2, "Two selected invocations retained");
            var owner = repeated.get(1);
            var decl = owner.getChildren().get(0);
            if (kind.equals("owner")) field(owner, "sourceOccurrenceLineage", -1L);
            if (kind.equals("declaration")) field(decl, "sourceOccurrenceLineage", -1L);
            if (kind.equals("variable")) field(decl.getChildren().get(1), "sourceOccurrenceLineage", -1L);
            if (kind.equals("domain")) field(decl.getChildren().get(0), "sourceOccurrenceLineage", -1L);
            if (kind.equals("kind")) field(owner, "opcode", EGraphNode.Opcode.EXISTS);
            if (kind.equals("body-read")) {
                var read = nodes(owner.getChildren().get(owner.getChildren().size() - 1)).stream()
                        .filter(n -> n.getOpcode() == EGraphNode.Opcode.VARIABLE).findFirst().orElseThrow();
                field(read, "sourceOccurrenceLineage", -1L);
            }
            check(FastLocalPaidScope.checkedOwnerCount(form) == 0, "Reject corrupt repeated invocation " + kind);
        }
        check(FastLocalPaidScope.checkedOwnerCount(originals.get(0)) == 4, "Repeat controls preserve original source");
    }
    private static void normalizedOwnerSupport() throws Exception {
        var bytes=Files.readAllBytes(REPO.resolve("classified-data/coursesOld/both/yb4W6xJnxQXeQTxgY_inv14.als"));
        check(HexFormat.of().formatHex(java.security.MessageDigest.getInstance("SHA-256").digest(bytes))
                .equals("2ea808111dbae11c034cc548698973ea26bbba8b31161338f253b779c6d0f77f"),"selected support Lean source binding");
        var module=CompUtil.parseEverything_fromString(A4Reporter.NOP,new String(bytes,java.nio.charset.StandardCharsets.UTF_8));
        var originals=prepare(module,"inv14");var view=NormalForm.fastComparisonViews(originals).get(0);
        long issuedSlots=nodes(originals.get(0).getCertificationMatrixEGraph()).stream()
                .filter(n->n.getOpcode()==EGraphNode.Opcode.GENERICRELDECL)
                .mapToInt(n->n.getChildren().size()-1).sum();
        check(issuedSlots==4,"four source-walk declaration slots, independent of inactive seeds");
        check(FastLocalPaidScope.checkedOwnerCount(view)==2,"two exact live owners after SET normalization");
        for(String kind:List.of("owner","domain","dropped-binding","type","variable")) {
            var f=NormalForm.fastComparisonViews(originals).get(0);var owner=binder(f);var decl=owner.getChildren().get(0);
            if(kind.equals("owner"))field(owner,"sourceOccurrenceLineage",-1L);
            if(kind.equals("domain"))field(decl.getChildren().get(0),"sourceOccurrenceLineage",-1L);
            if(kind.equals("variable"))field(decl.getChildren().get(1),"sourceOccurrenceLineage",-1L);
            if(kind.equals("type"))field(decl.getChildren().get(1),"exactAlloyType",null);
            if(kind.equals("dropped-binding")) {
                var read=nodes(owner.getChildren().get(owner.getChildren().size()-1)).stream()
                        .filter(n->n.getOpcode()==EGraphNode.Opcode.VARIABLE).findFirst().orElseThrow();
                field(read,"alphaName","_l8");
            }
            check(FastLocalPaidScope.checkedOwnerCount(f)==0,"selected support rejects "+kind);
        }
        check(FastLocalPaidScope.checkedOwnerCount(view)==2,"support corruption leaves original selected graph intact");
    }
    public static void main(String[] args) throws Exception {
        String text=Files.readString(REPO.resolve("classified-data/classroom_fol/both/7TYSDPnXqtud3bjku_inv12.als"));
        var module=CompUtil.parseEverything_fromString(A4Reporter.NOP,text);
        var source=prepare(module,"inv12"); var target=prepare(module,"inv12c");
        check(FastPaidDeclarationAlignment.supportsPair(source,target),"actual source supports outer paid path");
        check(FastPaidDeclarationAlignment.supportsPair(target,source),"reverse source supports outer paid path");
        check(FastPaidDeclarationAlignment.supportsPair(NormalForm.fastComparisonViews(source),NormalForm.fastComparisonViews(target)),
                "metric local coordinate transfer licensed by exact source occurrence");
        check(!FastPaidDeclarationAlignment.supportsPair(source,source),"local/local alignment remains outside new slice");
        for(var q:source.get(0).getLocalQuantiVars()) {
            check(q.isFrozenForCertification(),"all local seeds frozen, including inactive seed");
            reject(()->q.setBindingPath("foreign"),"local owner immutable");
            reject(()->q.setCardinality(QuantiVar.Cardinality.SET),"local multiplicity immutable");
            reject(()->q.setQuantifier(QuantiVar.Quantifier.ALL),"local quantifier immutable");
        }
        corrupt(source,f->field(binder(f),"sourceOccurrenceLineage",-1L),"foreign local owner lineage");
        corrupt(source,f->field(binder(f).getChildren().get(0),"sourceOccurrenceLineage",-1L),"foreign declaration lineage");
        corrupt(source,f->field(binder(f).getChildren().get(0).getChildren().get(1),"sourceOccurrenceLineage",-1L),"foreign declaration variable lineage");
        corrupt(source,f->field(binder(f).getChildren().get(0).getChildren().get(0),"sourceOccurrenceLineage",-1L),"foreign domain lineage");
        corrupt(source,f->field(binder(f).getChildren().get(0).getChildren().get(0).getChildren().get(0),"semanticIdentity","alloy/signature/Student"),"same carrier different domain");
        corrupt(source,f->field(binder(f),"opcode",EGraphNode.Opcode.FORALL),"unsupported local quantifier");
        corrupt(source,f->field(binder(f).getChildren().get(0).getChildren().get(0),"opcode",EGraphNode.Opcode.SETOF),"unsupported local multiplicity");
        corrupt(source,f->field(binder(f).getChildren().get(0).getChildren().get(1),"alphaName","_q1"),"local declaration captures outer name");
        corrupt(source,f->{
            var local=binder(f).getChildren().get(0).getChildren().get(1).getAlphaName();
            var outside=f.getMatrixEGraph().getChildren().get(0).getChildren().get(0).getChildren().get(0);
            field(outside,"alphaName",local);
        },"local escapes outside owner");
        corrupt(source,f->{
            var use=nodes(binder(f).getChildren().get(1)).stream()
                    .filter(n->n.getOpcode()==EGraphNode.Opcode.VARIABLE && n.getAlphaName().startsWith("@fast-local:")).findFirst().orElseThrow();
            field(use,"alphaName","_q1");
        },"local use substituted with outer binder despite matching carrier");
        var foreign=prepare(CompUtil.parseEverything_fromString(A4Reporter.NOP,text),"inv12");
        var foreignVar=binder(foreign.get(0)).getChildren().get(0).getChildren().get(1);
        corrupt(source,f->field(binder(f).getChildren().get(0).getChildren().get(1),"exactAlloyType",foreignVar.getExactAlloyType()),
                "foreign parser-module type evidence");
        corrupt(source,f->field(binder(f).getChildren().get(0).getChildren().get(1),"exactAlloyType",null),"missing local type evidence");
        corrupt(source,f->field(f,"certificationMatrixEGraphRoot",foreign.get(0).getCertificationMatrixEGraph()),
                "another original source cannot license this metric occurrence");
        var reduced=CompUtil.parseEverything_fromString(A4Reporter.NOP,"""
                sig P { r:set P }
                sig S, T, U in P {}
                pred retained { some p:S | p in p.r implies (some t:T | p in t.r) }
                pred nested { some p:S | p in p.r implies (some t:T | p in t.r implies (some u:U | u in t.r and t in u.r)) }
                pred disjoint { some p:P | p in p.r implies (some disj t,u:T | p in t.r and u in t.r) }
                pred ordinary { some p:P | p in p.r implies (some t,u:T | p in t.r and u in t.r) }
                pred setLocal { some p:P | p in p.r implies (some t:set T | p in t.r) }
                pred parameter[p:P] { some q:P | q in p.r implies (some t:T | q in t.r) }
                pred temporal { some p:P | always (p in p.r implies (some t:T | p in t.r)) }
                run { one T and ordinary and not disjoint } for 3 but exactly 1 P
                """);
        check(FastPaidDeclarationAlignment.supports(prepare(reduced,"retained")),"reduced retained local source");
        var nested=prepare(reduced,"nested");
        check(FastLocalPaidScope.checkedOwnerCount(nested.get(0))==2
                && FastPaidDeclarationAlignment.supports(nested),"source-linked retained EXISTS chain admitted without hoisting");
        retainedDisjointGroup(reduced);
        for(String name:List.of("setLocal","parameter","temporal")) {
            var forms=prepare(reduced,name);
            check(!FastPaidDeclarationAlignment.supports(forms),"unsupported scope "+name+" "+CanonicalDistance.sourceIrTemporalFol(forms));
        }
        var budget=NormalForm.fastComparisonViews(source).get(0);
        EGraphNode repeated=new EGraphNode(89999,EGraphNode.Opcode.VARIABLE,List.of(),false,0,false,EGraphNode.Metatype.ATOMIC);
        repeated.setAlphaName("_q0");
        repeated.setExactAlloyType(source.get(0).getMatrixQuantiVars().get(0).getExactAlloyType());
        for(int i=0;i<14;i++) repeated=new EGraphNode(90000+i,EGraphNode.Opcode.AND,List.of(repeated,repeated),false,2,false,EGraphNode.Metatype.BOOLEAN);
        field(budget,"certificationMatrixEGraphRoot",repeated);
        reject(()->FastPaidDeclarationAlignment.supports(List.of(budget)),"repeated-DAG expanded visit budget");
        check(FastPaidDeclarationAlignment.supportsPair(source,target),"original authorities remain unchanged after corrupt-copy checks");
        retainedCallDomain();
        retainedInvocationMaps();
        siblingOwnerNames();
        repeatedSourceOwners();
        normalizedOwnerSupport();
        System.out.println("FastLocalPaidScopeTest: "+checks+" checks passed; scoped eligibility only");
    }
}
