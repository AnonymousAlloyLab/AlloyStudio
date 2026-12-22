package is.fivefivefive.CanDis;

import java.nio.file.*;
import java.util.*;
import java.util.function.Consumer;
import org.json.*;
import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompUtil;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import is.fivefivefive.CanDis.core.*;
import parser.ast.nodes.ModelUnit;

/** Candidate coverage, not receipt sorting: original typed endpoint replay. */
public final class RetainedPaidCandidateReplayTest {
    private static int checks;
    private static void check(boolean p,String why){checks++;if(!p)throw new AssertionError(why);}
    private record Pair(Canonical.Prepared a,Canonical.Prepared b,CanonicalAlloyPipeline.Prepared ca,CanonicalAlloyPipeline.Prepared cb) {
        Pair reverse(){return new Pair(b,a,cb,ca);}
    }
    private static Pair prepare(String text,String name)throws Exception {
        var module=CompUtil.parseEverything_fromString(A4Reporter.NOP,text);
        var visitor=new MASGVisitor(new GlobalVariables(),Set.of(name,name+"c"),module);
        visitor.visit(new ModelUnit(null,module),null);
        var a=Canonical.prepareOriginal(visitor.getForest().get(visitor.getForestId(name)));
        var b=Canonical.prepareOriginal(visitor.getForest().get(visitor.getForestId(name+"c")));
        return new Pair(a,b,CanonicalAlloyPipeline.prepare(a),CanonicalAlloyPipeline.prepare(b));
    }
    private static Pair source(String stem,String name)throws Exception {
        return prepare(Files.readString(Path.of(System.getProperty("acgn.test.repoRoot", "."), "classified-data",stem.startsWith("xJnit")?"coursesOld":"classroom_fol","both",stem+".als")),name);
    }
    private static Pair separateOwners() throws Exception {
        // The intervening disjunction keeps the two existential scopes distinct.
        return prepare("""
                sig Person { Tutors: set Person, Teaches: set Class }
                sig Group {}
                sig Class { Groups: Person -> Group }
                sig Teacher, Student in Person {}
                pred inv14 {
                    all s:Student | all t:Teacher | some g:Group |
                        s->t in Tutors or (some c:Class | c->s->g in Groups and t->c in Teaches)
                }
                pred inv14c {
                    all c:Class, p:Person | p in (c.Groups).Group implies Teaches.c->p in Tutors
                }
                """, "inv14");
    }
    private static boolean supports(String method,List<NormalForm> a,List<NormalForm> b) {
        try {
            var m=Class.forName("is.fivefivefive.CanDis.core.FastPaidDeclarationAlignment").getDeclaredMethod(method,List.class,List.class);
            m.setAccessible(true);return (boolean)m.invoke(null,a,b);
        } catch(ReflectiveOperationException e){throw new AssertionError(e);}
    }
    private static List<NormalForm> views(Canonical.Prepared p){return CanonicalDistance.prepare(p.normalizedForms()).comparisonForms();}
    private static List<EGraphNode> owners(NormalForm f){
        var result=new ArrayList<EGraphNode>();var pending=new ArrayDeque<EGraphNode>();pending.add(f.getMatrixEGraph());
        while(!pending.isEmpty()) {
            var n=pending.removeFirst();
            if(n.getChildren().size()==2&&n.getChildren().get(0).getOpcode()==EGraphNode.Opcode.GENERICRELDECL)result.add(n);
            pending.addAll(n.getChildren());
        }
        return result;
    }
    private static void field(Object target,String name,Object value){
        try{var f=target.getClass().getDeclaredField(name);f.setAccessible(true);f.set(target,value);}
        catch(ReflectiveOperationException e){throw new AssertionError(e);}
    }
    private static void corrupt(Pair p,Consumer<NormalForm> edit,String why){
        var a=views(p.a);var b=views(p.b);edit.accept(a.get(0));
        check(!supports("supportsSupplementalPair",a,b)&&!supports("supportsSupplementalPair",b,a),why);
    }
    private static JSONObject copy(JSONObject j){return new JSONObject(j.toString());}
    private static void invalid(Pair p,JSONObject j,String why){
        check(NativeOperationComparison.compareCaptured(p.a,p.b,j).status()==NativeOperationComparison.Status.INVALID_REPLAY,why);
    }
    public static void main(String[] args)throws Exception {
        Path out=args.length==0?Files.createTempDirectory("retained-candidate-"):Path.of(args[0]);Files.createDirectories(out);
        var p=source("Wq9Au27ys6iRip6CD_inv14","inv14");
        for(int direction=0;direction<2;direction++) {
            var q=direction==0?p:p.reverse();var a=views(q.a);var b=views(q.b);
            check(supports("supportsPair", a, b), "one grouped local owner admits the direct path");
            check(!supports("supportsSupplementalPair", a, b), "single local owner needs no supplemental path");
            var result=NativeOperationComparison.compare(q.a,q.b,q.ca,q.cb);var e=result.evidence();
            Files.writeString(out.resolve("after-"+direction+".json"),e.toString(2),StandardOpenOption.CREATE_NEW);
            check(result.status()==NativeOperationComparison.Status.MATCHED,"typed ordered actions match: "+e.opt("firstDifference"));
            check(result.bindScanCosts(new int[]{35,0,1,34},new int[]{35,0,1,34}).status()==NativeOperationComparison.Status.MATCHED,"original scalar components");
            check(e.getInt("fastActionCount")==23&&e.getInt("certifiedActionCount")==23,"actual 23 actions, including identity permutation");
            check(e.getJSONArray("fastActions").getJSONObject(0).similar(new JSONObject()
                    .put("stage","declarationPermutation").put("cost",0)
                    .put("source",new JSONArray(List.of(0,1))).put("target",new JSONArray(List.of(0,1)))),
                    "explicit identity permutation retained and checked");
            check(e.getJSONArray("fastActions").similar(e.getJSONArray("certifiedActions")),"all ordered actions including zero keeps");
            check(e.getBoolean("sourceCertificatesChecked")&&e.getBoolean("fixedChoiceReplaysChecked")&&e.getBoolean("endpointCorrespondenceChecked"),"source certificate/type/binder premise replay");
            var report=e.getJSONObject("diagnostic");var fast=report.getJSONObject("fast");
            check(NativeOperationComparison.compareCaptured(q.a,q.b,report).status()==NativeOperationComparison.Status.MATCHED,"independent fixed-choice replay on original endpoints");
            check(fast.getJSONObject("selectedPaidDeclarationCorrespondence").similar(new JSONObject(Map.of("_q0","_q0"))),"actual paid first diagonal");
            check(fast.getJSONArray("phases").getJSONObject(0).getJSONObject("alphaMapping").similar(new JSONObject(Map.of("_q0","_q0","_q1","_q1"))),"selected complete matrix mapping");
            check(!fast.getJSONObject("declarationSlice").getJSONArray("components").getJSONObject(0).has("connectingPermutation"),"native emitter requires no exchange for this attaining path");
            for(int i=0;i<2;i++) {
                var action=e.getJSONArray("fastActions").getJSONObject(i+1);
                check(action.getString("stage").equals("declaration")&&action.getString("kind").equals(i==0?"update":"keep")&&action.getInt("cost")==1-i,"diagonal update then zero keep");
            }
            check(!e.getBoolean("complete")&&!e.getBoolean("publicSequenceLinked")&&!e.getBoolean("javaLeanCorrespondenceChecked"),"public proof remains blocked");
            var bad=copy(report);bad.getJSONArray("nativeOperationEndpoints").put(0,"foreign");invalid(q,bad,"foreign endpoints");
            bad=copy(report);bad.getJSONObject("fast").getJSONObject("selectedPaidDeclarationCorrespondence").put("_q0","_q1");invalid(q,bad,"forged paid link");
            bad=copy(report);bad.getJSONObject("fast").getJSONArray("phases").getJSONObject(0).getJSONObject("alphaMapping").put("_q0","_q1");invalid(q,bad,"matrix binding substitution");
            bad=copy(report);bad.getJSONObject("certified").getJSONArray("selectedGlobalMapping").put(0,999);invalid(q,bad,"foreign certified coordinate");
            bad=copy(report);bad.getJSONObject("fast").getJSONObject("declarationSlice").getJSONArray("components").getJSONObject(0).getJSONObject("receipt").getJSONArray("source").getJSONObject(0).getJSONArray("tuple").put(1,"ForeignType");invalid(q,bad,"declaration type substitution");
            bad=copy(report);bad.getJSONObject("fast").getJSONArray("phases").getJSONObject(0).getJSONObject("receipt").put("cost",35);invalid(q,bad,"wrong matrix charge");
            var added=new JSONObject(fast.getJSONArray("phases").getJSONObject(0).getJSONObject("alphaMapping").toString());
            for(String paid:fast.getJSONObject("selectedPaidDeclarationCorrespondence").keySet())added.remove(paid);
            check(added.similar(new JSONObject(Map.of("_q1","_q1"))),"actual compatible base link beyond the paid map");
            bad=copy(report);
            bad.getJSONObject("fast").getJSONArray("phases").getJSONObject(0).getJSONObject("alphaMapping").put("_q1","_q0");
            invalid(q,bad,"additional base map cannot occupy the paid target");
            var localForm=direction==0?a.get(0):b.get(0);
            var local=new ArrayList<String>();collectLocals(localForm.getMatrixEGraph(),local);
            check(!local.isEmpty(),"source-linked retained local alias exists");
            bad=copy(report);var badMap=bad.getJSONObject("fast").getJSONArray("phases").getJSONObject(0).getJSONObject("alphaMapping");
            if(direction==0){badMap.remove("_q1");badMap.put(local.get(0),"_q1");}
            else badMap.put("_q1",local.get(0));
            invalid(q,bad,"additional compatible map cannot capture a retained local slot");
        }
        check(!supports("supportsPair",views(p.a),views(p.a)),"direct local/local gate remains unchanged");
        check(supports("supportsSupplementalPair",views(p.a),views(p.a)),"checked both-local supplemental candidate admitted");
        var identity=NativeOperationComparison.compare(p.a,p.a,p.ca,p.ca);
        check(identity.status()==NativeOperationComparison.Status.MATCHED,"both-local identity actions match");
        var identityFast=identity.evidence().getJSONObject("diagnostic").getJSONObject("fast");
        check(identityFast.getInt("distance")==0&&identityFast.has("selectedPaidDeclarationCorrespondence"),"canonical paid candidate wins the zero-cost tie");
        Files.writeString(out.resolve("both-local-identity.json"),identity.evidence().toString(2),StandardOpenOption.CREATE_NEW);
        var separate = separateOwners();
        for (var q : List.of(separate, separate.reverse())) {
            check(!supports("supportsPair", views(q.a), views(q.b)), "exclusive multi-owner route remains forbidden");
            check(supports("supportsSupplementalPair", views(q.a), views(q.b)), "supplemental multi-owner path admitted");
            check(NativeOperationComparison.compare(q.a, q.b, q.ca, q.cb).status()
                    == NativeOperationComparison.Status.MATCHED, "retained two-owner native replay");
        }
        corrupt(separate,f->field(owners(f).get(1),"sourceOccurrenceLineage",-1L),"foreign retained owner");
        corrupt(separate,f->field(f,"matrixEGraphRoot",owners(f).get(1)),"wrong parent edge");
        corrupt(separate,f->field(owners(f).get(1).getChildren().get(0),"sourceOccurrenceLineage",-1L),"foreign local declaration");
        corrupt(separate,f->field(owners(f).get(1).getChildren().get(0).getChildren().get(0),"sourceOccurrenceLineage",-1L),"foreign domain occurrence");
        corrupt(separate,f->field(owners(f).get(1).getChildren().get(0).getChildren().get(1),"alphaName","_q0"),"capture of original outer binder");
        corrupt(separate,f->field(owners(f).get(1),"opcode",EGraphNode.Opcode.LONE),"unsupported local kind");
        corrupt(separate,f->field(owners(f).get(1).getChildren().get(0).getChildren().get(0),"opcode",EGraphNode.Opcode.SETOF),"set multiplicity");
        var foreign=separateOwners();
        corrupt(separate,f->field(f,"certificationMatrixEGraphRoot",foreign.a.normalizedForms().get(0).getCertificationMatrixEGraph()),"foreign original source authority");
        corrupt(separate,f->field(owners(f).get(1).getChildren().get(0).getChildren().get(1),"exactAlloyType",owners(views(foreign.a).get(0)).get(1).getChildren().get(0).getChildren().get(1).getExactAlloyType()),"foreign parser module/type");
        corrupt(separate,f->field(f,"temporalOp",NormalForm.TemporalOp.ALWAYS),"temporal owner boundary");
        corrupt(separate,f->field(f,"params",List.of(f.getMatrixQuantiVars().get(0))),"parameter boundary");
        corrupt(separate,f->field(f,"inheritedQuantiVars",List.of(f.getMatrixQuantiVars().get(0))),"imported owner boundary");
        var controls=new JSONArray();
        for(var row:List.of(new String[]{"SASEHD8jPo2HgsuoJ_inv14","inv14","27"},new String[]{"85tWoTeBhoEDhCKmw_inv14","inv14","39"},new String[]{"4g8G2qHXAbDJFACM7_inv15","inv15","49"},new String[]{"JoNXaXfKNJzGh3BFa_inv12","inv12","22"},new String[]{"YKy8LYsKdapW3xqbn_inv14","inv14","22"},new String[]{"xJnitBpFv9K74WNvf_inv14","inv14","35"})) {
            var control=source(row[0],row[1]);
            for(int d=0;d<2;d++) {
                var q=d==0?control:control.reverse();var report=DistanceReplayDiagnostics.capture(q.a,q.b,q.ca,q.cb);
                for(String arm:List.of("fast","certified"))check(report.getJSONObject(arm).getInt("distance")==Integer.parseInt(row[2])&&report.getJSONObject(arm).getBoolean("matrixReplayChecked")&&report.getJSONObject(arm).getJSONObject("declarationSlice").getBoolean("selectedMatrixDeclarationLinksChecked"),"prior cost and native linkage "+row[0]);
                if(row[0].startsWith("SASE")||row[0].startsWith("85t")||row[0].startsWith("4g8")||row[0].startsWith("JoNX")||row[0].startsWith("YKy"))check(NativeOperationComparison.compare(q.a,q.b,q.ca,q.cb).status()==NativeOperationComparison.Status.MATCHED,"prior ordered native actions "+row[0]);
                if(row[0].startsWith("SASE")) {
                    check(supports("supportsSupplementalPair",views(q.a),views(q.b)),"SASE also has extra candidate");
                    check(report.getJSONObject("fast").getJSONObject("selectedPaidDeclarationCorrespondence")
                            .similar(new JSONObject(d==0?Map.of("_q1","_q0"):Map.of("_q0","_q1"))),"source-certified SASE paid transposition retained");
                    check(report.getJSONObject("fast").getJSONArray("phases").getJSONObject(0).getJSONObject("alphaMapping")
                            .similar(new JSONObject(Map.of("_q0","_q1","_q1","_q0"))),"SASE selected paid plus compatible map retained");
                    Files.writeString(out.resolve("sase-"+d+".json"),report.toString(2),StandardOpenOption.CREATE_NEW);
                }
            }
            controls.put(new JSONObject().put("source",row[0]).put("distance",Integer.parseInt(row[2])));
        }
        Files.writeString(out.resolve("checks.json"),new JSONObject().put("checks",checks).put("controls",controls).put("certificationStatus","BLOCKED").toString(2),StandardOpenOption.CREATE_NEW);
        System.out.println("RetainedPaidCandidateReplayTest: "+checks+" checks passed;35/actions23 both directions; prior SASE paid exchange preserved");
    }
    private static void collectLocals(EGraphNode node,List<String> names){
        if(node.hasComparisonLocalCoordinate())names.add(node.getAlphaName());
        for(var child:node.getChildren())collectLocals(child,names);
    }
}
