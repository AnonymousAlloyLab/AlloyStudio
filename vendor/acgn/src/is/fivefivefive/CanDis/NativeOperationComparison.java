package is.fivefivefive.CanDis;

import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.util.*;
import java.util.function.Function;
import org.json.*;
import is.fivefivefive.CanDis.core.*;
import is.fivefivefive.CanDis.metric.*;
import is.fivefivefive.CanDis.metric.RepairView.*;
import is.fivefivefive.CanDis.theory.*;

/** Bounded comparison of independently replayed native actions. The starting
 * authority is frozen normalized IR, not a public proof of parser normalization.
 * Unsupported or ambiguous correspondence is never evidence of a mismatch. */
public final class NativeOperationComparison {
    public static final String SCHEMA="acgn-native-operation-comparison-v1";
    public enum Status { MATCHED, MISMATCH, UNCHECKABLE, INVALID_REPLAY, ERROR }
    public static final class Result {
        private final Status status;
        private final String reason;
        private final JSONObject evidence;
        private Result(Status status,String reason,JSONObject evidence) {
            this.status=status; this.reason=reason;
            boundedJson(evidence,new long[]{200_000,6_000_000},0);
            this.evidence=new JSONObject(evidence.toString()).put("schema",SCHEMA).put("status",status.name()).put("reason",reason)
                    .put("certificationStatus","BLOCKED").put("complete",false).put("publicationAllowed",false)
                    .put("publicSequenceLinked",false).put("sourceBoundary","FROZEN_NORMALIZED_IR")
                    .put("javaLeanCorrespondenceChecked",false).put("sourceCertificateWireReplayChecked",false);
        }
        public Status status() { return status; }
        public String reason() { return reason; }
        public JSONObject evidence() { return new JSONObject(evidence.toString()); }
        Result bindScanCosts(int[] fast,int[] certified) {
            var bound=evidence().put("scanFast",new JSONArray(fast)).put("scanCertified",new JSONArray(certified));
            if(status==Status.MATCHED || status==Status.MISMATCH) {
                var report=bound.getJSONObject("diagnostic");
                if(!sameComponents(report.getJSONObject("fast"),fast) || !sameComponents(report.getJSONObject("certified"),certified))
                    return new Result(Status.INVALID_REPLAY,"RECAPTURED_COMPONENT_DRIFT",bound.put("scanCostBindingChecked",false));
                bound.put("scanCostBindingChecked",true);
            }
            return new Result(status,reason,bound);
        }
        private static boolean sameComponents(JSONObject arm,int[] values) {
            var keys=List.of("distance","temporalDistance","quantifierDistance","matrixDistance");
            if(values.length!=keys.size())return false;
            for(int i=0;i<keys.size();i++)if(!(arm.opt(keys.get(i)) instanceof Integer value) || value!=values[i])return false;
            return true;
        }
    }
    private static final int MAX_NODES=512,MAX_DEPTH=PhaseReplay.MAX_REPLAY_DEPTH,MAX_BINDINGS=6;
    // The receipt key DAG follows certificate-derivation depth, not JSON nesting.
    // Measured maximum over the 16 retained Slot12 directions after exact
    // sharing is 1332 (old prefix census 42 was truncated by the visit guard).
    private static final int MAX_KEY_DEPTH=4096;
    private static final long MAX_KEY_EQUALITY_COMPARISONS=8_000_000L;
    private static final class Unsupported extends RuntimeException {
        JSONObject boundary;
        Unsupported(String why) { super(why); }
    }
    private static void supported(boolean condition,String reason) { if(!condition) throw new Unsupported(reason); }
    private static void require(boolean condition,String reason) { if(!condition) throw new ReplayValidationException(reason); }
    static Result invalid(String reason) { return new Result(Status.INVALID_REPLAY,reason,new JSONObject()); }

    static Result compare(Canonical.Prepared a,Canonical.Prepared b,CanonicalAlloyPipeline.Prepared ca,CanonicalAlloyPipeline.Prepared cb) {
        if (Canonical.originalRootsMatch(a,b)) {
            a = a.originalRoot();
            b = b.originalRoot();
        }
        if(TemporalOperationCorrespondence.temporal(a)||TemporalOperationCorrespondence.temporal(b)) {
            try {return compare(a,b,CanonicalRepairTraces.fast(a,b),CanonicalRepairTraces.certified(ca,cb));}
            catch(RuntimeException e){return failure(e,null);}
        }
        try { return compareOutcome(a,b,DistanceReplayDiagnostics.captureOutcome(a,b,ca,cb)); }
        catch(RuntimeException error) { return failure(error,null); }
    }

    static Result compareOutcome(Canonical.Prepared a,Canonical.Prepared b,DistanceReplayDiagnostics.Capture capture) {
        if (Canonical.originalRootsMatch(a,b)) {
            a = a.originalRoot();
            b = b.originalRoot();
        }
        if(capture.failure()!=null)return failure(capture.failure(),capture.report());
        return compareSelected(a,b,capture::report);
    }

    static Result compare(Canonical.Prepared a,Canonical.Prepared b,NativeRepairTrace fast,NativeRepairTrace certified) {
        if (Canonical.originalRootsMatch(a,b)) {
            a = a.originalRoot();
            b = b.originalRoot();
        }
        if(TemporalOperationCorrespondence.temporal(a)||TemporalOperationCorrespondence.temporal(b)) {
            JSONObject report=null;
            try {
                report=DistanceReplayDiagnostics.captureTraces(fast,certified);
                return compareCaptured(a,b,fast,certified,report);
            } catch(RuntimeException e){return failure(e,report);}
        }
        return compareSelected(a,b,()->DistanceReplayDiagnostics.captureTraces(fast,certified));
    }

    /** Recheck a diagnostic using its actual immutable numeric selections. */
    static Result compareCaptured(Canonical.Prepared a,Canonical.Prepared b,NativeRepairTrace fast,NativeRepairTrace certified,JSONObject report) {
        if (Canonical.originalRootsMatch(a,b)) {
            a = a.originalRoot();
            b = b.originalRoot();
        }
        try {
            if(!TemporalOperationCorrespondence.temporal(a)&&!TemporalOperationCorrespondence.temporal(b)) {
                TemporalOperationCorrespondence.replay(fast,report.getJSONObject("fast"));
                TemporalOperationCorrespondence.replay(certified,report.getJSONObject("certified"));
                return compareCaptured(a,b,report);
            }
            var evidence=TemporalOperationCorrespondence.compare(a,b,fast,certified,report);
            boolean same=evidence.getBoolean("orderedBlockEffectsEqual");
            return new Result(same?Status.MATCHED:Status.MISMATCH,same?"CHECKED_NATIVE_ACTIONS_EQUAL":"CHECKED_NATIVE_ACTIONS_DIFFER",evidence);
        } catch(TemporalOperationCorrespondence.Missing missing) {
            return new Result(Status.UNCHECKABLE,missing.getMessage(),retained(report).put("correspondenceBoundary",missing.boundary));
        } catch(RuntimeException e){return failure(e,report);}
    }

    private static Result compareSelected(Canonical.Prepared a,Canonical.Prepared b,java.util.function.Supplier<JSONObject> capture) {
        JSONObject report=null;
        try {
            // Retain the actual selected paths even if the later correspondence
            // checker cannot yet map this successfully constructed endpoint.
            report=capture.get();
            var order=a.multiplicityOrderWith(b);
            var guarded = requiresDomainReceipts(a, b, order);
            boolean parameterGaps = a.normalizedForms().size() == 1 && b.normalizedForms().size() == 1
                    && FixedParameterContext.admitsNativePath(a.normalizedForms().get(0), b.normalizedForms().get(0), order);
            Endpoint left=new Endpoint(a,order,guarded,parameterGaps),right=new Endpoint(b,order,guarded,parameterGaps);
            // A bridge refusal cannot erase the already captured native paths.
            // It also cannot be promoted to a demonstrated action mismatch.
            selectRepresentatives(left,right,report);
            Map<String,String> ap,bp;
            try { ap=bridge(left,"source"); bp=bridge(right,"target"); }
            finally { report.put("nonForcedOccurrenceClasses",new JSONObject()
                    .put("source",left.nonForcedOccurrenceClasses).put("target",right.nonForcedOccurrenceClasses)); }
            report.put("nativeOperationEndpoints",new JSONArray().put(left.commitment).put(right.commitment));
            return verify(left,right,ap,bp,report);
        } catch(Unsupported e) { return refused(e,report); }
        catch(RuntimeException e) { return failure(e,report); }
    }

    /** Replays a captured diagnostic against fresh authority from these exact
     * frozen endpoint objects. No JSON success flag is accepted as authority. */
    static Result compareCaptured(Canonical.Prepared a,Canonical.Prepared b,JSONObject report) {
        if (Canonical.originalRootsMatch(a,b)) {
            a = a.originalRoot();
            b = b.originalRoot();
        }
        try {
            boundedJson(report,new long[]{120_000,4_000_000},0);
            var order=a.multiplicityOrderWith(b);
            var guarded = requiresDomainReceipts(a, b, order);
            boolean parameterGaps = a.normalizedForms().size() == 1 && b.normalizedForms().size() == 1
                    && FixedParameterContext.admitsNativePath(a.normalizedForms().get(0), b.normalizedForms().get(0), order);
            Endpoint left=new Endpoint(a,order,guarded,parameterGaps),right=new Endpoint(b,order,guarded,parameterGaps);
            selectRepresentatives(left,right,report);
            Map<String,String> ap,bp;
            try { ap=bridge(left,"source"); bp=bridge(right,"target"); }
            finally { report.put("nonForcedOccurrenceClasses",new JSONObject()
                    .put("source",left.nonForcedOccurrenceClasses).put("target",right.nonForcedOccurrenceClasses)); }
            return verify(left,right,ap,bp,report);
        } catch(Unsupported e) { return refused(e,report); }
        catch(RuntimeException e) { return failure(e,report); }
    }

    static Result failure(Throwable error,JSONObject report) {
        String text=String.valueOf(error.getMessage());
        Throwable origin=error instanceof NativeRepairTrace.CaptureFailure?error.getCause():error;
        if(origin instanceof TraceResources.Exhausted
                ||origin instanceof CanonicalizationDomainException domain&&domain.isResourceLimit()) {
            var evidence=retained(report).put("errorType",error.getClass().getName()).put("error",text)
                    .put("resourceOrigin","INTERNAL_TRACE_ACCOUNTING").put("limitOriginType",origin.getClass().getName());
            if(error instanceof NativeRepairTrace.CaptureFailure capture)evidence.put("retainedNumericSelection",capture.selectedReceipt());
            return new Result(Status.UNCHECKABLE,"REPLAY_BUDGET",evidence);
        }
        var evidence=new JSONObject().put("errorType",error.getClass().getName()).put("error",text.substring(0,Math.min(500,text.length())));
        if(error instanceof NativeRepairTrace.CaptureFailure capture)evidence.put("retainedNumericSelection",capture.selectedReceipt());
        if(report!=null) {
            try { boundedJson(report,new long[]{120_000,4_000_000},0); evidence.put("diagnostic",report); }
            catch(RuntimeException tooLarge) { evidence.put("receiptOmitted","BUDGET"); }
        }
        boolean invalid=origin instanceof ReplayValidationException;
        return new Result(invalid?Status.INVALID_REPLAY:Status.ERROR,
                invalid?"INVALID_NATIVE_RECEIPT":"INTERNAL_RECEIPT_CONSUMER_ERROR",evidence);
    }

    private static boolean requiresDomainReceipts(Canonical.Prepared a, Canonical.Prepared b,
            CanonicalDistance.MultiplicityOrder order) {
        return order == CanonicalDistance.MultiplicityOrder.GUARDED_CARRIERS
                || order == CanonicalDistance.MultiplicityOrder.SOURCE_GAPPED
                || order == CanonicalDistance.MultiplicityOrder.SOURCE_ORDERED
                && SourceDependencyScope.admitsChangedRanges(a.normalizedForms().get(0), b.normalizedForms().get(0));
    }

    private static JSONObject retained(JSONObject report) {
        var out=new JSONObject();if(report==null)return out;
        try { boundedJson(report,new long[]{120_000,4_000_000},0);out.put("diagnostic",report); }
        catch(Unsupported resource) {out.put("receiptRetentionBlocker","REPLAY_BUDGET");}
        return out;
    }
    private static Result refused(Unsupported error,JSONObject report) {
        var evidence=retained(report);if(error.boundary!=null)evidence.put("correspondenceBoundary",error.boundary);
        return new Result(Status.UNCHECKABLE,error.getMessage(),evidence);
    }

    private static Result verify(Endpoint a,Endpoint b,Map<String,String> ap,Map<String,String> bp,JSONObject report) {
        boundedJson(report,new long[]{120_000,4_000_000},0);
        supported(a.params.isEmpty() && b.params.isEmpty() || a.parameterGaps || FixedParameterContext.admits(a.source, b.source),
                "PARAMETER_OR_IMPORTED_SCOPE_UNSUPPORTED");
        require(new JSONArray().put(a.commitment).put(b.commitment).similar(report.getJSONArray("nativeOperationEndpoints")),"Foreign original endpoint commitment");
        JSONObject fast=report.getJSONObject("fast"),cert=report.getJSONObject("certified");
        for(var arm:List.of(fast,cert)) {
            if(!arm.has("phases")) {
                String error=arm.optString("error");
                if(arm.optString("errorType").equals(TraceResources.Exhausted.class.getName())) throw new Unsupported("REPLAY_BUDGET");
                if(error.isEmpty()) throw new Unsupported("MISSING_MATRIX_RECEIPT");
                throw new IllegalArgumentException("Native matrix capture failed: "+error);
            }
            for(String part:List.of("declarationSlice","temporalSlice")) {
                JSONObject slice=arm.optJSONObject(part);
                if(slice==null || !slice.has(part.equals("declarationSlice")?"components":"operations")) {
                    if(slice!=null && slice.optString("error").contains("DECLARATION_REPLAY_INVALID")
                            && !slice.optString("error").contains("No minimum path"))
                        throw new ReplayValidationException("Invalid emitted "+part+": "+slice.optString("error"));
                    throw new Unsupported("MISSING_"+part.toUpperCase(Locale.ROOT));
                }
            }
        }
        var domains = a.guardedCarriers ? GuardedDomainCarriers.certificate(a.source, b.source) : null;
        require(!a.guardedCarriers || domains != null, "Lost guarded carrier authority");
        GuardedDomainCarriers.verify(fast, domains);
        GuardedDomainCarriers.verify(cert, domains);
        if (a.sourceGapped) {
            int minimum = CanonicalDistance.originalDeclarationMinimum(a.qs, b.qs);
            require(fast.getInt("quantifierDistance") == minimum && cert.getInt("quantifierDistance") == minimum,
                    "Gapped declaration cost differs from the original-order minimum");
        }
        var fa=arm(a,b,fast,false,ap,bp); var ca=arm(a,b,cert,true,identity(ap),identity(bp));
        validateActionCoordinates(fa); validateActionCoordinates(ca);
        for(String cost:List.of("distance","temporalDistance","quantifierDistance","matrixDistance"))
            require(fast.getInt(cost)==cert.getInt(cost),"Native component mismatch: "+cost);
        int first=0; while(first<Math.min(fa.length(),ca.length()) && fa.getJSONObject(first).similar(ca.getJSONObject(first))) first++;
        var evidence=new JSONObject().put("endpointCorrespondenceChecked",true).put("sourceCertificatesChecked",true)
                .put("fixedChoiceReplaysChecked",true).put("fastActionCount",fa.length()).put("certifiedActionCount",ca.length())
                .put("diagnostic",report).put("fastActions",fa).put("certifiedActions",ca);
        if (domains != null || a.coScoped) {
            var guards = new JSONArray();
            a.bindDomainGuards("source", fa, ca, guards);
            b.bindDomainGuards("target", fa, ca, guards);
            evidence.put("guardedCarrierMatrixActions", guards);
        }
        evidence.put("declarationActionAuthority","nativeDeclarationPrograms")
                .put("supplementalDeclarationValidationRetained",true);
        // Construction proofs do not become repair edits. These two catalogs
        // link the action paths to their actual typed endpoints and premises.
        evidence.put("constructionEndpoints",new JSONArray().put(a.trace(ap)).put(b.trace(bp)));
        evidence.put("certifiedRepresentationSelections",new JSONObject()
                .put("source",a.selections).put("target",b.selections));
        evidence.put("selectedFastRepresentatives",new JSONObject()
                .put("source",a.fastSelections).put("target",b.fastSelections));
        evidence.put("nonForcedOccurrenceClasses",new JSONObject()
                .put("source",a.nonForcedOccurrenceClasses).put("target",b.nonForcedOccurrenceClasses));
        if(first==fa.length() && first==ca.length()) return new Result(Status.MATCHED,"CHECKED_NATIVE_ACTIONS_EQUAL",evidence);
        evidence.put("firstDifference",first).put("fastFirst",first<fa.length()?fa.get(first):JSONObject.NULL)
                .put("certifiedFirst",first<ca.length()?ca.get(first):JSONObject.NULL);
        // A difference whose coordinate passes through a non-forced repeated
        // occurrence class is not a demonstrated mismatch; it stays ambiguous.
        var ambiguous=ambiguousAction(a.nonForcedOccurrenceClasses,b.nonForcedOccurrenceClasses,fa);
        if(ambiguous!=null) {
            evidence.put("ambiguousAction",ambiguous);
            return new Result(Status.UNCHECKABLE,"AMBIGUOUS_OCCURRENCE_BIJECTION",evidence);
        }
        return new Result(Status.MISMATCH,"CHECKED_NATIVE_ACTIONS_DIFFER",evidence);
    }

    private static PaidDeclarationPresentation paidPresentation(Endpoint a, Endpoint b, JSONObject arm) {
        require(arm.has("coScopedDeclarationDomains") == a.coScoped, "Unexpected or missing co-scoped domains");
        if (a.coScoped) {
            var domains = new JSONObject().put("source", GuardedDomainCarriers.slots(a.source, true))
                    .put("target", GuardedDomainCarriers.slots(b.source, true));
            require(domains.similar(arm.optJSONObject("coScopedDeclarationDomains")), "Changed original co-scoped domains");
            var selected = arm.optJSONObject("selectedPaidDeclarationPresentation");
            require(selected != null, "Missing co-scoped tuple presentation");
            int[] left = ints(selected.getJSONArray("sourceOriginalOrdinals"));
            int[] right = ints(selected.getJSONArray("targetOriginalOrdinals"));
            require(left.length == a.qs.size() && right.length == b.qs.size(), "Co-scoped tuple presentation coverage");
            int pairs = Math.min(left.length, right.length);
            for (var side : List.of(left, right)) {
                boolean[] seen = new boolean[side.length];
                for (int i = 0; i < side.length; i++) {
                    int slot = side[i];
                    require(slot >= 0 && slot < side.length && !seen[slot], "Nonbijective co-scoped tuple presentation");
                    seen[slot] = true;
                    if (i > pairs || side == left && i > 0 && i < pairs)
                        require(side[i - 1] < slot, "Co-scoped source or unlinked suffix is out of original order");
                }
            }
            var presentation = new PaidDeclarationPresentation(0, Arrays.stream(left).boxed().toList(),
                    0, Arrays.stream(right).boxed().toList());
            require(presentation.json().similar(selected), "Changed co-scoped declaration phase");
            return presentation;
        }
        if (!arm.has("selectedPaidDeclarationPresentation")) return null;
        var selected = arm.getJSONObject("selectedPaidDeclarationPresentation");
        require(arm.getInt("quantifierDistance") > 0, "Unfunded declaration presentation");
        for (var candidate : PaidDeclarationPresentation.candidates(List.of(a.source), List.of(b.source))) {
            if (candidate.json().similar(selected)) return candidate;
        }
        throw new ReplayValidationException("Declaration presentation has no source authority");
    }

    private static JSONArray arm(Endpoint a,Endpoint b,JSONObject arm,boolean certified,Map<String,String> ap,Map<String,String> bp) {
        require(arm.getJSONArray("phases").length()==1,"Phase coverage");
        var selectedBase = paidPresentation(a, b, arm);
        var sourceBase = selectedBase == null || selectedBase.sourceOriginalOrdinals().isEmpty() ? a.base : selectedBase.sourceOriginalOrdinals();
        var targetBase = selectedBase == null || selectedBase.targetOriginalOrdinals().isEmpty() ? b.base : selectedBase.targetOriginalOrdinals();
        var phase=arm.getJSONArray("phases").getJSONObject(0); require(phase.getInt("phase")==0,"Foreign matrix phase");
        var components=arm.getJSONObject("declarationSlice").getJSONArray("components");
        int parameterCost = a.parameterGaps ? CanonicalDistance.originalDeclarationMinimum(a.params, b.params) : 0;
        boolean parameterSlice = certified || parameterCost != 0;
        require(components.length() == (parameterSlice ? 2 : 1), "Declaration component coverage");
        var parameterLinks = new LinkedHashMap<String, String>();
        if (parameterSlice) {
            var source = certified ? a.certParams : FixedParameterContext.atoms(a.source);
            var target = certified ? b.certParams : FixedParameterContext.atoms(b.source);
            var parameterProgram = components.getJSONObject(0).getJSONObject("receipt");
            require(DeclarationReplay.verify(source, target, parameterProgram) == parameterCost, "Parameter actions");
            for (Object item : parameterProgram.getJSONArray("operations")) {
                var move = (JSONObject) item;
                int i = move.getInt("leftIndex"), j = move.getInt("rightIndex");
                if (i >= 0 && j >= 0) parameterLinks.put(a.params.get(i).getName(), b.params.get(j).getName());
            }
            var executable = certified ? arm.getJSONArray("nativeDeclarationPrograms").getJSONObject(0)
                    : arm.getJSONObject("nativeParameterProgram");
            require(DeclarationReplay.execute(source, target, executable) == parameterCost, "Changed parameter charge");
            var diagnosticMoves = parameterProgram.getJSONArray("operations");
            var nativeMoves = executable.getJSONArray("operations");
            require(diagnosticMoves.length() == nativeMoves.length(), "Changed parameter path length");
            for (int i = 0; i < nativeMoves.length(); i++) {
                var diagnostic = diagnosticMoves.getJSONObject(i);
                var actual = nativeMoves.getJSONObject(i);
                require(diagnostic.getInt("leftIndex") == actual.getInt("leftIndex")
                        && diagnostic.getInt("rightIndex") == actual.getInt("rightIndex"), "Changed parameter path");
            }
        } else for (int i = 0; i < a.params.size(); i++)
            parameterLinks.put(a.params.get(i).getName(), b.params.get(i).getName());
        var component=components.getJSONObject(parameterSlice ? 1 : 0); require(component.getInt("phase")==0,"Foreign declaration phase");
        var receipt=component.getJSONObject("receipt");
        var as=a.atoms(receipt.getJSONArray("source"),certified); var bs=b.atoms(receipt.getJSONArray("target"),certified);
        int declarations=DeclarationReplay.verify(as,bs,receipt);
        Map<String,String> selected=certified?certMapping(a,b,arm.getJSONArray("selectedGlobalMapping")):stringMapping(phase.getJSONObject("alphaMapping"));
        validateMapping(a,b,selected);
        require(selected.entrySet().containsAll(parameterLinks.entrySet())
                && selected.entrySet().stream().allMatch(link -> parameterLinks.entrySet().contains(link)
                        || a.ordinals.containsKey(link.getKey()) && b.ordinals.containsKey(link.getValue())),
                "Matrix parameter links differ from ordered declaration steps");
        if ((!a.params.isEmpty() || !b.params.isEmpty()) || a.sourceOrdered || a.guardedCarriers || selectedBase != null
                || declarations > 0 && !FlatPaidDeclarationPresentations.candidates(a.source, b.source).isEmpty()) {
            a.checkBindingContext(arm.optJSONArray("sourceBindingContexts"), certified);
            b.checkBindingContext(arm.optJSONArray("targetBindingContexts"), certified);
        }
        if (a.sourceOrdered) {
            require(arm.optJSONObject(certified ? "selectedQuantifierCorrespondence" : "selectedPaidDeclarationCorrespondence") != null,
                    "Missing source-ordered declaration payment");
            require(selected.size() == a.qs.size(), "Incomplete dependent binder mapping");
            for (var entry : selected.entrySet())
                require(a.ordinal(entry.getKey()) == b.ordinal(entry.getValue()), "Dependent binder mapping changed owner");
        }
        // A paid declaration link can target a binder absent from the matrix.
        // Keep that global link, but check the producer's exact phase projection.
        if(certified) require(phase.getJSONArray("alphaMapping").similar(new JSONArray(
                QuotientRepairDistance.projectFixedMatrixMapping(a.view,b.view,indices(a,b,selected)))),"Global/phase map conflict");
        var completed=new TreeMap<>(selected);
        JSONObject completion=receipt.optJSONObject("matrixCorrespondenceCompletion");
        if(completion!=null) {
            var chosen=stringMapping(completion.getJSONObject("selectedMapping"));
            var filled=stringMapping(completion.getJSONObject("completedMapping"));
            if(certified) { chosen=coordinateMap(a,b,chosen); filled=coordinateMap(a,b,filled); }
            require(selected.equals(chosen),"Completion source map conflict");
            validateMapping(a,b,filled);
            for(var entry:selected.entrySet()) require(entry.getValue().equals(filled.get(entry.getKey())),"Completion changes selected link");
            completed.clear(); completed.putAll(filled);
        }
        var an=as.stream().map(x->a.name(x,certified)).toList(); var bn=bs.stream().map(x->b.name(x,certified)).toList();
        var link=new DeclarationMatrixLink(an,bn,completed,Set.copyOf(an),Set.copyOf(bn));
        require(link.verify(as,bs,receipt)==declarations,"Joint original-coordinate declaration link");
        // An added correspondence must be an actual emitted diagonal, not a
        // free alpha permission silently smuggled into a matrix completion.
        var diagonals=new HashMap<String,String>();var actualPaid=new HashMap<String,String>();
        for(Object item:receipt.getJSONArray("operations")) {
            var op=(JSONObject)item; int i=op.getInt("leftIndex"),j=op.getInt("rightIndex");
            if(i>=0 && j>=0) {
                diagonals.put(an.get(i),bn.get(j));
                if(op.getInt("cost")!=0) actualPaid.put(an.get(i),bn.get(j));
            }
        }
        if (a.coScoped) {
            var allLinks = new HashMap<>(diagonals);
            for (int i = 0; i < Math.min(a.params.size(), b.params.size()); i++) allLinks.put(a.params.get(i).getName(), b.params.get(i).getName());
            require(diagonals.size() == Math.min(an.size(), bn.size()) && selected.equals(allLinks) && completed.equals(allLinks),
                    "Co-scoped matrix mapping must execute exactly its declaration links");
            // Each surplus source tuple requires a paid diagonal for every bijection.
            var balance = new HashMap<List<String>, Integer>();
            for (var atom : as) balance.merge(atom.tuple(), 1, Integer::sum);
            for (var atom : bs) balance.merge(atom.tuple(), -1, Integer::sum);
            int surplus = balance.values().stream().mapToInt(delta -> Math.max(0, delta)).sum();
            int minimum = surplus + Math.max(0, bs.size() - as.size());
            require(declarations == minimum, "Co-scoped tuple presentation failed its declaration lower bound");
        }
        if (a.sourceGapped) require(selected.equals(diagonals) && completed.equals(diagonals),
                "Gapped declaration path must select exactly its paired matrix owners");
        for(var entry:completed.entrySet()) if(!selected.containsKey(entry.getKey()))
            require(entry.getValue().equals(diagonals.get(entry.getKey())),"Completion lacks declaration action");
        JSONObject paid=certified?arm.getJSONObject("selectedQuantifierCorrespondence"):
                arm.optJSONObject("selectedPaidDeclarationCorrespondence");
        if (a.guardedCarriers) require(paid != null, "Missing guarded carrier declaration payment");
        if(paid==null && completion!=null)paid=completion.optJSONObject("paidCorrespondence");
        if(paid!=null) {
            var links=stringValues(paid); if(certified) links=coordinateMap(a,b,links);
            if (certified) for (var parameter : parameterLinks.entrySet())
                require(parameter.getValue().equals(links.remove(parameter.getKey())), "Wrong selected parameter diagonal");
            require(links.equals(actualPaid),"Paid declaration action coverage");
            for(var entry:links.entrySet()) require(entry.getValue().equals(completed.get(entry.getKey()))
                    && entry.getValue().equals(diagonals.get(entry.getKey())),"Paid matrix/declaration conflict");
        }
        var matrix=phase.getJSONObject("receipt");
        JSONObject program = null;
        if (!a.params.isEmpty() || !b.params.isEmpty() || a.guardedCarriers || a.sourceOrdered || a.coScoped) {
            program = phase.optJSONObject("program");
            require(program != null, "Missing native matrix executable");
        }
        int matrixCost=certified?QuotientRepairDistance.verifyFixedMatrixReplay(a.view,b.view,
                QuotientRepairDistance.projectFixedMatrixMapping(a.view,b.view,indices(a,b,selected)),
                QuotientRepairDistance.projectFixedMatrixMapping(a.view,b.view,indices(a,b,completed)),matrix,program):CanonicalDistance.verifyFixedMatrixReplay(a.fast,b.fast,selected,completed,matrix,program);
        require(matrixCost==arm.getInt("matrixDistance") && declarations+parameterCost==arm.getInt("quantifierDistance"),"Native numeric endpoint costs");
        JSONObject temporal=arm.getJSONObject("temporalSlice");
        TemporalReplay.verify(a.view.temporalRoot(),b.view.temporalRoot(),RepairView.TemporalNode::label,RepairView.TemporalNode::children,temporal);
        require(arm.getInt("temporalDistance")==0 && temporal.getInt("cost")==0 && temporal.getJSONArray("operations").isEmpty(),"Temporal identity slice");
        require(arm.getInt("distance")==matrixCost+declarations+parameterCost,"Total cost linkage");
        PhaseReplay.verifyDiagnosticOrder(temporal,arm.getJSONObject("declarationSlice"),arm.getJSONArray("phases"),arm.getJSONArray("orderedDiagnosticActions"));
        var pa=a.permutation(as, certified, sourceBase); var pb=b.permutation(bs, certified, targetBase);
        JSONObject permutation=component.optJSONObject("connectingPermutation");
        if(permutation==null) require(identity(pa) && identity(pb),"Unrecorded declaration exchange");
        else {
            require(permutation.getInt("cost")==0 && new JSONArray(pa).similar(permutation.getJSONArray("source"))
                    && new JSONArray(pb).similar(permutation.getJSONArray("target")),"Permutation/action coordinate conflict");
        }
        if(permutation!=null && permutation.has("sourcePresentation")) {
            require(permutation.getString("admission").equals("INDEPENDENT_TYPED_PREFIX_PRESENTATION"),"Presentation law");
            a.checkPresentation(pa,sourceBase,certified,permutation.getJSONObject("sourcePresentation"), declarations + parameterCost == 0);
            b.checkPresentation(pb,targetBase,certified,permutation.getJSONObject("targetPresentation"), declarations + parameterCost == 0);
        } else {
            a.checkGlobalPermutation(new JSONArray(a.globalPermutation(pa, sourceBase)));
            b.checkGlobalPermutation(new JSONArray(b.globalPermutation(pb, targetBase)));
        }
        if(!certified && arm.has("selectedGroupedDeclarationPermutation")) {
            var selectedOrder=arm.getJSONObject("selectedGroupedDeclarationPermutation");
            require(permutation!=null && selectedOrder.getJSONArray("source").similar(permutation.getJSONArray("source"))
                    && selectedOrder.getJSONArray("target").similar(permutation.getJSONArray("target")),
                    "Selected grouped permutation/action linkage");
        }
        if(certified) {
            a.checkGlobalPermutation(arm.getJSONObject("selectedDeclarationPermutation").getJSONArray("left"));
            b.checkGlobalPermutation(arm.getJSONObject("selectedDeclarationPermutation").getJSONArray("right"));
            var effective=arm.getJSONObject("declarationSlice").getJSONObject("selectedDeclarationPermutation");
            require(Arrays.equals(a.globalPermutation(pa, sourceBase),ints(effective.getJSONArray("left")))
                    && Arrays.equals(b.globalPermutation(pb, targetBase),ints(effective.getJSONArray("right"))),"Effective declaration permutation linkage");
        }
        // The supplemental joint link above is still checked, but is not the
        // program chosen by the numeric evaluation. Compare that native program.
        var actions=nativeDeclarationActions(a,b,arm,certified,sourceBase,targetBase);
        flatten(matrix.getJSONObject("derivation"),"$","$",ap,bp,actions,new int[]{2048},0);
        return actions;
    }

    private static JSONArray nativeDeclarationActions(Endpoint a,Endpoint b,JSONObject arm,boolean certified,
            List<Integer> sourceBase, List<Integer> targetBase) {
        var programs=arm.getJSONArray("nativeDeclarationPrograms");
        require(programs.length()==(certified?2:1),"Native declaration component coverage");
        var actions = new JSONArray();
        boolean hasParameters = !a.params.isEmpty() || !b.params.isEmpty();
        if (!certified) require(arm.has("nativeParameterProgram") == hasParameters, "Unexpected or missing parameter program");
        int parameterCost = 0;
        if (certified || hasParameters) {
            var paramProgram = certified ? programs.getJSONObject(0) : arm.getJSONObject("nativeParameterProgram");
            var source = certified ? a.certParams : FixedParameterContext.atoms(a.source);
            var target = certified ? b.certParams : FixedParameterContext.atoms(b.source);
            int expected = a.parameterGaps ? CanonicalDistance.originalDeclarationMinimum(a.params, b.params) : 0;
            parameterCost = DeclarationReplay.execute(source, target, paramProgram);
            require(parameterCost == expected, "Native parameter actions");
            var moves = paramProgram.getJSONArray("operations");
            for (int i = 0; i < moves.length(); i++) {
                var op = moves.getJSONObject(i);
                int left = op.getInt("leftIndex"), right = op.getInt("rightIndex");
                String kind = op.getString("kind");
                int cost = op.getInt("cost");
                actions.put(new JSONObject().put("stage", "declaration").put("role", "parameter").put("kind", kind)
                        .put("source", left < 0 ? JSONObject.NULL : left).put("target", right < 0 ? JSONObject.NULL : right)
                        .put("cost", cost).put("sourceTuple", left < 0 ? JSONObject.NULL : new JSONArray(source.get(left).tuple()))
                        .put("targetTuple", right < 0 ? JSONObject.NULL : new JSONArray(target.get(right).tuple())));
            }
        }
        var receipt=programs.getJSONObject(certified?1:0);
        var as=a.atoms(receipt.getJSONArray("source"),certified); var bs=b.atoms(receipt.getJSONArray("target"),certified);
        require(parameterCost + DeclarationReplay.execute(as,bs,receipt)==arm.getInt("quantifierDistance"),"Native declaration charge");
        var pa=a.permutation(as, certified, sourceBase); var pb=b.permutation(bs, certified, targetBase);
        if (a.coScoped) {
            require(identity(pa) && identity(pb), "Native co-scoped declaration order differs from its chosen presentation");
            var moves = receipt.getJSONArray("operations");
            require(moves.length() == Math.max(as.size(), bs.size()), "Native co-scoped declaration coverage");
            for (int i = 0; i < moves.length(); i++) {
                var move = moves.getJSONObject(i);
                require(move.getInt("leftIndex") == (i < as.size() ? i : -1)
                                && move.getInt("rightIndex") == (i < bs.size() ? i : -1),
                        "Native co-scoped declaration program must execute the selected links and one-sided suffix");
            }
        }
        if(certified) {
            var selected=arm.getJSONObject("selectedDeclarationPermutation");
            require(Arrays.equals(a.globalPermutation(pa, sourceBase),ints(selected.getJSONArray("left")))
                    && Arrays.equals(b.globalPermutation(pb, targetBase),ints(selected.getJSONArray("right"))),"Native selected declaration order");
            a.checkGlobalPermutation(selected.getJSONArray("left")); b.checkGlobalPermutation(selected.getJSONArray("right"));
        } else {
            var selected=arm.optJSONObject("selectedGroupedDeclarationPermutation");
            require(selected==null?identity(pa)&&identity(pb):new JSONArray(pa).similar(selected.getJSONArray("source"))
                    && new JSONArray(pb).similar(selected.getJSONArray("target")),"Native selected declaration order");
            a.checkGlobalPermutation(new JSONArray(a.globalPermutation(pa, sourceBase))); b.checkGlobalPermutation(new JSONArray(b.globalPermutation(pb, targetBase)));
        }
        var an=as.stream().map(x->a.name(x,certified)).toList(); var bn=bs.stream().map(x->b.name(x,certified)).toList();
        actions.put(new JSONObject().put("stage","declarationPermutation").put("cost",0)
                .put("source",new JSONArray(an.stream().map(a::ordinal).toList()))
                .put("target",new JSONArray(bn.stream().map(b::ordinal).toList())));
        for(Object item:receipt.getJSONArray("operations")) {
            var op=(JSONObject)item;int i=op.getInt("leftIndex"),j=op.getInt("rightIndex");
            actions.put(new JSONObject().put("stage","declaration").put("kind",op.getString("kind")).put("cost",op.getInt("cost"))
                    .put("source",i<0?JSONObject.NULL:a.ordinal(an.get(i))).put("target",j<0?JSONObject.NULL:b.ordinal(bn.get(j)))
                    .put("sourceTuple",i<0?JSONObject.NULL:new JSONArray(as.get(i).tuple()))
                    .put("targetTuple",j<0?JSONObject.NULL:new JSONArray(bs.get(j).tuple())));
        }
        return actions;
    }

    private static final class Endpoint {
        final Canonical.Prepared normalized;
        final NormalForm source,comparison;
        final CanonicalDistance.Prepared fast;
        final RepairView view;
        final Phase phase;
        final TheoryAlloyAdapter.Result evidence;
        final List<QuantiVar> qs, params;
        final List<DeclarationReplay.Atom> certParams;
        final List<Integer> base;
        final boolean coScoped;
        final boolean sourceOrdered;
        final boolean sourceGapped;
        final boolean parameterGaps;
        final boolean guardedCarriers;
        private record ProjectedMembership(String path, EGraphNode originalRead) { }
        final Map<EGraphNode,List<ProjectedMembership>> membershipPaths = new IdentityHashMap<>();
        final List<DeclarationReplay.Atom> fastAtoms,certAtoms;
        final Map<String,Integer> ordinals=new HashMap<>();
        final Map<Long,EGraphNode> originalVariables=new HashMap<>();
        final Map<Long,EGraphNode> originalCalls=new HashMap<>();
        final Map<Long,EGraphNode> originalConstants=new HashMap<>();
        final ClosedCallEvidence closedCalls;
        final BoundCallEvidence boundCalls;
        final LocalOwnerCorrespondence localOwners;
        final Set<EGraphNode> scopedCalls=Collections.newSetFromMap(new IdentityHashMap<>());
        final Map<EGraphNode,List<Integer>> nullaryCalls=new IdentityHashMap<>();
        final List<TypedEqualityCertificate> constructionRoots=new ArrayList<>();
        final Map<String,Node> selectedNodes=new HashMap<>();
        final Map<String,EGraphNode> selectedFastNodes=new HashMap<>();
        final Set<EGraphNode> selectedFastAlternativeNodes=
                Collections.newSetFromMap(new IdentityHashMap<>());
        final JSONArray selections=new JSONArray();
        JSONArray fastSelections=new JSONArray();
        boolean fastSelectionMapped=true;
        final JSONArray nonForcedOccurrenceClasses=new JSONArray();
        final String commitment;
        Endpoint(Canonical.Prepared normalized, CanonicalDistance.MultiplicityOrder order, boolean guarded, boolean parameterGaps) {
            this.parameterGaps = parameterGaps;
            coScoped = order == CanonicalDistance.MultiplicityOrder.COSCOPED;
            guardedCarriers = guarded;
            sourceOrdered = order == CanonicalDistance.MultiplicityOrder.SOURCE_ORDERED;
            sourceGapped = order == CanonicalDistance.MultiplicityOrder.SOURCE_GAPPED;
            this.normalized=normalized;
            supported(normalized.normalizedForms().size()==1,"MULTIPHASE_UNSUPPORTED");
            source=normalized.normalizedForms().get(0);
            supported(source.getTemporalOp()==NormalForm.TemporalOp.NONE && source.getTemporalChildren().isEmpty(),"TEMPORAL_SCOPE_UNSUPPORTED");
            params = source.getParams();
            supported((params.isEmpty() || coScoped || parameterGaps || FixedParameterContext.parameterOnly(source)) && source.getInheritedQuantiVars().isEmpty()
                    && source.getPhaseLocalBindingImports().isEmpty(),"PARAMETER_OR_IMPORTED_SCOPE_UNSUPPORTED");
            qs=source.getMatrixQuantiVars(); supported(sourceOrdered || coScoped || qs.size()<=MAX_BINDINGS,"BINDER_BUDGET");
            supported(source.getLocalQuantiVars().size()<=MAX_NODES,"LOCAL_METADATA_BUDGET");
            supported(order != CanonicalDistance.MultiplicityOrder.UNSUPPORTED_MIXED || !normalized.hasMixedMultiplicityPrefix(),
                    "MIXED_MULTIPLICITY_ORDER_UNSUPPORTED");
            closedCalls=ClosedCallEvidence.from(source);
            boundCalls=BoundCallEvidence.forReplay(source);
            fast=CanonicalDistance.prepare(normalized.normalizedForms());comparison=fast.comparisonForms().get(0);
            localOwners=LocalOwnerCorrespondence.check(source,comparison.getMatrixEGraph());
            scopedCalls.addAll(FastLocalPaidScope.checkedCalls(source));
            scopedCalls.addAll(FastLocalPaidScope.checkedCalls(comparison));
            // The source/typed-slot proof also covers calls with prefix-only scope.
            scopedCalls.addAll(LocalOwnerCorrespondence.check(source,source.getMatrixEGraph()).checkedCalls());
            scopedCalls.addAll(localOwners.checkedCalls());
            census(source.getCertificationMatrixEGraph(),new int[]{MAX_NODES},0,true);
            census(source.getMatrixEGraph(),new int[]{MAX_NODES},0,false);
            for(int i=0;i<qs.size();i++) {
                var q=qs.get(i);require(q.isFrozenForCertification(),"Mutable original binder");
                supported(q.getExactAlloyType()!=null && q.getExactAlloyType().hasParserAuthenticatedAncestry(),"BINDER_TYPE_AUTHORITY_UNSUPPORTED");
                require(ordinals.put(q.getName(),i)==null,"Repeated original binder name");
            }
            evidence=TheoryAlloyAdapter.adapt(normalized.normalizedForms(),normalized.semanticProfile());
            evidence.requireRepairProjectionSources(normalized.normalizedForms());
            view=RepairProjection.project(evidence,normalized.normalizedForms()); phase=view.phases().get(0);
            var artifact=evidence.semanticArtifact();
            for(var call:originalCalls.values()) {
                var metadata=CallMetadata.require(call);
                var premises=artifact.callOccurrenceCertificates().stream()
                        .filter(c->c.occurrenceId()==metadata.occurrenceId()).toList();
                require(premises.size()==1,"Missing original call premise");
                var premise=premises.get(0);
                require(premise.qualifiedCallee().equals(metadata.identity())
                        && premise.sourceName().equals(metadata.sourceName()) && premise.kind().equals(metadata.kind())
                        && premise.declaredArity()==metadata.arity() && premise.arityAuthority()==metadata.authority()
                        && premise.sourceEndpoint().operator().outputType().equals(AlloyTypeBridge.graphType(call.getExactAlloyType())),
                        "Original call/type/premise correspondence");
            }
            List<TypedEqualityCertificate> roots=new ArrayList<>();roots.addAll(artifact.flatConstructions());roots.addAll(artifact.containerConstructions());
            roots.addAll(artifact.dependentChainConstructions());roots.addAll(artifact.guardedJoinConstructions());roots.addAll(artifact.binderOccurrenceCertificates());
            supported(roots.size()<=2048,"CERTIFICATE_BUDGET");for(var proof:roots)CertificateVerifier.verify(proof);
            constructionRoots.addAll(roots);
            for(var proof:evidence.phaseBinderDescriptors().get(0).automorphisms().generatorCertificates())CertificateVerifier.verify(proof);
            supported(phase.bindings().size()==qs.size()+params.size(),"NONPREFIX_BINDING_UNSUPPORTED");
            certParams = QuotientRepairDistance.diagnosticParameterAtoms(view);
            require(certParams.size() == params.size(), "Projected parameter coverage");
            var fastParams = FixedParameterContext.atoms(source);
            for (int i = 0; i < params.size(); i++) {
                var binding = phase.bindings().get(i);
                require(binding.role() == BindingRole.PARAMETER && binding.ordinal() == i
                        && binding.originalBinding() == params.get(i) && binding.ownerPhase() == -1
                        && binding.ownerContext().isEmpty() && binding.declaration().dependencies().isEmpty()
                        && certParams.get(i).tuple().equals(fastParams.get(i).tuple()), "Foreign projected parameter or type");
            }
            certAtoms=new ArrayList<>(Collections.nCopies(qs.size(),null));
            var canonicalSlots=new HashSet<Integer>();
            for(int i=params.size();i<phase.bindings().size();i++) {
                var binding=phase.bindings().get(i);var d=binding.declaration();
                supported(binding.role()==BindingRole.MATRIX && binding.ownerPhase()==0 && binding.ownerContext().isEmpty()
                        && d.dependencies().isEmpty(),"BINDING_LAYOUT_UNSUPPORTED");
                int ordinal=binding.ordinal();require(ordinal>=0 && ordinal<qs.size() && certAtoms.get(ordinal)==null,"Binder ordinal coverage");
                var q=qs.get(ordinal);
                var coordinate=evidence.phaseBinderDescriptors().get(0).coordinates().get(evidence.phaseSourceCoordinates().get(0).get(ordinal));
                require(binding.coordinate()==evidence.phaseSourceCoordinates().get(0).get(ordinal)
                        && canonicalSlots.add(binding.coordinate()),"Original ordinal/canonical-slot correspondence");
                // Unary binder slots use AlloyCarrier(T), while literal matrix
                // nodes use relation types. Compare each to its own authority.
                require(d.quantifier().equals(q.getQuantifier().name()) && d.cardinality().equals(q.getCardinality().name())
                        && coordinate.quantifier().equals(q.getQuantifier().name()) && coordinate.multiplicity().equals(q.getCardinality().name())
                        && Objects.equals(d.observationType(),coordinate.type()) && Objects.equals(d.observationDomain(),coordinate.domain()),
                        "Source/binder/type correspondence");
                String occurrence=new JSONArray().put(false).put(0).put(binding.ownerContext()).put(binding.coordinate()).put(ordinal).toString();
                String admission=new JSONArray().put(d.certifiedDomain()).put(d.exchangeClass()).put(new JSONArray(d.dependencies()))
                        .put(String.valueOf(d.observationType())).put(String.valueOf(d.observationDomain())).toString();
                certAtoms.set(ordinal,new DeclarationReplay.Atom(occurrence,List.of(d.quantifier(),d.type(),d.cardinality(),Integer.toString(d.disjointnessClass())),admission));
            }
            fastAtoms=CanonicalDistance.diagnosticDeclarationAtoms(source);base=CanonicalDistance.diagnosticDeclarationOrder(source,order);
            projectedCensus(phase.matrix(),new int[]{MAX_NODES},0);
            census(comparison.getMatrixEGraph(),new int[]{MAX_NODES},0,false);
            var ids=new JSONArray();for(var q:qs)ids.put(new JSONArray().put(q.getId()).put(q.getName()).put(q.getBindingPath()).put(q.getExactAlloyType().stableString()));
            for (var q : params) ids.put(new JSONArray().put("parameter").put(q.getId()).put(q.getName())
                    .put(q.getBindingPath()).put(q.getExactAlloyType().stableString()));
            commitment=hash(new JSONArray().put(source.getCertificationMatrixEGraph().getSourceOccurrenceLineage()).put(ids)
                    .put(new TreeSet<>(originalVariables.keySet())).toString());
        }
        private void census(EGraphNode n,int[] budget,int depth,boolean original) {
            census(n,budget,depth,original,List.of());
        }
        private void census(EGraphNode n,int[] budget,int depth,boolean original,List<Integer> branch) {
            supported(n!=null && depth<=MAX_DEPTH && --budget[0]>=0,"ENDPOINT_BUDGET");
            supported(n.getChildren().size()<=MAX_NODES,"ENDPOINT_BUDGET");
            supported(n.getOpcode()!=EGraphNode.Opcode.REF,"REFERENCE_OR_CALL_UNSUPPORTED");
            if(n.getOpcode()==EGraphNode.Opcode.CALL) {
                boolean nullary=source.getLocalQuantiVars().isEmpty() && closedCalls.admitsNullary(n,branch);
                supported(scopedCalls.contains(n) || source.getLocalQuantiVars().isEmpty()
                        && ((original?ClosedCallEvidence.closed(n):closedCalls.admits(n))
                            || boundCalls.admits(n) || nullary),"CLOSED_CALL_SOURCE_UNSUPPORTED");
                if(nullary)nullaryCalls.put(n,branch);
                if(original) {
                    originalCalls.put(n.getSourceOccurrenceLineage(),n);
                    supported(originalCalls.size()<=64,"CLOSED_CALL_COUNT_BUDGET");
                }
            }
            if(original && n.getOpcode()==EGraphNode.Opcode.VARIABLE) {
                var prior=originalVariables.putIfAbsent(n.getSourceOccurrenceLineage(),n);
                supported(prior==null || Objects.equals(prior.getAlphaName(),n.getAlphaName()),"AMBIGUOUS_SOURCE_LINEAGE");
            }
            if(original && n.getOpcode()==EGraphNode.Opcode.CONSTANT)originalConstants.put(n.getSourceOccurrenceLineage(),n);
            for(int i=0;i<n.getChildren().size();i++) {
                var next=new ArrayList<>(branch);next.add(i);
                census(n.getChildren().get(i),budget,depth+1,original,List.copyOf(next));
            }
        }

        JSONObject trace(Map<String,String> paths) {
            var keys=new TraceKeys();var proofs=new JSONArray();var pending=new ArrayDeque<TypedEqualityCertificate>(constructionRoots);
            var ids=new IdentityHashMap<TypedEqualityCertificate,Integer>();
            for(var root:constructionRoots)if(!ids.containsKey(root))ids.put(root,ids.size());
            var seen=Collections.newSetFromMap(new IdentityHashMap<TypedEqualityCertificate,Boolean>());
            while(!pending.isEmpty()) {
                var proof=pending.remove();if(!seen.add(proof))continue;
                supported(seen.size()<=2048,"CERTIFICATE_BUDGET");var premises=new JSONArray();
                for(var premise:proof.premises()){if(!ids.containsKey(premise))ids.put(premise,ids.size());premises.put(ids.get(premise));pending.add(premise);}
                proofs.put(new JSONObject().put("id",ids.get(proof)).put("category",proof.category()).put("premises",premises)
                        .put("sourceEndpoint",keys.id(proof.leftEndpoint().structuralKey(),0))
                        .put("constructedEndpoint",keys.id(proof.rightEndpoint().structuralKey(),0))
                        .put("proof",keys.id(proof.structuralKey(),0)));
            }
            var calls=new JSONArray();for(var c:evidence.semanticArtifact().callOccurrenceCertificates())calls.put(new JSONObject()
                    .put("occurrence",c.occurrenceId()).put("sourcePath",c.sourcePath()).put("callee",c.qualifiedCallee())
                    .put("authority",c.arityAuthority()).put("typedEndpoint",keys.id(c.sourceEndpoint().structuralKey(),0)));
            var bindings=new JSONArray();int vectorIndex=0;for(var b:phase.bindings())bindings.put(new JSONObject().put("bindingVectorIndex",vectorIndex++).put("canonicalSlotCoordinate",b.coordinate())
                    .put("ordinal",b.ordinal()).put("phase",b.ownerPhase()).put("context",b.ownerContext()).put("path",b.bindingPath())
                    .put("role",b.role()).put("dependencies",b.declaration().dependencies())
                    .put("type",String.valueOf(b.declaration().observationType())).put("domain",String.valueOf(b.declaration().observationDomain())));
            var nodes=new JSONArray();traceNodes(comparison.getMatrixEGraph(),"$",paths,nodes,new int[]{MAX_NODES},0);
            var trace=new JSONObject().put("originalEndpointCommitment",commitment).put("phase",0).put("bindings",bindings)
                    .put("localOwnerCorrespondence",localOwners.json())
                    .put("constructionProofs",proofs).put("callPremises",calls).put("structuralKeys",keys.rows)
                    .put("structuralKeyWork",keys.accounting()).put("matrixEndpoints",nodes)
                    .put("proofsCheckedInProcess",true).put("constructionIsNotRepair",true).put("wireReplayChecked",false);
            var dedup=fast.fastSetDeduplications();
            if(dedup.length()>0)trace.put("fastSetDeduplications",dedup);
            return trace;
        }
        private void traceNodes(EGraphNode n,String path,Map<String,String> paths,JSONArray rows,int[] budget,int depth) {
            supported(--budget[0]>=0&&depth<=MAX_DEPTH,"ENDPOINT_BUDGET");
            var row=new JSONObject().put("fastPath",path).put("certifiedPath",Objects.requireNonNull(paths.get(path)))
                    .put("sourceOccurrenceLineage",n.getSourceOccurrenceLineage()).put("typedCoordinateHead",fastHead(n))
                    .put("sourceName",String.valueOf(n.getSourceName())).put("alphaName",String.valueOf(n.getAlphaName()));
            if(LocalOwnerCorrespondence.declaration(n)&&n.getOpcode()!=EGraphNode.Opcode.GENERICRELDECL)
                row.put("structuralDeclaration",localOwners.structuralOrigin(n).evidence());
            if(n.getOpcode()==EGraphNode.Opcode.VARIABLE){var v=originalVariables.get(n.getSourceOccurrenceLineage());
                var bindings=new ArrayList<>(qs);bindings.addAll(params);bindings.addAll(source.getLocalQuantiVars());
                var owners=bindings.stream().filter(q->q.getName().equals(v.getAlphaName())).toList();require(owners.size()==1,"Original trace owner");var q=owners.get(0);
                row.put("originalAlpha",v.getAlphaName()).put("originalType",v.getExactAlloyType().stableString())
                        .put("originalOwner",q.getBindingPath()).put("originalSlot",q.getDeBruijnKey());}
            rows.put(row);var cs=FastChainGeometry.children(n);for(int i=0;i<cs.size();i++)traceNodes(cs.get(i),path+"/"+i,paths,rows,budget,depth+1);
        }
        boolean ownsOuter(String name) { return ordinals.containsKey(name) || params.stream().anyMatch(q -> q.getName().equals(name)); }
        int ordinal(String name) { Integer i=ordinals.get(name); require(i!=null,"Foreign outer variable"); return i; }
        int coordinate(String name) {
            for (int i = 0; i < params.size(); i++) if (name.equals(params.get(i).getName())) return i;
            int ordinal=ordinal(name);
            // Node.bindingIndex and selected mappings address the binding
            // vector, not the descriptor's independently canonicalized slot.
            for(int i=params.size();i<phase.bindings().size();i++)if(phase.bindings().get(i).ordinal()==ordinal)return i;
            throw new IllegalArgumentException("Missing original binding vector index");
        }
        String name(int coordinate) { require(coordinate>=0 && coordinate<phase.bindings().size(),"Foreign binding coordinate");return coordinate < params.size() ? params.get(coordinate).getName() : qs.get(phase.bindings().get(coordinate).ordinal()).getName(); }
        String name(DeclarationReplay.Atom atom,boolean certified) {
            var originals=certified?certAtoms:fastAtoms;int ordinal=originals.indexOf(atom);require(ordinal>=0,"Foreign declaration atom");return qs.get(ordinal).getName();
        }
        List<DeclarationReplay.Atom> atoms(JSONArray rows,boolean certified) {
            var originals=certified?certAtoms:fastAtoms;require(rows.length()==originals.size(),"Original declaration coverage");
            var result=new ArrayList<DeclarationReplay.Atom>();var seen=new HashSet<Integer>();
            for(Object item:rows) {
                var row=(JSONObject)item;int found=-1;
                for(int i=0;i<originals.size();i++) if(originals.get(i).json().similar(row)) { require(found<0,"Ambiguous declaration atom");found=i; }
                require(found>=0 && seen.add(found),"Substituted source/type/owner declaration");result.add(originals.get(found));
            }
            return result;
        }
        // The authenticated membership must be present in both selected geometries.
        // A whole-subtree insert/delete pays for its descendants in one action.
        void bindDomainGuards(String side, JSONArray fastActions,
                JSONArray certifiedActions, JSONArray evidence) {
            var originalSlots = GuardedDomainCarriers.slots(source, sourceOrdered || sourceGapped || coScoped);
            for (Object entry : GuardedDomainCarriers.slots(comparison, sourceOrdered || sourceGapped || coScoped)) {
                var slot = (JSONObject) entry;
                var issued = originalSlots.getJSONObject(slot.getInt("ordinal"));
                if (coScoped) {
                    require(issued.getString("kind").equals(slot.getString("kind"))
                            && issued.getJSONArray("ownerOrdinals").similar(slot.getJSONArray("ownerOrdinals"))
                            && issued.getLong("declarationOccurrence") == slot.getLong("declarationOccurrence")
                            && issued.getLong("variableOccurrence") == slot.getLong("variableOccurrence"),
                            "Co-scoped projected guard changed its original declaration or owners");
                }
                if (!slot.getString("kind").equals("matrix-membership")) continue;
                var guard = GuardedDomainCarriers.guardAt(comparison, slot);
                var paths = membershipPaths.get(guard);
                supported(paths != null && paths.size() == 1, "DECLARATION_GUARD_REPRESENTATION_UNSUPPORTED");
                var original = GuardedDomainCarriers.guardAt(source, issued);
                if (coScoped) require(original.getSourceOccurrenceLineage() == guard.getSourceOccurrenceLineage()
                        && original.getChildren().get(0).getSourceOccurrenceLineage()
                                == guard.getChildren().get(0).getSourceOccurrenceLineage(),
                        "Co-scoped guard or owned read changed occurrence");
                supported(paths.get(0).originalRead() == original.getChildren().get(0), "DECLARATION_GUARD_PROJECTION_UNSUPPORTED");
                var path = paths.get(0).path();
                evidence.put(new JSONObject().put("side", side).put("ordinal", slot.getInt("ordinal"))
                        .put("ownerOrdinals", slot.getJSONArray("ownerOrdinals")).put("occurrence", slot.getLong("occurrence"))
                        .put("matrixPath", path).put("fastAction", coveringGuardAction(fastActions, side, path))
                        .put("certifiedAction", coveringGuardAction(certifiedActions, side, path)));
            }
        }

        private static int coveringGuardAction(JSONArray actions, String side, String guardPath) {
            int found = -1;
            for (int i = 0; i < actions.length(); i++) {
                var row = actions.getJSONObject(i);
                if (!row.getString("stage").equals("matrix") || row.isNull(side)) continue;
                String path = row.getString(side);
                boolean subtree = row.getString("kind").equals(side.equals("source") ? "delete" : "insert");
                if (guardPath.equals(path) || subtree && guardPath.startsWith(path + "/")) {
                    require(found < 0, "Declaration guard covered twice");
                    found = i;
                }
            }
            require(found >= 0, "Declaration guard missing from the selected matrix program");
            return found;
        }

        void checkBindingContext(JSONArray supplied, boolean certified) {
            var expected = certified ? QuotientRepairDistance.traceBindingContexts(view) : CanonicalDistance.traceBindingContexts(fast);
            // Compare the serialized representation used in receipts, including enum-valued fields.
            require(supplied != null && new JSONArray(expected.toString()).similar(new JSONArray(supplied.toString())),
                    "Source binding context differs from the prepared endpoint");
        }
        int[] permutation(List<DeclarationReplay.Atom> rows,boolean certified, List<Integer> base) {
            int[] result=new int[rows.size()];for(int i=0;i<result.length;i++)result[i]=base.indexOf(ordinal(name(rows.get(i),certified)));
            if (sourceOrdered || sourceGapped) require(identity(result), "Source binder order changed");
            return result;
        }
        void checkPresentation(int[] order,List<Integer> base,boolean certified,JSONObject wire,boolean unchanged) {
            var bindings=new ArrayList<Binding>();var identities=new ArrayList<String>();
            for(int original:base) {
                String name=qs.get(original).getName();int index=coordinate(name);
                bindings.add(phase.bindings().get(index));
                identities.add(certified?Integer.toString(index):name);
            }
            var expected=DeclarationPresentation.evidence(bindings,identities,order,unchanged);
            require(expected.similar(wire),"Substituted typed presentation/source evidence");
        }
        int[] globalPermutation(int[] order, List<Integer> base) {
            int[] result=java.util.stream.IntStream.range(0,phase.bindings().size()).toArray();for(int i=0;i<qs.size();i++)result[coordinate(qs.get(base.get(i)).getName())]=coordinate(qs.get(base.get(order[i])).getName());return result;
        }
        void checkGlobalPermutation(JSONArray raw) {
            int[] p=ints(raw);require(p.length==phase.bindings().size(),"Permutation coverage");
            var descriptor=evidence.phaseBinderDescriptors().get(0);var coordinates=evidence.phaseSourceCoordinates().get(0);
            var map=new LinkedHashMap<TypedSlot,TypedSlot>();for(var slot:descriptor.boundContext())map.put(slot,slot);
            var seen=new HashSet<Integer>();
            for(int i=0;i<p.length;i++) {
                require(p[i]>=0 && p[i]<p.length && seen.add(p[i]),"Nonbijective declaration permutation");
                if (i < params.size()) {
                    require(p[i] == i, "Declaration permutation moved a positional parameter");
                    continue;
                }
                require(p[i] >= params.size(), "Declaration permutation captured a parameter");
                var from=descriptor.coordinates().get(coordinates.get(ordinal(name(i)))).canonicalSlot();
                var to=descriptor.coordinates().get(coordinates.get(ordinal(name(p[i])))).canonicalSlot();map.put(from,to);
            }
            var permutation=TypedPermutation.of(descriptor.boundContext(),map);
            require(descriptor.automorphisms().contains(permutation),"Unadmitted source permutation");
            CertificateVerifier.verify(descriptor.automorphisms().derivationFor(descriptor,permutation));
        }
        String fastHead(EGraphNode n) {
            if(n.getOpcode()==EGraphNode.Opcode.VARIABLE) {
                var original=originalVariables.get(n.getSourceOccurrenceLineage());require(original!=null,"Missing variable source occurrence");
                require(original.getExactAlloyType()!=null && original.getExactAlloyType().sameOccurrenceEvidenceAs(n.getExactAlloyType()),"Foreign variable type occurrence");
                String name=original.getAlphaName();
                for (int i = 0; i < params.size(); i++) if (params.get(i).getName().equals(name)) {
                    require(!n.hasComparisonLocalCoordinate() && name.equals(n.getAlphaName())
                            && params.get(i).getExactAlloyType().sameOccurrenceEvidenceAs(original.getExactAlloyType()),
                            "Parameter reference captured or retyped");
                    return "VARIABLE/outer:" + i;
                }
                if(ordinals.containsKey(name)) {
                    require(qs.get(ordinal(name)).getExactAlloyType().equals(original.getExactAlloyType()),"Original bound occurrence type");
                    require(!n.hasComparisonLocalCoordinate() && name.equals(n.getAlphaName()),"Outer/local capture");return "VARIABLE/outer:"+coordinate(name);
                }
                var locals=source.getLocalQuantiVars().stream().filter(q->q.getName().equals(name)).toList();
                require(locals.size()==1 && locals.get(0).getExactAlloyType().equals(original.getExactAlloyType()),"Missing local owner/type");String key=locals.get(0).getDeBruijnKey();
                var matcher=java.util.regex.Pattern.compile("local#([0-9]+)#([0-9]+):.*").matcher(key);
                require(matcher.matches(),"Local scope coordinate");String lexical=matcher.group(1)+":"+matcher.group(2);
                require(n.hasComparisonLocalCoordinate() && ("@fast-local:"+lexical).equals(n.getAlphaName()),"Local owner coordinate capture");
                return "VARIABLE/local:"+lexical;
            }
            if(LocalOwnerCorrespondence.declaration(n)&&n.getOpcode()!=EGraphNode.Opcode.GENERICRELDECL){
                localOwners.structuralOrigin(n);
                return n.getOpcode()+"/identity=;structure=certified-local-declaration";
            }
            String identity=switch(n.getOpcode()) {
                case CALL -> {require(scopedCalls.contains(n)||closedCalls.admits(n)||boundCalls.admits(n)
                        || nullaryCalls.containsKey(n)&&closedCalls.admitsNullary(n,nullaryCalls.get(n)),"Foreign original call");yield CallMetadata.semanticKey(n);}
                case GLOBALBINDING -> n.getSemanticIdentity()==null?n.getSourceName():n.getSemanticIdentity();
                case CONSTANT -> {
                    // Only a nonidentity label translation needs this original
                    // atom premise. Constructed Boolean constants already use
                    // the same label in both paths and keep their proof route.
                    if(n.getSemanticIdentity()!=null && !n.getSemanticIdentity().equals(n.getSourceName())) {
                      var original=originalConstants.get(n.getSourceOccurrenceLineage());
                      require(original!=null && Objects.equals(original.getSourceName(),n.getSourceName())
                            && Objects.equals(original.getSemanticIdentity(),n.getSemanticIdentity())
                            && original.getMetatype()==n.getMetatype()
                            && original.getExactAlloyType()!=null && original.getExactAlloyType().sameOccurrenceEvidenceAs(n.getExactAlloyType()),
                            "Foreign constant source/type/identity");
                    }
                    // RepairProjection's constant payload uses the source atom,
                    // while Fast's cost label retains its semantic identity.
                    yield n.getSourceName()==null?"":n.getSourceName();
                }
                default -> "";
            };
            supported(n.getOpcode()==EGraphNode.Opcode.GENERICRELDECL || n.getMetatype()==EGraphNode.Metatype.BOOLEAN
                    || n.getExactAlloyType()!=null,"LITERAL_TYPE_AUTHORITY_UNSUPPORTED");
            GraphType type=n.getOpcode()==EGraphNode.Opcode.GENERICRELDECL?null:
                    n.getMetatype()==EGraphNode.Metatype.BOOLEAN?GraphType.BOOL:AlloyTypeBridge.graphType(n.getExactAlloyType());
            String payload="identity="+identity+(n.getOpcode()==EGraphNode.Opcode.GENERICRELDECL?";structure=certified-local-declaration":";type="+type);
            supported(payload.length()<=16384,"HEAD_BUDGET");return n.getOpcode()+"/"+payload;
        }
        /** Head of an exact selected owner-local representative. The selected
         * alpha coordinate is an authenticated permutation of the same source
         * occurrence; owner, lineage and type remain fixed. */
        String fastHead(EGraphNode n,String path) {
            EGraphNode selected=selectedFastNodes.get(path);
            if(selected!=null&&selected!=n&&n.getOpcode()==EGraphNode.Opcode.VARIABLE
                    &&selected.hasComparisonLocalCoordinate())
                return selectedLocalHead(selected);
            if(selectedFastAlternativeNodes.contains(n)
                    &&n.getOpcode()==EGraphNode.Opcode.VARIABLE&&n.hasComparisonLocalCoordinate())
                return selectedLocalHead(n);
            return fastHead(n);
        }
        private static String selectedLocalHead(EGraphNode node) {
            require(node.comparisonVariableSource()!=null
                    &&node.getSourceOccurrenceLineage()>0L,"Selected Fast source occurrence");
            var matcher=java.util.regex.Pattern.compile("@fast-local:([0-9]+):([0-9]+)").matcher(node.getAlphaName());
            require(matcher.matches(),"Selected Fast local coordinate");
            return "VARIABLE/local:"+matcher.group(1)+":"+matcher.group(2);
        }
    }

    /** DAG encoding avoids exponentially expanding repeated certificate keys.
     * The exact-key cache is consulted before recursive expansion, so an exact
     * hit reuses one materialized row without walking the duplicate subtree. */
    private static final class TraceKeys {
        private final StructuralKeyDag dag=new StructuralKeyDag(MAX_KEY_DEPTH,MAX_KEY_EQUALITY_COMPARISONS,new StructuralKeyDag.Budget() {
            long visits,units,bytes;
            @Override public void reference(StructuralKey key,int depth) {
                supported(++visits<=120_000,"RECEIPT_BUDGET");
            }
            @Override public void materialize(StructuralKey key) {
                units+=1L+key.children().size()+key.scalars().size();supported(units<=120_000,"RECEIPT_BUDGET");
                bytes+=key.tag().length();for(var scalar:key.scalars())bytes+=scalar.length();
                supported(bytes<=4_000_000,"RECEIPT_BUDGET");
            }
        });
        final JSONArray rows=dag.rows();
        int id(StructuralKey key,int depth) {
            try {return dag.intern(key,depth);}
            catch(StructuralKeyDag.Overflow overflow) {throw new Unsupported("RECEIPT_BUDGET");}
        }
        JSONObject accounting() {return dag.accounting();}
    }

    private static String certHead(Node n) {
        if(n.isVariable()) {
            if(n.bindingIndex()>=0)return "VARIABLE/outer:"+n.bindingIndex();
            String local=n.lexicalVariable();supported(local!=null && local.matches("@local\\[[0-9]+:[0-9]+\\]"),"LOCAL_LAYOUT_UNSUPPORTED");
            return "VARIABLE/local:"+local.substring(7,local.length()-1);
        }
        return n.operator()+"/"+n.semanticPayload();
    }
    private static void projectedCensus(Node n,int[] budget,int depth) {
        int size=projectedCensusSize(n,depth,new TraceResources());
        supported(size<=budget[0],"PROJECTED_ENDPOINT_BUDGET");
        budget[0]-=size;
    }
    private static int projectedCensusSize(Node n,int depth,TraceResources resources) {
        resources.spend(128);
        supported(n!=null && depth<=MAX_DEPTH && n.children().size()<=MAX_NODES,"PROJECTED_ENDPOINT_BUDGET");
        // Variable identity lives in bindingIndex/lexicalVariable, not payload.
        supported(n.semanticPayload()==null || n.semanticPayload().length()<=16384,"HEAD_BUDGET");
        resources.spend(8L*(n.children().size()+n.certifiedAlternatives().size())
                +2L*(n.semanticPayload()==null?0:n.semanticPayload().length()));
        int size=1;
        for(var c:n.children())size=Math.addExact(size,projectedCensusSize(c,depth+1,resources));
        // Alternatives replace a node; their children are not simultaneous.
        // Every stored branch is nevertheless checked and charged above.
        for(var c:n.certifiedAlternatives())size=Math.max(size,projectedCensusSize(c,depth+1,resources));
        return size;
    }
    private static void selectRepresentatives(Endpoint a,Endpoint b,JSONObject report) {
        var cert=report.getJSONObject("certified");
        if(!cert.has("phases"))return; // verify() reports the missing capture.
        var phases=cert.getJSONArray("phases");require(phases.length()==1,"Phase coverage");
        var edit=phases.getJSONObject(0).getJSONObject("receipt").getJSONObject("derivation");
        select(a,a.phase.matrix(),edit,true,"$",new int[]{MAX_NODES},0);
        select(b,b.phase.matrix(),edit,false,"$",new int[]{MAX_NODES},0);
        try{selectFast(a,a.comparison.getMatrixEGraph(),edit,true,"$",new int[]{MAX_NODES},0);}
        catch(SelectionGap gap){recordFastSelectionGap(a,gap);}
        try{selectFast(b,b.comparison.getMatrixEGraph(),edit,false,"$",new int[]{MAX_NODES},0);}
        catch(SelectionGap gap){recordFastSelectionGap(b,gap);}
    }
    private static void recordFastSelectionGap(Endpoint e,SelectionGap gap) {
        e.fastSelectionMapped=false;e.selectedFastNodes.clear();
        e.selectedFastAlternativeNodes.clear();e.fastSelections=new JSONArray().put(gap.detail);
        // A certified alternative with no Fast orbit at that node is a
        // representation difference already carried by the primary geometry.
        // A local orbit selection that cannot be authenticated is unresolved,
        // not a primary-only match.
        if(gap.detail.optInt("fastAlternatives",0)>0)
            throw new Unsupported("ENDPOINT_REPRESENTATION_UNSUPPORTED");
    }
    private static final class SelectionGap extends RuntimeException {
        final JSONObject detail;
        SelectionGap(JSONObject detail){this.detail=detail;}
    }
    private static void markFastAlternative(Endpoint e,EGraphNode chosen) {
        var pending=new java.util.ArrayDeque<EGraphNode>();pending.add(chosen);
        while(!pending.isEmpty()) {
            EGraphNode node=pending.remove();
            if(!e.selectedFastAlternativeNodes.add(node))continue;
            for(EGraphNode child:FastChainGeometry.children(node))pending.add(child);
        }
    }
    /** Replays the certified selected-representative indices on the Fast orbit. */
    private static void selectFast(Endpoint e,EGraphNode n,JSONObject d,boolean left,String path,int[] budget,int depth) {
        supported(--budget[0]>=0&&depth<=MAX_DEPTH,"SELECTION_BUDGET");
        if(!e.fastSelectionMapped)return;
        String kind=d.getString("kind");
        if(kind.equals("select")) {
            int index=d.getInt(left?"leftAlternative":"rightAlternative");
            var alternatives=e.fast.fastAlternatives(n);
            if(index>=0) {
                Node certified=e.selectedNodes.get(path);
                EGraphNode chosen=FastRepresentativeAuthentication.authenticate(n,certified,alternatives);
                if(chosen==null)throw new SelectionGap(new JSONObject().put("status","FAST_SELECTION_AUTHENTICATION_GAP")
                        .put("path",path).put("certifiedAlternativeIndex",index)
                        .put("fastAlternatives",alternatives.size())
                        .put("certifiedHead",certified==null?JSONObject.NULL:certHead(certified))
                        .put("fastHead",e.fastHead(n)));
                e.selectedFastNodes.put(path,chosen);
                markFastAlternative(e,chosen);
                e.fastSelections.put(new JSONObject().put("path",path)
                        .put("certifiedAlternativeIndex",index)
                        .put("authenticatedTypedSlotAction",true)
                        .put("slotAction",FastRepresentativeAuthentication.fastActionSignature(chosen))
                        .put("beforeHead",e.fastHead(n)).put("afterHead",e.fastHead(chosen,path)));
                selectFast(e,chosen,d.getJSONObject("selected"),left,path,budget,depth+1);
            } else selectFast(e,n,d.getJSONObject("selected"),left,path,budget,depth+1);
            return;
        }
        if(!kind.equals("node"))return;
        var fastChildren=FastChainGeometry.children(n);
        var seen=new HashSet<Integer>();
        for(Object value:d.getJSONArray("children")) {
            var edge=(JSONObject)value;int i=edge.getInt(left?"leftIndex":"rightIndex");if(i<0)continue;
            if(i>=fastChildren.size()||!seen.add(i))throw new SelectionGap(new JSONObject()
                    .put("status","FAST_SELECTION_STRUCTURE_GAP").put("path",path).put("child",i));
            selectFast(e,fastChildren.get(i),edge.getJSONObject("edit"),left,path+"/"+i,budget,depth+1);
        }
        if(seen.size()!=fastChildren.size())throw new SelectionGap(new JSONObject()
                .put("status","FAST_SELECTION_STRUCTURE_GAP").put("path",path)
                .put("seen",seen.size()).put("children",fastChildren.size()));
    }
    private static void select(Endpoint e,Node n,JSONObject d,boolean left,String path,int[] budget,int depth) {
        supported(--budget[0]>=0&&depth<=MAX_DEPTH,"SELECTION_BUDGET");
        if(d.getString("kind").equals("select")) {
            int index=d.getInt(left?"leftAlternative":"rightAlternative");var alternatives=n.certifiedAlternatives();
            require(alternatives.isEmpty()?index==-1:index>=0&&index<alternatives.size(),"Foreign selected representative");
            Node chosen=index<0?n:alternatives.get(index);
            if(index>=0){e.selectedNodes.put(path,chosen);e.selections.put(new JSONObject().put("path",path)
                    .put("alternative",index).put("constructionCost",0).put("remainingEditCost",d.getInt("cost"))
                    .put("beforeHead",certHead(n)).put("afterHead",certHead(chosen)));}
            select(e,chosen,d.getJSONObject("selected"),left,path,budget,depth+1);return;
        }
        if(!d.getString("kind").equals("node"))return;
        var seen=new HashSet<Integer>();
        for(Object value:d.getJSONArray("children")) {
            var edge=(JSONObject)value;int i=edge.getInt(left?"leftIndex":"rightIndex");if(i<0)continue;
            require(i<n.children().size()&&seen.add(i),"Selected representative child coverage");
            select(e,n.children().get(i),edge.getJSONObject("edit"),left,path+"/"+i,budget,depth+1);
        }
        require(seen.size()==n.children().size(),"Selected representative missing child");
    }
    private static void validateActionCoordinates(JSONArray actions) {
        for(Object item:actions) {
            require(item instanceof JSONObject,"Action object required");
            var action=(JSONObject)item;
            require(action.opt("stage") instanceof String,"Action stage required");
            require(action.opt("cost") instanceof Integer && action.getInt("cost")>=0,"Action charge required");
            String stage=action.getString("stage");
            require(Set.of("matrix","declaration","declarationPermutation").contains(stage),"Unknown action stage");
            for(String side:List.of("source","target")) {
                require(action.has(side),"Missing action coordinate"); Object value=action.get(side);
                switch(stage) {
                    case "matrix" -> require(value==JSONObject.NULL || value instanceof String path
                            && path.matches("\\$(/[0-9]+)*"),"Malformed matrix path");
                    case "declaration" -> require(value==JSONObject.NULL || value instanceof Integer ordinal && ordinal>=0,
                            "Declaration coordinate is not an ordinal");
                    case "declarationPermutation" -> {
                        require(value instanceof JSONArray && action.getInt("cost")==0,"Malformed permutation coordinate or charge");
                        for(Object ordinal:(JSONArray)value)require(ordinal instanceof Integer n && n>=0,"Permutation ordinal required");
                    }
                    default -> throw new AssertionError(stage);
                }
            }
        }
    }

    static JSONObject ambiguousAction(JSONArray sourceClasses,JSONArray targetClasses,JSONArray actions) {
        // Validate the entire sum type before any early ambiguity return.
        validateActionCoordinates(actions);
        for(int index=0;index<actions.length();index++) {
            var action=actions.getJSONObject(index);
            if(!action.getString("stage").equals("matrix"))continue;
            String source=action.isNull("source")?null:action.getString("source");
            String target=action.isNull("target")?null:action.getString("target");
            if(RepeatedOccurrenceGate.blocked(sourceClasses,"source",source)
                    ||RepeatedOccurrenceGate.blocked(targetClasses,"target",target))
                return new JSONObject().put("actionIndex",index)
                        .put("source",source==null?JSONObject.NULL:source)
                        .put("target",target==null?JSONObject.NULL:target);
        }
        return null;
    }
    private static Map<String,String> bridge(Endpoint e,String side) {
        var paths=new LinkedHashMap<String,String>();var fk=new IdentityHashMap<EGraphNode,String>();var ck=new HashMap<String,String>();
        fastKey(e.comparison.getMatrixEGraph(),e,"$",fk);certKey(e.phase.matrix(),"$",e,ck);
        correspond(e.comparison.getMatrixEGraph(),e.phase.matrix(),e,side,"$","$",paths,fk,ck,false);return paths;
    }
    private static String fastKey(EGraphNode raw,Endpoint e,String path,Map<EGraphNode,String> keys) {
        EGraphNode n=e.selectedFastNodes.getOrDefault(path,raw);
        if(keys.containsKey(n))return keys.get(n);var children=new ArrayList<String>();
        for(int i=0;i<FastChainGeometry.children(n).size();i++)children.add(fastKey(FastChainGeometry.children(n).get(i),e,path+"/"+i,keys));
        if(n.isOrderInsensitive())Collections.sort(children);String key=hash(new JSONArray().put(e.fastHead(n,path)).put(children).toString());keys.put(n,key);return key;
    }
    private static String certKey(Node raw,String path,Endpoint e,Map<String,String> keys) {
        Node n=e.selectedNodes.getOrDefault(path,raw);var children=new ArrayList<String>();
        for(int i=0;i<n.children().size();i++)children.add(certKey(n.children().get(i),path+"/"+i,e,keys));
        if(n.orderInsensitive())Collections.sort(children);String key=hash(new JSONArray().put(certHead(n)).put(children).toString());keys.put(path,key);return key;
    }
    private static void correspond(EGraphNode a,Node raw,Endpoint e,String side,String ap,String bp,
            Map<String,String> paths,Map<EGraphNode,String> fk,Map<String,String> ck,boolean lineageStrict) {
        a=e.selectedFastNodes.getOrDefault(ap,a);
        Node b=e.selectedNodes.getOrDefault(bp,raw);
        var ac=FastChainGeometry.children(a);var bc=b.children();
        var boundary=new JSONObject().put("fastPath",ap).put("certifiedPath",bp).put("fastHead",e.fastHead(a,ap))
                .put("certifiedHead",certHead(b)).put("fastChildren",ac.size()).put("certifiedChildren",bc.size());
        try {
        supported(e.fastHead(a,ap).equals(certHead(b)) && a.isOrderInsensitive()==b.orderInsensitive(),"ENDPOINT_REPRESENTATION_UNSUPPORTED");
        if(LocalOwnerCorrespondence.declaration(a)&&a.getOpcode()!=EGraphNode.Opcode.GENERICRELDECL){
            var origin=e.localOwners.structuralOrigin(a);
            var descriptors=e.evidence.localBinderDescriptors();
            require(b.hasDeclarationSource(origin.projectionDeclaration())&&descriptors.containsKey(origin.projectionOwner())
                    &&e.evidence.localBinderProjectionSource(origin.projectionOwner())==origin.originalOwner(),
                    "Foreign certified declaration source/owner/path association");
        }
        // A non-forced choice at or above this pair fixes the exact source
        // occurrence: every bridged pair below it must carry the same lineage.
        if(lineageStrict) {
            var certified=RepeatedOccurrenceGate.certifiedProvenance(b);
            if(certified.present()) {
                var fast=RepeatedOccurrenceGate.fastProvenance(a);
                supported(fast.present()&&fast.lineage()==certified.lineage(),"AMBIGUOUS_OCCURRENCE_BIJECTION");
            }
        }
        paths.put(ap,bp);supported(ac.size()==bc.size(),"ENDPOINT_REPRESENTATION_UNSUPPORTED");
        if ((e.guardedCarriers || e.coScoped) && (a.getOpcode() == EGraphNode.Opcode.IN || a.getOpcode() == EGraphNode.Opcode.NOT_IN))
            e.membershipPaths.computeIfAbsent(a, ignored -> new ArrayList<>()).add(new Endpoint.ProjectedMembership(
                    bp, bc.isEmpty() ? null : bc.get(0).originalVariableSource()));
        // Index siblings once. The endpoint node budget bounds the wider products, and
        // equal keys still go through the provenance and deep-twin checks in native order.
        var classes = new HashMap<String, List<Integer>>();
        var provenance = new ArrayList<RepeatedOccurrenceGate.Provenance>();
        if (a.isOrderInsensitive()) {
            for (int k = 0; k < bc.size(); k++) {
                classes.computeIfAbsent(ck.get(bp + "/" + k), unused -> new ArrayList<>()).add(k);
                provenance.add(RepeatedOccurrenceGate.certifiedProvenance(bc.get(k)));
            }
            boundary.put("certifiedChildHeads", new JSONArray(bc.stream().map(NativeOperationComparison::certHead).toList()));
        }
        var used=new HashSet<Integer>();
        for(int i=0;i<ac.size();i++) {
            int j=i;boolean strict=lineageStrict;
            EGraphNode fastChild=e.selectedFastNodes.getOrDefault(ap+"/"+i,ac.get(i));
            if(a.isOrderInsensitive()) {
                String childKey = fk.get(fastChild);
                boundary.put("unmappedFastChild",i).put("fastChildHead",e.fastHead(fastChild,ap+"/"+i));
                var pick = RepeatedOccurrenceGate.pickClass(bc, provenance, classes.getOrDefault(childKey, List.of()),
                        RepeatedOccurrenceGate.fastProvenance(fastChild), used);
                if(pick.kind()==RepeatedOccurrenceGate.Kind.UNSUPPORTED)
                    supported(false,"ENDPOINT_REPRESENTATION_UNSUPPORTED");
                if(pick.kind()==RepeatedOccurrenceGate.Kind.AMBIGUOUS)
                    supported(false,"AMBIGUOUS_OCCURRENCE_BIJECTION");
                j=pick.index();
                if(pick.nonForced()) {
                    e.nonForcedOccurrenceClasses.put(RepeatedOccurrenceGate.classRecord(side,ap,bp,
                            fk.get(fastChild),RepeatedOccurrenceGate.fastProvenance(fastChild),
                            pick.admitted(),j));
                    strict=true;
                }
            }
            require(used.add(j),"Noninjective endpoint bridge");
            correspond(fastChild,bc.get(j),e,side,ap+"/"+i,bp+"/"+j,paths,fk,ck,strict);
        }
        }catch(Unsupported gap){if(gap.boundary==null)gap.boundary=boundary;throw gap;}
    }
    static int uniqueOccurrence(List<String> candidates,String key,Set<Integer> used) {
        supported(candidates.size()<=64,"CHILD_BUDGET");int found=-1,count=0;
        for(int i=0;i<candidates.size();i++)if(!used.contains(i) && key.equals(candidates.get(i))){found=i;count++;}
        supported(count==1,count>1?"AMBIGUOUS_OCCURRENCE_BIJECTION":"ENDPOINT_REPRESENTATION_UNSUPPORTED");return found;
    }
    private static void flatten(JSONObject d,String a,String b,Map<String,String> ap,Map<String,String> bp,JSONArray out,int[] budget,int depth) {
        require(--budget[0]>=0 && depth<=MAX_DEPTH,"ACTION_BUDGET");String kind=d.getString("kind");
        // The independently checked selection is retained separately as a
        // construction link. It does not delete or reorder a repair action.
        if(kind.equals("select")){flatten(d.getJSONObject("selected"),a,b,ap,bp,out,budget,depth+1);return;}
        supported(List.of("node","insert","delete").contains(kind),"ACTION_KIND_UNSUPPORTED");
        out.put(new JSONObject().put("stage","matrix").put("kind",kind).put("cost",d.getInt(kind.equals("node")?"headCost":"cost"))
                .put("source",a==null?JSONObject.NULL:Objects.requireNonNull(ap.get(a))).put("target",b==null?JSONObject.NULL:Objects.requireNonNull(bp.get(b))));
        if(kind.equals("node"))for(Object item:d.getJSONArray("children")) {
            var c=(JSONObject)item;int i=c.getInt("leftIndex"),j=c.getInt("rightIndex");
            flatten(c.getJSONObject("edit"),i<0?null:a+"/"+i,j<0?null:b+"/"+j,ap,bp,out,budget,depth+1);
        }
    }
    private static Map<String,String> identity(Map<String,String> paths) { var out=new HashMap<String,String>();for(var p:paths.values())out.put(p,p);return out; }
    private static boolean identity(int[] p) { for(int i=0;i<p.length;i++)if(p[i]!=i)return false;return true; }
    private static int[] ints(JSONArray a) { int[] result=new int[a.length()];for(int i=0;i<result.length;i++){require(a.get(i) instanceof Integer,"Noninteger coordinate");result[i]=a.getInt(i);}return result; }
    private static Map<String,String> stringMapping(JSONObject raw) { var m=new TreeMap<String,String>();for(var key:raw.keySet())m.put(key,raw.getString(key));return m; }
    private static Map<String,String> stringValues(JSONObject raw) { var m=new TreeMap<String,String>();for(var key:raw.keySet())m.put(key,String.valueOf(raw.get(key)));return m; }
    private static Map<String,String> coordinateMap(Endpoint a,Endpoint b,Map<String,String> raw) {var m=new TreeMap<String,String>();for(var e:raw.entrySet())m.put(a.name(Integer.parseInt(e.getKey())),b.name(Integer.parseInt(e.getValue())));return m;}
    private static Map<String,String> certMapping(Endpoint a,Endpoint b,JSONArray raw) {require(raw.length()==a.phase.bindings().size(),"Matrix map coverage");var m=new TreeMap<String,String>();int[] values=ints(raw);for(int i=0;i<values.length;i++){require(values[i]>=-1,"Matrix map index");if(values[i]>=0)m.put(a.name(i),b.name(values[i]));}return m;}
    private static void validateMapping(Endpoint a,Endpoint b,Map<String,String> map) {require(map.keySet().stream().allMatch(a::ownsOuter) && map.values().stream().allMatch(b::ownsOuter) && new HashSet<>(map.values()).size()==map.size(),"Foreign or noninjective binding map");}
    private static int[] indices(Endpoint a,Endpoint b,Map<String,String> map) {int[] out=new int[a.phase.bindings().size()];Arrays.fill(out,-1);for(var e:map.entrySet())out[a.coordinate(e.getKey())]=b.coordinate(e.getValue());return out;}
    private static String hash(String text) {try{return HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(text.getBytes(StandardCharsets.UTF_8)));}catch(java.security.NoSuchAlgorithmException e){throw new IllegalStateException(e);}}
    /** Package-visible check of the complete-Result value/character limits. */
    static void requireReceiptBudget(Object value) {
        boundedJson(value,new long[]{200_000,6_000_000},0);
    }

    private static void boundedJson(Object value,long[] budget,int depth) {
        supported(depth<=128 && --budget[0]>=0,"RECEIPT_BUDGET");
        if(value instanceof JSONObject object)for(String key:object.keySet()){budget[1]-=key.length();boundedJson(object.get(key),budget,depth+1);}
        else if(value instanceof JSONArray array)for(Object item:array)boundedJson(item,budget,depth+1);
        else if(value instanceof String text)budget[1]-=text.length();
        supported(budget[1]>=0,"RECEIPT_BUDGET");
    }
}
