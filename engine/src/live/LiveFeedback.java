package live;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.alloy4.Err;
import edu.mit.csail.sdg.alloy4.ErrorSyntax;
import edu.mit.csail.sdg.alloy4.ErrorType;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import is.fivefivefive.ACGN.asg.Multigraph;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import is.fivefivefive.CanDis.Canonical;
import is.fivefivefive.CanDis.LiveTrace;
import is.fivefivefive.CanDis.LearnerStructure;
import is.fivefivefive.CanDis.WorkBudget;
import is.fivefivefive.CanDis.core.CanonicalDistance;
import is.fivefivefive.CanDis.metric.TraceResources;
import is.fivefivefive.CanDis.theory.CanonicalizationDomainException;
import org.json.JSONArray;
import org.json.JSONObject;

import java.io.OutputStream;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/** One request per process. No private-source text may cross this JSON boundary. */
public final class LiveFeedback {
    public static final String METRIC = "acgn-fast-rewrite-canonical-distance";
    private static final int MAX_INPUT_BYTES = 1_048_576;
    private static final int MAX_REFERENCES = 4096;
    /** Request-global work units (AP01-C01). Calibrated on 4,274 catalogue requests:
     * the largest legitimate comparison used 14.5M units; adversarial drafts reach
     * this bound in about 2.5 s even in a cold JVM. See docs/ap01-implementation.md. */
    static final long WORK_BUDGET = 250_000_000L;
    static final int RESPONSE_BYTE_LIMIT = 1_048_576;
    /** Retained allocation entries (graph nodes, memo cells); bounds live heap, not time.
     * The largest legitimate comparison retained 94,778 entries. */
    static final long ALLOCATION_LIMIT = 1_000_000L;
    static final int DEFAULT_WORK_MILLIS = 8000;
    private static final Pattern OPERATION = Pattern.compile("^(.*): (insert|delete|replace|modify) .*$");
    private static final Pattern CHILD_INDEX = Pattern.compile("\\.child\\[[0-9]+\\]");
    private static final Pattern QUANTIFIER_INDEX = Pattern.compile("\\.quantifier(\\[[0-9]+\\])");
    private record Candidate(Canonical.Prepared prepared, CanonicalDistance.DistanceBreakdown distance) { }
    private LiveFeedback() { }

    public static void main(String[] args) throws Exception {
        PrintStream wire = System.out;
        // The framework and parser have historical console diagnostics. Neither stdout
        // nor stderr is a channel for them when a private reference is in memory.
        System.setOut(new PrintStream(OutputStream.nullOutputStream()));
        System.setErr(new PrintStream(OutputStream.nullOutputStream()));
        JSONObject response;
        try {
            byte[] input = System.in.readNBytes(MAX_INPUT_BYTES + 1);
            if (input.length > MAX_INPUT_BYTES) {
                response = failure("invalid_request", "REQUEST_TOO_LARGE", "The engine request exceeds its size limit.");
            } else {
                response = evaluate(new JSONObject(new String(input, StandardCharsets.UTF_8)));
            }
        } catch (Throwable error) {
            WorkerSafety.rethrowFatal(error);
            response = failure("engine_error", "ENGINE_FAILURE", "The feedback engine could not finish this request.");
        }
        wire.println(response.toString());
    }

    public static JSONObject evaluate(JSONObject request) {
        return evaluate(request, WORK_BUDGET, configuredWorkMillis());
    }

    private static long configuredWorkMillis() {
        String value = System.getProperty("alloy.feedback.workMillis");
        if (value == null) return DEFAULT_WORK_MILLIS;
        if (!value.matches("[1-9][0-9]{0,4}")) throw new IllegalArgumentException("Invalid work deadline");
        long millis = Long.parseLong(value);
        if (millis > 60_000) throw new IllegalArgumentException("Invalid work deadline");
        return millis;
    }

    /** One comparison owns one fuel budget across learner setup, every reference
     * and hint construction (AP01-C01). Exhaustion or an oversized response is an
     * explicit unsupported result with no partial distance or hint payload. */
    static JSONObject evaluate(JSONObject request, long fuel) {
        return evaluateBudgeted(request, fuel, 0);
    }

    static JSONObject evaluate(JSONObject request, long fuel, long workMillis) {
        if (workMillis < 1 || workMillis > 60_000) throw new IllegalArgumentException("Invalid work deadline");
        return evaluateBudgeted(request, fuel, workMillis);
    }

    private static JSONObject evaluateBudgeted(JSONObject request, long fuel, long workMillis) {
        String metric = request.opt("metric") instanceof String selected && selected.equals("ast")
                ? AstFeedback.METRIC : METRIC;
        if (workMillis == 0) WorkBudget.begin(fuel, ALLOCATION_LIMIT);
        else WorkBudget.begin(fuel, ALLOCATION_LIMIT, workMillis);
        Canonical.Prepared[] learner = new Canonical.Prepared[1];
        JSONObject response;
        try {
            response = compare(request, learner);
            if (WorkBudget.exhausted() || !responseFits(response)) return workLimit(metric);
            WorkBudget.checkpoint();
        } catch (WorkBudget.Exhausted exhausted) {
            return workLimit(metric);
        } finally {
            LAST_ALLOCATED.set(WorkBudget.allocated());
            LAST_WORK_UNITS.set(WorkBudget.end());
        }
        // Guidance retrieval is optional and has its own small byte/node/depth/
        // time limits. It cannot exhaust the completed metric's sticky budget or
        // change a valid distance into WORK_LIMIT when the response is near 1 MiB.
        if (learner[0] != null && response.optString("status").equals("ok")) {
            try {
                response.put("canonicalStructure", LearnerStructure.export(learner[0]));
            } catch (Throwable error) {
                WorkerSafety.rethrowFatal(error);
                response.put("canonicalStructure", LearnerStructure.unavailable("unavailable"));
            }
            if (!responseFits(response)) {
                response.put("canonicalStructure", LearnerStructure.unavailable("byte_limit"));
                if (!responseFits(response)) response.remove("canonicalStructure");
            }
        }
        return response;
    }

    private static final ThreadLocal<Long> LAST_WORK_UNITS = ThreadLocal.withInitial(() -> -1L);
    private static final ThreadLocal<Long> LAST_ALLOCATED = ThreadLocal.withInitial(() -> -1L);

    /** Retained allocation entries counted by this thread's most recent comparison. */
    static long lastAllocated() { return LAST_ALLOCATED.get(); }

    /** Units charged by this thread's most recent comparison (calibration and tests). */
    static long lastWorkUnits() { return LAST_WORK_UNITS.get(); }

    /** The worker wire is UTF-8: UTF-16 character counts undercount non-ASCII
     * learner text in locations and canonical displays. Check bytes before the
     * caller can publish any part of the response. */
    static boolean responseFits(JSONObject response) {
        String wire = response.toString();
        return wire.length() <= RESPONSE_BYTE_LIMIT
                && wire.getBytes(StandardCharsets.UTF_8).length <= RESPONSE_BYTE_LIMIT;
    }

    static JSONObject workLimit(String metric) {
        return failure("unsupported", "WORK_LIMIT",
                "This predicate needs more analysis work than live feedback allows. Shorten or simplify it, then check again.")
                .put("metric", metric);
    }

    private static JSONObject compare(JSONObject request, Canonical.Prepared[] preparedLearner) {
        if (request.has("metric")) {
            Object selected = request.get("metric");
            if (!(selected instanceof String) || !(selected.equals("canonical") || selected.equals("ast")))
                return failure("invalid_request", "INVALID_METRIC", "Choose canonical or raw AST feedback.");
            if (selected.equals("ast")) return AstFeedback.evaluate(request);
        }
        String studentSource;
        String oracleSource = null;
        String predicate;
        String referencePrefix = null, referenceSuffix = null;
        JSONArray referenceBodies = null;
        List<String> blockedPredicates;
        boolean poolMode = request.has("referenceBodies") || request.has("referencePrefix") || request.has("referenceSuffix");
        try {
            studentSource = requiredString(request, "studentSource");
            predicate = requiredString(request, "predicate");
            if (!predicate.matches("[A-Za-z_][A-Za-z0-9_]*")) {
                throw new IllegalArgumentException("invalid predicate");
            }
            blockedPredicates = PracticeDependencyGuard.read(request, predicate);
            if (poolMode) {
                if (request.has("oracleSource")) throw new IllegalArgumentException("ambiguous reference mode");
                referencePrefix = requiredString(request, "referencePrefix");
                referenceSuffix = requiredString(request, "referenceSuffix");
                referenceBodies = request.getJSONArray("referenceBodies");
                if (referenceBodies.length() == 0 || referenceBodies.length() > MAX_REFERENCES)
                    throw new IllegalArgumentException("invalid pool size");
                for (int i = 0; i < referenceBodies.length(); i++) {
                    Object body = referenceBodies.get(i);
                    if (!(body instanceof String) || ((String) body).isBlank())
                        throw new IllegalArgumentException("invalid reference body");
                }
            } else oracleSource = requiredString(request, "oracleSource");
        } catch (RuntimeException error) {
            return failure("invalid_request", "INVALID_REQUEST", "A learner source, predicate name, and valid private reference input are required.");
        }

        Canonical.Prepared student;
        CompModule learnerModule;
        try {
            learnerModule = WorkerSafety.parse(studentSource);
            PracticeDependencyGuard.check(learnerModule, predicate, blockedPredicates);
            student = prepare(learnerModule, predicate);
            preparedLearner[0] = student;
        } catch (PracticeDependencyGuard.InvalidSelection error) {
            return failure("invalid_request", "INVALID_REQUEST", "The practice dependency policy could not be applied.");
        } catch (PracticeDependencyGuard.UnsolvedCall error) {
            return failure("unsupported", "UNSOLVED_PRACTICE_CALL", "Complete the required earlier practices before calling them from this predicate.");
        } catch (PracticeDependencyGuard.UnsafeContext error) {
            return failure("unsupported", "RECURSIVE_OR_CONTEXT_DEPENDENCY", "This predicate cannot depend on itself or control the model's facts or parameter domains.");
        } catch (Err error) {
            WorkerSafety.rethrowFatal(error);
            JSONObject response = failure("invalid", error instanceof ErrorSyntax ? "SYNTAX_ERROR"
                    : error instanceof ErrorType ? "TYPE_ERROR" : "ALLOY_ERROR",
                    error instanceof ErrorSyntax ? "Check Alloy syntax at the indicated position."
                    : error instanceof ErrorType ? "Check names, types, and relation arities at the indicated position."
                    : "The learner module could not be parsed.");
            if (error.pos != null && error.pos.y > 0 && error.pos.x > 0) {
                response.getJSONArray("diagnostics").getJSONObject(0)
                        .put("line", error.pos.y).put("column", error.pos.x);
            }
            return response;
        } catch (Throwable error) {
            WorkerSafety.rethrowFatal(error);
            if (nativeResourceLimit(error)) return workLimit(METRIC);
            return failure("unsupported", "UNSUPPORTED_FORM", "The framework could not normalize this learner predicate.");
        }

        // Every reference is parsed independently in the exercise's fixed context.
        // Completeness is mandatory: even a zero-distance winner does not stop pool
        // validation and evaluation. Invalid later candidates invalidate the request.
        Canonical.Prepared oracle;
        CanonicalDistance.DistanceBreakdown distance;
        int referenceCount = poolMode ? referenceBodies.length() : 1;
        int evaluatedCandidates;
        try {
            VerifiedPoolSelection<Candidate> selection = new VerifiedPoolSelection<>(referenceCount);
            for (int i = 0; i < referenceCount; i++) {
                String source = poolMode ? referencePrefix + referenceBodies.getString(i) + referenceSuffix : oracleSource;
                CompModule referenceModule = WorkerSafety.parse(source);
                PracticeDependencyGuard.check(referenceModule, predicate, blockedPredicates);
                Canonical.Prepared candidate = prepare(referenceModule, predicate);
                CanonicalDistance.DistanceBreakdown candidateDistance = Canonical.distanceBreakdown(student, candidate);
                selection.consider(i, new Candidate(candidate, candidateDistance), candidateDistance.distance());
            }
            VerifiedPoolSelection.Result<Candidate> selected = selection.result();
            oracle = selected.value().prepared();
            distance = selected.value().distance();
            evaluatedCandidates = selected.evaluatedCandidates();
        } catch (Throwable error) {
            WorkerSafety.rethrowFatal(error);
            if (nativeResourceLimit(error)) return workLimit(METRIC);
            return poolMode ? failure("engine_error", "REFERENCE_POOL_UNAVAILABLE",
                    "The complete reference pool could not be evaluated. No partial comparison is available.")
                    : failure("engine_error", "REFERENCE_UNAVAILABLE", "The reference for this exercise could not be prepared.");
        }

        try {
            Map<String, Integer> costs = new LinkedHashMap<>();
            costs.put("temporal", distance.temporalDistance());
            costs.put("quantifier", distance.quantifierDistance());
            costs.put("matrix", distance.matrixDistance());

            // Project the selected native replay only after the full pool has been scored.
            LiveTrace.Result reconstructed = LiveTrace.reconstruct(student, oracle, distance);
            JSONArray hints = new JSONArray();
            for (int i = 0; i < reconstructed.temporal.length(); i++) hints.put(reconstructed.temporal.getJSONObject(i));
            for (int i = 0; i < reconstructed.quantifier.length(); i++) hints.put(reconstructed.quantifier.getJSONObject(i));
            for (int i = 0; i < reconstructed.matrix.length(); i++) hints.put(reconstructed.matrix.getJSONObject(i));
            JSONArray operations = new JSONArray();
            JSONArray components = new JSONArray();
            boolean allConsistent = true;
            for (Map.Entry<String, Integer> entry : costs.entrySet()) {
                int hintCount = 0;
                for (int i = 0; i < hints.length(); i++) {
                    if (entry.getKey().equals(hints.getJSONObject(i).getString("component"))) hintCount++;
                }
                boolean consistent = hintCount == entry.getValue();
                allConsistent &= consistent;
                components.put(new JSONObject().put("component", entry.getKey())
                        .put("distance", entry.getValue()).put("hintCount", hintCount)
                        .put("countMatchesDistance", consistent));
                if (consistent) {
                    for (int i = 0; i < hints.length(); i++) {
                        JSONObject hint = hints.getJSONObject(i);
                        if (entry.getKey().equals(hint.getString("component"))) operations.put(hint);
                    }
                } else if (entry.getValue() > 0) {
                    operations.put(new JSONObject().put("kind", "component-edit")
                            .put("component", entry.getKey()).put("path", entry.getKey())
                            .put("cost", entry.getValue()).put("aggregate", true)
                            .put("description", "This part of the comparison adds " + entry.getValue()
                                    + " to the distance score, but individual edit hints are unavailable."));
                }
            }
            SourceLocator.attach(studentSource, learnerModule, predicate, student, operations);
            JSONArray canonicalForm = new JSONArray(Canonical.irTemporalFol(student));
            CanonicalLocator.attach(student, canonicalForm, operations);
            Map<String, Integer> summary = new LinkedHashMap<>();
            for (int i = 0; i < operations.length(); i++) {
                String kind = operations.getJSONObject(i).getString("kind");
                summary.put(kind, summary.getOrDefault(kind, 0) + 1);
            }
            JSONObject response = new JSONObject().put("status", "ok").put("metric", METRIC)
                    .put("metricLabel", "ACGN Fast Rewrite canonical distance")
                    .put("distance", distance.distance())
                    .put("breakdown", new JSONObject(costs))
                    .put("canonicalForm", canonicalForm)
                    .put("canonicalSize", Canonical.canonicalFormSize(student))
                    .put("operations", operations).put("operationSummary", new JSONObject(summary))
                    .put("trace", new JSONObject().put("cost", distance.distance())
                            .put("matchesDistance", true).put("hasAggregates", !allConsistent)
                            .put("kind", "redacted-framework-feedback")
                            .put("matrixReplayVerified", reconstructed.matrixReplayVerified)
                            .put("matrixTraceAlgorithm", "ordered-dp-unordered-assignment-v1")
                            .put("quantifierCostVerified", reconstructed.quantifierCostVerified)
                            .put("certifiedOptimalScript", false).put("components", components)
                            .put("note", "These hints compare simplified versions of the predicates. "
                                    + "Highlights follow the selected expression when its source position is recorded; otherwise they show related context. "
                                    + "Operator suggestions are shown, while solution expressions, names and values stay hidden. "
                                    + "Use the hints to guide your own edits and check each change."))
                    .put("diagnostics", new JSONArray());
            if (poolMode) response.put("comparison", new JSONObject()
                    .put("strategy", "nearest-known-correct").put("poolSize", referenceCount)
                    .put("evaluatedCandidates", evaluatedCandidates).put("complete", true));
            return response;
        } catch (Throwable error) {
            WorkerSafety.rethrowFatal(error);
            if (nativeResourceLimit(error)) return workLimit(METRIC);
            return failure("unsupported", "COMPARISON_UNAVAILABLE", "The framework could not compare this predicate.");
        }
    }

    static Canonical.Prepared prepare(String source, String predicate) {
        CompModule module = WorkerSafety.parse(source);
        return prepare(module, predicate);
    }

    private static Canonical.Prepared prepare(CompModule module, String predicate) {
        MASGVisitor visitor = new MASGVisitor(new GlobalVariables(), Set.of(predicate), module);
        visitor.visit(MASGVisitor.modelWithSourceMap(module), null);
        Integer forestId = visitor.getForestId(predicate);
        if (forestId == null) throw new IllegalArgumentException("predicate unavailable");
        Multigraph graph = visitor.getForest().get(forestId);
        // Retrieve each root independently. A sibling predicate must never supply learner hints.
        return Canonical.prepareIndependent(graph);
    }

    /** Upstream replay capacities are bounded work refusals, never partial hints. */
    private static boolean nativeResourceLimit(Throwable error) {
        java.util.Set<Throwable> seen = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap<>());
        for (int depth = 0; error != null && depth < 64 && seen.add(error); depth++, error = error.getCause()) {
            if (error instanceof TraceResources.Exhausted) return true;
            if (error instanceof CanonicalizationDomainException domain) return domain.isResourceLimit();
            String message = error.getMessage();
            if (error instanceof IllegalStateException && message != null && (
                    message.matches("[A-Z][A-Z0-9_]*_BUDGET")
                    || message.endsWith("_CELL_BUDGET") || message.endsWith("_SIZE_BUDGET")
                    || message.equals("FAST_CHAIN_GEOMETRY_BUDGET") || message.equals("FAST_PRODUCT_GEOMETRY_BUDGET"))) return true;
        }
        return false;
    }

    static JSONArray redactedOperations(List<String> edits) {
        JSONArray result = new JSONArray();
        // Deliberately do not split on an arrow or copy any operation payload. Paths
        // are rebuilt from a whitelist, because temporal normal-form path names also
        // reveal reference operators when a whole form has been inserted.
        Map<String, String> formIds = new LinkedHashMap<>();
        for (String edit : edits) {
            if (edit.equals("no-op")) continue;
            Matcher match = OPERATION.matcher(edit);
            if (!match.matches()) continue;
            String originalPath = match.group(1);
            String kind = match.group(2);
            String component = originalPath.startsWith("temporal") ? "temporal"
                    : originalPath.contains(".quantifier") ? "quantifier" : "matrix";
            String path;
            if (component.equals("temporal")) {
                path = "temporal";
            } else {
                String marker = "." + component;
                int end = originalPath.indexOf(marker);
                String form = end < 0 ? "" : originalPath.substring(0, end);
                String formId = formIds.computeIfAbsent(form, ignored -> Integer.toString(formIds.size()));
                path = "normalForm[" + formId + "]." + component;
                Matcher quantifierIndex = QUANTIFIER_INDEX.matcher(originalPath);
                if (quantifierIndex.find()) path += quantifierIndex.group(1);
            }
            Matcher indices = CHILD_INDEX.matcher(originalPath);
            while (indices.find()) path += indices.group();
            String part = component.equals("quantifier") ? "a variable declaration"
                    : component.equals("temporal") ? "a condition about when something holds"
                    : "part of an expression";
            String verb = kind.equals("modify") || kind.equals("replace") ? "Consider changing" : kind.equals("insert") ? "Check for a missing" : "Consider removing";
            if (kind.equals("insert") && part.startsWith("a ")) part = part.substring(2);
            result.put(new JSONObject().put("kind", kind).put("component", component)
                    .put("path", path).put("cost", 1).put("aggregate", false)
                    .put("description", verb + " " + part + "."));
        }
        return result;
    }

    private static String requiredString(JSONObject value, String key) {
        Object field = value.get(key);
        if (!(field instanceof String) || ((String) field).isBlank()) throw new IllegalArgumentException("missing field");
        return (String) field;
    }

    private static JSONObject failure(String status, String code, String message) {
        return new JSONObject().put("status", status).put("metric", METRIC)
                .put("diagnostics", new JSONArray().put(new JSONObject()
                        .put("code", code).put("message", message)));
    }
}
