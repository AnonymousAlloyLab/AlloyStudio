package is.fivefivefive.CanDis;

import java.util.List;
import java.util.Set;
import java.util.function.Consumer;
import org.json.JSONArray;
import org.json.JSONObject;
import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompUtil;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import is.fivefivefive.CanDis.core.PaidDeclarationPresentation;
import is.fivefivefive.CanDis.metric.NativeRepairTrace;
import parser.ast.nodes.ModelUnit;

/** Paid declaration edits transport the same owner slots through each retained temporal branch. */
public final class TemporalMultiplicityPresentationTest {
    private record Endpoint(Canonical.Prepared fast, CanonicalAlloyPipeline.Prepared certified) { }

    private static Endpoint prepare(String predicate) throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP,
                "sig A { r,s: set A } sig B in A {} pred inv { " + predicate + " }");
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of("inv"), module);
        visitor.visit(new ModelUnit(null, module), null);
        var fast = Canonical.prepare(visitor.getForest().get(visitor.getForestId("inv")));
        return new Endpoint(fast, CanonicalAlloyPipeline.prepare(fast));
    }

    private static void require(boolean value, String explanation) {
        if (!value) throw new AssertionError(explanation);
    }

    private static void rejectChange(NativeRepairTrace trace, Consumer<JSONObject> mutate) {
        var changed = new JSONObject(trace.json().toString());
        mutate.accept(changed);
        try {
            trace.replay(changed);
        } catch (RuntimeException expected) {
            return;
        }
        throw new AssertionError("Accepted a changed paid declaration witness");
    }

    private static void positive(String left, String right, int owner, int cost, boolean alternate) throws Exception {
        positive(left, right, owner, cost, alternate, 1);
    }

    private static void positive(String left, String right, int owner, int cost, boolean alternate,
            int expectedCandidates) throws Exception {
        var a = prepare(left);
        var b = prepare(right);
        for (int direction = 0; direction < 2; direction++) {
            var source = direction == 0 ? a : b;
            var target = direction == 0 ? b : a;
            var f = Canonical.distanceBreakdown(source.fast, target.fast);
            var c = CanonicalAlloyPipeline.distanceEvaluation(source.certified, target.certified);
            require(f.distance() == cost && f.quantifierDistance() == cost && c.distance() == cost
                    && c.quantifierDistance() == cost, "Each edit changes one declaration with no matrix or temporal charge");
            var fast = CanonicalRepairTraces.fast(source.fast, target.fast);
            var certified = CanonicalRepairTraces.certified(source.certified, target.certified);
            var candidates = PaidDeclarationPresentation.candidates(source.fast.normalizedForms(), target.fast.normalizedForms());
            require(candidates.size() == expectedCandidates, "Unexpected number of source-authorized presentations");
            for (var trace : List.of(fast, certified)) {
                var json = trace.json();
                require(trace.replay(json) == cost, "Selected trace must independently attain the scalar cost");
                var presentation = json.optJSONObject("selectedPaidDeclarationPresentation");
                require((presentation != null) == alternate, "Canonical tie/strictly better presentation");
                if (alternate) {
                    require(candidates.stream().anyMatch(candidate -> presentation.similar(candidate.json()))
                            && presentation.getInt("targetPhase") == owner,
                            "Selected original slot order must identify the actual declaring phase");
                    rejectChange(trace, changed -> changed.remove("selectedPaidDeclarationPresentation"));
                    rejectChange(trace, changed -> changed.getJSONObject("selectedPaidDeclarationPresentation").put("sourcePhase", owner + 1));
                    rejectChange(trace, changed -> changed.getJSONObject("selectedPaidDeclarationPresentation").put("targetOriginalOrdinals", new JSONArray(List.of(0, 0))));
                    rejectChange(trace, changed -> changed.put("targetBindingContexts", new JSONArray()));
                } else {
                    rejectChange(trace, changed -> changed.put("selectedPaidDeclarationPresentation", candidates.get(0).json()));
                }
            }
            var compared = NativeOperationComparison.compare(source.fast, target.fast, fast, certified);
            var evidence = compared.evidence();
            require(compared.status() == NativeOperationComparison.Status.MATCHED
                    && compared.reason().equals("CHECKED_NATIVE_ACTIONS_EQUAL")
                    && evidence.getBoolean("endpointCorrespondenceChecked")
                    && evidence.getBoolean("sourceCertificatesChecked")
                    && evidence.getBoolean("fixedChoiceReplaysChecked")
                    && evidence.getBoolean("orderedBlockEffectsEqual"), "Both selected programs must replay at the original temporal owners");
        }
    }

    private static void excluded(String left, String right) throws Exception {
        var a = prepare(left).fast.normalizedForms();
        var b = prepare(right).fast.normalizedForms();
        require(PaidDeclarationPresentation.candidates(a, b).isEmpty()
                && PaidDeclarationPresentation.candidates(b, a).isEmpty(), "Unsupported source may not issue a slot presentation");
    }

    private static void stableRanges() throws Exception {
        String twoSingletons = "all x:one A, y:one (A-B) | after (x.r=y)";
        String mixed = "all u:some A, v:lone (A-B) | after (u.r=v)";
        positive(twoSingletons, mixed, 0, 2, true);
        positive(twoSingletons, "all x:one A,y:set (A-B) | after (x.r=y)", 0, 1, false);
        positive(mixed, "all x:set A,y:lone (A-B) | after (x.r=y)", 0, 1, false);
        positive("all x:one A,y:set (A-B) | after (x.r=y)",
                "all x:some A,y:set (A-B) | after (x.r=y)", 0, 1, true);
        excluded(mixed, "all x:one A,y:some (A-B) | after (x.r=y)");
        excluded(mixed, "all x:one (A-B),y:one A | after (x.r=y)");
        excluded(mixed, "all x:one A,y:one x | after (x.r=y)");
        excluded(mixed, "all x:one A,y:one (A-B) | eventually (x.r=y)");
    }

    private static void dependentInheritedLinks() throws Exception {
        var left = prepare("all x:one A, y:set x.r, z:lone x.r, w:one x.s | after (x.r=y and z.s=w)");
        var right = prepare("all x:set A, y:lone x.r, z:one x.r, w:set x.s | after (x.r=y and z.s=w)");
        for (var source : List.of(left, right)) {
            var target = source == left ? right : left;
            var fast = CanonicalRepairTraces.fast(source.fast, target.fast);
            var cert = CanonicalRepairTraces.certified(source.certified, target.certified);
            var evidence = fast.json();
            require(fast.replay(evidence) == 10 && cert.replay(cert.json()) == 10, "Changed temporal dependent score");
            require(evidence.getInt("quantifierDistance") == 1 && evidence.getInt("matrixDistance") == 9
                    && evidence.getJSONObject("selectedPaidDeclarationCorrespondence").length() == 1,
                    "One paid multiplicity edit must bind the same owner in the inherited phase");
            var phases = evidence.getJSONArray("phases");
            var ownerMap = phases.getJSONObject(0).getJSONObject("alphaMapping");
            require(ownerMap.length() == 4 && ownerMap.similar(phases.getJSONObject(1).getJSONObject("alphaMapping")),
                    "Incomplete temporal inherited owner transport");
            var compared = NativeOperationComparison.compare(source.fast, target.fast, fast, cert);
            require(compared.status() == NativeOperationComparison.Status.MATCHED,
                    "Temporal programs differ in original-ordinal edit order: " + compared.reason());
            require(compared.evidence().getJSONArray("temporalDomainGuardActions").length() == 6,
                    "Three original guard reads on each endpoint must replay in both native matrix programs");
            rejectChange(fast, wire -> wire.getJSONObject("temporalCoScopedDomains").getJSONArray("source")
                    .getJSONObject(2).getJSONArray("ownerOrdinals").put(0, 2));
            rejectChange(fast, wire -> wire.put("selectedPaidDeclarationCorrespondence", new JSONObject()));
        }
    }

    private static void leafIssuerKeepsLocalScope() throws Exception {
        var left = prepare("eventually (all x:lone A, y:some A | x.r = y)");
        var right = prepare("eventually (all x:set A, y:lone A | x.r = y)");
        for (var source : List.of(left, right)) {
            var target = source == left ? right : left;
            var fast = CanonicalRepairTraces.fast(source.fast, target.fast);
            var cert = CanonicalRepairTraces.certified(source.certified, target.certified);
            require(!fast.json().has("temporalCoScopedDomains"), "Leaf issuer published a descendant import");
            require(NativeOperationComparison.compare(source.fast, target.fast, fast, cert).status()
                    == NativeOperationComparison.Status.MATCHED, "Changed native leaf declaration actions");
        }
    }

    private enum Domain { PLAIN, RESTRICTED, DEPENDENT }

    private static String temporalProduct(int width, boolean changed, Domain domain) {
        var cards = List.of("one", "set", "some", "lone");
        var variables = new java.util.StringJoiner(",");
        var product = new java.util.StringJoiner("->");
        for (int i = 0; i < width; i++) {
            String range = i % 2 == 0 ? "A" : switch (domain) {
                case PLAIN -> "A";
                case RESTRICTED -> "(A-B)";
                case DEPENDENT -> "x" + (i - 1) + ".r";
            };
            variables.add("x" + i + ":" + (changed && i == 1 ? "lone" : cards.get(i % cards.size())) + " " + range);
            product.add("x" + i);
        }
        return "all " + variables + " | after (some (" + product + "))";
    }

    private static void widerImports(int width, int targetWidth, Domain left, Domain right,
            int declarations, int matrix) throws Exception {
        var a = prepare(temporalProduct(width, false, left));
        var b = prepare(temporalProduct(targetWidth, true, right));
        for (var source : List.of(a, b)) {
            var target = source == a ? b : a;
            var fast = CanonicalRepairTraces.fast(source.fast, target.fast);
            var cert = CanonicalRepairTraces.certified(source.certified, target.certified);
            var wire = fast.json();
            int cost = declarations + matrix;
            require(fast.replay(wire) == cost && cert.replay(cert.json()) == cost
                    && wire.getInt("quantifierDistance") == declarations && wire.getInt("matrixDistance") == matrix,
                    "Wide guarded temporal comparison changed its charge");
            var compared = NativeOperationComparison.compare(source.fast, target.fast, fast, cert);
            require(compared.status() == NativeOperationComparison.Status.MATCHED, "Wide temporal owner actions differ");
            var domains = wire.getJSONObject("temporalCoScopedDomains");
            require(domains.getInt("phaseIndex") == 0
                    && domains.getJSONArray("source").length() == (source == a ? width : targetWidth)
                    && domains.getJSONArray("target").length() == (target == b ? targetWidth : width),
                    "Incomplete issuing-phase declaration ledger");
            int guardCount = (left == Domain.PLAIN ? 0 : width / 2) + (right == Domain.PLAIN ? 0 : targetWidth / 2);
            require(compared.evidence().getJSONArray("temporalDomainGuardActions").length() == guardCount,
                    "Each original guard must have a matrix action in both arms");
            rejectChange(fast, json -> json.getJSONObject("temporalCoScopedDomains").put("phaseIndex", 1));
            rejectChange(fast, json -> json.getJSONObject("temporalCoScopedDomains").getJSONArray("source")
                    .getJSONObject(1).getJSONArray("ownerOrdinals").put(1));
        }
    }

    public static void main(String[] args) throws Exception {
        leafIssuerKeepsLocalScope();
        widerImports(4, 4, Domain.DEPENDENT, Domain.DEPENDENT, 2, 2);
        widerImports(4, 5, Domain.PLAIN, Domain.DEPENDENT, 2, 15);
        widerImports(5, 6, Domain.RESTRICTED, Domain.RESTRICTED, 1, 8);
        widerImports(6, 7, Domain.RESTRICTED, Domain.DEPENDENT, 2, 15);
        dependentInheritedLinks();
        stableRanges();
        positive("all x:set A,y:lone A | after (x.r=y)", "all u:set A,v:set A | after (u.r=v)", 0, 1, true);
        positive("eventually (all x:lone A,y:set A | x.r=y)", "eventually (all x:A,y:A | y.r=x)", 1, 2, true);
        positive("some x:set A,y:lone A | after (y.r=x) and eventually y.r=x",
                "some x:A,y:A | after (y.r=x) and eventually y.r=x", 0, 2, true);
        positive("all x:lone A,y:set A | after (x.r=y)", "all x:A,y:A | after (x.r=y)", 0, 2, false);

        String three = "some x:one A,y:one A,z:one A | after (x.r=y and z.s=x)";
        String changed = "some u:one A,v:set A,w:lone A | after (u.r=v and w.s=u)";
        positive(three, changed, 0, 2, true, 6);
        positive("some x:one A,y:one A,z:one A | after (y.r=x and z.s=y)", changed, 0, 2, true, 6);
        positive("some x:one A,y:set A,z:set A | after (x.r=y and z.s=x)",
                "some x:one A,y:set A,z:lone A | after (x.r=y and z.s=x)", 0, 1, true);
        excluded("some x:set A,y:set A,z:some A | after (x.r=y and z.s=x)",
                "some x:set A,y:set A,z:one A | after (y.r=x and z.s=y)");
        excluded(three, "some u:one A,v:one A,w:set A | after (u.r=v and w.s=u)");
        excluded("some w:A,x:A,y:A,z:A | after (x.r=y and w.s=z)",
                "some w:lone A,x:set A,y:A,z:some A | after (x.r=y and w.s=z)");
        var original = PaidDeclarationPresentation.candidates(
                prepare(three).fast.normalizedForms(), prepare(changed).fast.normalizedForms()).get(0);
        require(original.sourceOriginalOrdinals().equals(List.of(0, 1, 2))
                && original.targetOriginalOrdinals().equals(List.of(0, 1, 2)), "Unchanged source ordinals at the issuing phase");
        excluded(three, "some u:one A,v:set u,w:lone A | after (u.r=v and w.s=u)");
        excluded(three, "some u:one A,v:set A,w:lone A | eventually (u.r=v and w.s=u)");
        excluded(three, "some u:one A,v:set A | after (some w:lone A | u.r=v and w.s=u)");

        String source = "all x:lone A,y:set A | after (x.r=y)";
        excluded(source, "all x:A,y:A | eventually (x.r=y)");
        excluded(source, "all x:A,y:A | x.r=y");
        excluded(source, "all x:A,y:x | after (x.r=y)");
        excluded(source, "all x:A,y:B | after (x.r=y)");
        excluded(source, "all x:A,y:(A-B) | after (x.r=y)");
        excluded(source, "all disj x,y:A | after (x.r=y)");
        System.out.println("Temporal paid declarations passed for both directions, both scorers and mutated receipts");
    }
}
