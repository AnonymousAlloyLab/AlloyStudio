package is.fivefivefive.CanDis;

import java.nio.file.*;
import java.util.*;
import org.json.*;
import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompUtil;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import is.fivefivefive.CanDis.core.QuantiVar;
import is.fivefivefive.CanDis.metric.PhaseReplay;
import parser.ast.nodes.ModelUnit;

public final class NativeOperationComparisonTest {
    private static int checks;
    private static void check(boolean b,String why){checks++;if(!b)throw new AssertionError(why);}
    record Pair(Canonical.Prepared left,Canonical.Prepared right,CanonicalAlloyPipeline.Prepared exactLeft,CanonicalAlloyPipeline.Prepared exactRight) { }
    static Pair pair(String text,String left,String right) throws Exception {
        var module=CompUtil.parseEverything_fromString(A4Reporter.NOP,text);var p=new ArrayList<Canonical.Prepared>();
        for(var name:List.of(left,right)) {
            var visitor=new MASGVisitor(new GlobalVariables(),Set.of(name),module);visitor.visit(new ModelUnit(null,module),null);
            p.add(Canonical.prepare(visitor.getForest().get(visitor.getForestId(name))));
        }
        return new Pair(p.get(0),p.get(1),CanonicalAlloyPipeline.prepare(p.get(0)),CanonicalAlloyPipeline.prepare(p.get(1)));
    }
    static NativeOperationComparison.Result compare(Pair p) {return NativeOperationComparison.compare(p.left,p.right,p.exactLeft,p.exactRight);}
    private static JSONObject copy(JSONObject value){return new JSONObject(value.toString());}
    static JSONObject reorder(JSONObject original) {
        var report=copy(original);var fast=report.getJSONObject("fast");var root=fast.getJSONArray("phases").getJSONObject(0).getJSONObject("receipt").getJSONObject("derivation");
        if(!reorderNode(root))throw new AssertionError("No independent unordered action order in fixture");
        fast.put("orderedDiagnosticActions",PhaseReplay.diagnosticOrder(fast.getJSONObject("temporalSlice"),fast.getJSONObject("declarationSlice"),fast.getJSONArray("phases")));
        return report;
    }
    private static boolean reorderNode(JSONObject node) {
        if(!node.getString("kind").equals("node"))return false;
        var children=node.getJSONArray("children");
        if(node.getBoolean("unordered") && children.length()>1) {
            var reversed=new JSONArray();for(int i=children.length()-1;i>=0;i--)reversed.put(children.get(i));node.put("children",reversed);return true;
        }
        for(Object item:children)if(reorderNode(((JSONObject)item).getJSONObject("edit")))return true;
        return false;
    }
    static Pair simple() throws Exception {return pair("sig A { r,s:set A } pred inv { some r and some s } pred invc { no r and no s }","inv","invc");}
    private static boolean groupedOwner(is.fivefivefive.CanDis.core.EGraphNode n) {
        var declarations=n.getChildren().stream().filter(c->c.getOpcode()==is.fivefivefive.CanDis.core.EGraphNode.Opcode.GENERICRELDECL).toList();
        if(declarations.size()>1 || declarations.stream().anyMatch(d->d.getChildren().size()>2))return true;
        return n.getChildren().stream().anyMatch(NativeOperationComparisonTest::groupedOwner);
    }
    static NativeOperationComparison.Result differing(Pair p,NativeOperationComparison.Result captured) {
        if(captured.status()==NativeOperationComparison.Status.MISMATCH)return captured;
        return NativeOperationComparison.compareCaptured(p.left,p.right,reorder(captured.evidence().getJSONObject("diagnostic")));
    }
    private static void invalid(Pair p,JSONObject report,String why){
        var result=NativeOperationComparison.compareCaptured(p.left,p.right,report);
        check(result.status()==NativeOperationComparison.Status.INVALID_REPLAY,why+": "+result.evidence());
    }
    private static void checkMixedPrefix(Canonical.Prepared endpoint, List<String> names, QuantiVar.Quantifier quantifier,
            QuantiVar.Cardinality xMultiplicity) {
        var prefix = endpoint.normalizedForms().get(0).getMatrixQuantiVars();
        check(prefix.size() == names.size(), "both original declarations survive normalization");
        for (int i = 0; i < names.size(); i++) {
            String name = names.get(i);
            var variable = prefix.get(i);
            check(variable.getQuantifier() == quantifier && variable.getOriginalName().equals(name)
                    && variable.getCardinality() == (name.equals("x") ? xMultiplicity : QuantiVar.Cardinality.ONE),
                    "source name, quantifier and multiplicity at ordinal " + i);
        }
    }

    private static void checkDeclarationAction(JSONObject action, String side, Canonical.Prepared endpoint,
            Set<Integer> seen) {
        var prefix = endpoint.normalizedForms().get(0).getMatrixQuantiVars();
        if (prefix.isEmpty()) {
            check(action.isNull(side) && action.isNull(side + "Tuple"), "no declaration at the empty endpoint");
            return;
        }
        int ordinal = action.getInt(side);
        check(seen.add(ordinal), "original declaration appears once in the action program");
        var q = prefix.get(ordinal);
        check(action.getJSONArray(side + "Tuple").similar(new JSONArray(List.of(q.getQuantifier().name(), "A", q.getCardinality().name(), "0"))),
                "action tuple matches the source binder at ordinal " + ordinal);
    }

    static JSONArray checkedMixedActions(Pair p, NativeOperationComparison.Result result) {
        var evidence = result.evidence();
        check(result.status() == NativeOperationComparison.Status.MATCHED
                && result.reason().equals("CHECKED_NATIVE_ACTIONS_EQUAL"), "mixed binder replay: " + result.reason());
        check(evidence.getBoolean("sourceCertificatesChecked") && evidence.getBoolean("endpointCorrespondenceChecked")
                && evidence.getBoolean("fixedChoiceReplaysChecked"), "source, endpoint and fixed selections checked");
        var actions = evidence.getJSONArray("fastActions");
        check(actions.similar(evidence.getJSONArray("certifiedActions")), "equal ordered native programs");
        var report = evidence.getJSONObject("diagnostic");
        check(NativeOperationComparison.compareCaptured(p.left, p.right, report).status() == NativeOperationComparison.Status.MATCHED,
                "independent replay from retained source and receipts");
        return actions;
    }

    private static void checkMixedPair(Pair p, int cost, List<String> expectedOrder, Path receipt, boolean measured) throws Exception {
        var result = compare(p);
        var evidence = result.evidence();
        Files.writeString(receipt, evidence.toString(2), StandardOpenOption.CREATE_NEW);
        var report = evidence.getJSONObject("diagnostic");
        int declarationCost = cost == 0 ? 0 : 2;
        for (String arm : List.of("fast", "certified")) {
            var numeric = report.getJSONObject(arm);
            check(numeric.getInt("distance") == cost && numeric.getInt("quantifierDistance") == declarationCost
                    && numeric.getInt("matrixDistance") == cost - declarationCost && numeric.getInt("temporalDistance") == 0,
                    arm + " frozen mixed-multiplicity component costs");
        }
        if (measured) {
            check(result.status() == NativeOperationComparison.Status.UNCHECKABLE
                    && result.reason().equals("MIXED_MULTIPLICITY_ORDER_UNSUPPORTED"),
                    "published v42 mixed-multiplicity boundary");
            return;
        }
        var actions = checkedMixedActions(p, result);
        Set<Integer> source = new HashSet<>(), target = new HashSet<>();
        boolean delete = p.right.normalizedForms().get(0).getMatrixQuantiVars().isEmpty();
        String populatedSide = delete || cost == 0 ? "source" : "target";
        String kind = cost == 0 ? "keep" : (delete ? "delete" : "insert");
        List<String> replayedOrder = new ArrayList<>();
        int total = 0;
        for (Object item : actions) {
            var action = (JSONObject) item;
            total += action.getInt("cost");
            if (!action.getString("stage").equals("declaration")) continue;
            replayedOrder.add(action.getJSONArray(populatedSide + "Tuple").getString(2));
            check(action.getString("kind").equals(kind) && action.getInt("cost") == (cost == 0 ? 0 : 1),
                    "native declaration action and charge");
            checkDeclarationAction(action, "source", p.left, source);
            checkDeclarationAction(action, "target", p.right, target);
        }
        check(replayedOrder.equals(expectedOrder), "native multiplicity order for equal carriers");
        check(total == cost, "full native program cost");

        for (String arm : List.of("fast", "certified")) {
            var tampered = copy(report);
            var components = tampered.getJSONObject(arm).getJSONObject("declarationSlice").getJSONArray("components");
            var tuple = components.getJSONObject(components.length() - 1).getJSONObject("receipt")
                    .getJSONArray(populatedSide).getJSONObject(0).getJSONArray("tuple");
            tuple.put(2, tuple.getString(2).equals("SET") ? "ONE" : "SET");
            invalid(p, tampered, arm + " receipt cannot exchange the cardinalities of source binders");
        }
    }

    private static void mixedMultiplicity(Path root, boolean measured) throws Exception {
        String source = "sig A { r,s:set A } pred inv { all x:set A, y:A | y in x.r and y in x.s } pred invc { some A }";
        var original = pair(source, "inv", "invc");
        var reordered = pair(source.replace("x:set A, y:A", "y:A, x:set A"), "inv", "invc");
        checkMixedPrefix(original.left, List.of("x", "y"), QuantiVar.Quantifier.ALL, QuantiVar.Cardinality.SET);
        checkMixedPrefix(reordered.left, List.of("y", "x"), QuantiVar.Quantifier.ALL, QuantiVar.Cardinality.SET);
        var equivalent = new Pair(original.left, reordered.left, original.exactLeft, reordered.exactLeft);
        var oneSet = List.of("ONE", "SET");
        checkMixedDirections(original, 13, oneSet, root, "multiplicity-boundary", measured);
        checkMixedDirections(reordered, 13, oneSet, root, "multiplicity-reordered", measured);
        checkMixedDirections(equivalent, 0, oneSet, root, "multiplicity-equivalent", measured);

        var existential = pair("sig A { r,s:set A } pred inv { some x:some A, y:A | y.r in x and y.s in x } pred invc { some A }",
                "inv", "invc");
        checkMixedPrefix(existential.left, List.of("x", "y"), QuantiVar.Quantifier.SOME, QuantiVar.Cardinality.SOME);
        checkMixedDirections(existential, 13, List.of("ONE", "SOME"), root, "multiplicity-existential", measured);
    }

    private static NativeOperationComparison.Result checkDeclarationCosts(Pair p, Path receipt,
            int[] expectedFast, int[] expectedCertified) throws Exception {
        var fast = Canonical.distanceBreakdown(p.left, p.right);
        var certified = CanonicalAlloyPipeline.distanceEvaluation(p.exactLeft, p.exactRight);
        int[] fastCosts = {fast.distance(), fast.temporalDistance(), fast.quantifierDistance(), fast.matrixDistance()};
        int[] certifiedCosts = {certified.distance(), certified.temporalDistance(), certified.quantifierDistance(), certified.matrixDistance()};
        check(Arrays.equals(expectedFast, fastCosts), "fast mixed declaration costs: " + Arrays.toString(fastCosts));
        check(Arrays.equals(expectedCertified, certifiedCosts), "certified mixed declaration costs: " + Arrays.toString(certifiedCosts));
        var result = compare(p).bindScanCosts(fastCosts, certifiedCosts);
        Files.writeString(receipt, result.evidence().toString(2), StandardOpenOption.CREATE_NEW);
        return result;
    }

    private static void mixedBinderBudget() throws Exception {
        var pair = pair("sig A, B, C, D, E, F, G {} sig S { r: A->B->C->D->E->F->G } "
                + "pred inv { all a:set A, b:B, c:C, d:D, e:E, f:F, g:G | a->b->c->d->e->f->g in S.r } "
                + "pred invc { some S }", "inv", "invc");
        var prefix = pair.left.normalizedForms().get(0).getMatrixQuantiVars();
        check(prefix.size() == 7 && prefix.stream().allMatch(q -> q.getQuantifier() == QuantiVar.Quantifier.ALL)
                && prefix.get(0).getCardinality() == QuantiVar.Cardinality.SET
                && prefix.subList(1, 7).stream().allMatch(q -> q.getCardinality() == QuantiVar.Cardinality.ONE),
                "seven retained binders share an ALL block with two multiplicities");
        check(pair.right.normalizedForms().get(0).getMatrixQuantiVars().isEmpty(), "the opposite endpoint is binder-free");
        for (var p : List.of(pair, new Pair(pair.right, pair.left, pair.exactRight, pair.exactLeft))) {
            var result = compare(p);
            check(result.status() == NativeOperationComparison.Status.UNCHECKABLE && result.reason().equals("BINDER_BUDGET"),
                    "the seven-binder endpoint reports its budget in either direction: " + result.reason());
        }
    }

    private static void checkDependentDomains(Pair forward) {
        checkDependentDomains(forward, 2);
    }

    private static void checkDependentDomains(Pair forward, int count) {
        for (var endpoint : List.of(forward.left, forward.right)) {
            var prefix = endpoint.normalizedForms().get(0).getMatrixQuantiVars();
            check(prefix.size() == count, "each source declaration survives");
            for (int i = 1; i < count; i++)
                check(prefix.get(i).getDeclarationFrames().size() == 1
                        && prefix.get(i).getDeclarationFrames().get(0).dependencies().equals(List.of(prefix.get(i - 1))),
                        "the frozen source domain reads its immediate predecessor at " + i);
        }
    }

    private static void dependentCardinalityEdit(Path root, boolean measured) throws Exception {
        String model = "sig A { r, s: set A } sig B in A {} "
                + "pred inv { all x: one A, y: one x | x.r = y } "
                + "pred invc { all x: one A, y: set x | x.r = y }";
        var original = pair(model, "inv", "invc");
        checkDependentCardinalityEdit(original, root, "dependent-cardinality", measured);
        if (!measured) checkDependentReceiptFields(original);
        var renamed = pair(model.replace("all x: one A, y: set x | x.r = y",
                "all owner: one A, child: set owner | owner.r = child"), "inv", "invc");
        checkDependentCardinalityEdit(renamed, root, "renamed-dependent-cardinality", measured);

        var changed = pair(model.replace("y: set x |", "y: set x.r |"), "inv", "invc");
        checkDependentDomains(changed);
        var from = original.right.normalizedForms().get(0).getMatrixQuantiVars().get(1);
        var to = changed.right.normalizedForms().get(0).getMatrixQuantiVars().get(1);
        check(from.getExactAlloyType().equals(to.getExactAlloyType())
                && !from.getDeclarationFrames().get(0).domain().equals(to.getDeclarationFrames().get(0).domain()),
                "x and x.r retain the same Alloy type but different source domains");
        for (boolean backwards : List.of(false, true)) {
            var foreign = backwards ? new Pair(changed.right, changed.left, changed.exactRight, changed.exactLeft) : changed;
            var genuine = backwards ? new Pair(original.right, original.left, original.exactRight, original.exactLeft) : original;
            var report = compare(genuine).evidence().getJSONObject("diagnostic");
            var current = compare(foreign);
            var reused = NativeOperationComparison.compareCaptured(foreign.left, foreign.right, report);
            if (measured) {
                for (var rejected : List.of(current, reused))
                    check(rejected.status() == NativeOperationComparison.Status.UNCHECKABLE
                            && rejected.reason().equals("MIXED_MULTIPLICITY_ORDER_UNSUPPORTED"),
                            "measured boundary for a change of dependent range");
                continue;
            }
            // The declaration update costs one. Replacing the guard's x leaf by
            // join(x,r) changes one node and inserts two children (inverse on reversal).
            var f = Canonical.distanceBreakdown(foreign.left, foreign.right);
            var c = CanonicalAlloyPipeline.distanceEvaluation(foreign.exactLeft, foreign.exactRight);
            var fast = new int[]{f.distance(), f.temporalDistance(), f.quantifierDistance(), f.matrixDistance()};
            var cert = new int[]{c.distance(), c.temporalDistance(), c.quantifierDistance(), c.matrixDistance()};
            var expected = new int[]{4, 0, 1, 3};
            check(Arrays.equals(fast, expected) && Arrays.equals(cert, expected), "changed dependent range costs");
            var actions = checkedMixedActions(foreign, current.bindScanCosts(fast, cert));
            var update = actions.getJSONObject(2);
            check(update.getString("kind").equals("update") && update.getInt("source") == 1
                    && update.getInt("target") == 1 && update.getInt("cost") == 1, "pay the dependent declaration");
            var guards = current.evidence().getJSONArray("guardedCarrierMatrixActions");
            check(guards.length() == 2, "both dependent range guards have native witnesses");
            String largerSide = backwards ? "source" : "target";
            for (Object value : guards) {
                var guard = (JSONObject) value;
                check(guard.getInt("ordinal") == 1 && guard.getJSONArray("ownerOrdinals").toList().equals(List.of(0)),
                        "the selected guard reads the original domain owner");
                if (!guard.getString("side").equals(largerSide)) continue;
                for (Object item : actions) {
                    var op = (JSONObject) item;
                    if (op.getString("stage").equals("matrix") && op.getInt("cost") > 0)
                        check(op.getString(largerSide).startsWith(guard.getString("matrixPath") + "/"),
                                "charge the three edits to the selected domain guard");
                }
            }
            check(reused.status() == NativeOperationComparison.Status.INVALID_REPLAY,
                    "a different dependent domain rejects the cardinality-only receipt");
        }
    }

    private static void checkDependentReceiptFields(Pair p) {
        var report = compare(p).evidence().getJSONObject("diagnostic");
        var fabricated = copy(report);
        var projected = fabricated.getJSONObject("certified").getJSONArray("sourceBindingContexts")
                .getJSONObject(0).getJSONArray("bindings").getJSONObject(1).getJSONArray("dependencies");
        check(projected.isEmpty(), "the projection leaves the source-frame dependency implicit");
        projected.put(0);
        invalid(p, fabricated, "fabricated certified projected dependency");

        var missingRow = copy(report);
        var bindings = missingRow.getJSONObject("fast").getJSONArray("sourceBindingContexts").getJSONObject(0).getJSONArray("bindings");
        check(bindings.remove(1) != null, "remove the dependent's Fast binding row");
        invalid(p, missingRow, "missing Fast source binding row");

        var missingMap = copy(report);
        var removed = missingMap.getJSONObject("fast").remove("selectedPaidDeclarationCorrespondence");
        check(removed instanceof JSONObject paid && paid.length() == 1, "one Fast paid link belongs to the original receipt");
        invalid(p, missingMap, "omitted Fast paid map");

        var missingLink = copy(report);
        var paid = missingLink.getJSONObject("fast").getJSONObject("selectedPaidDeclarationCorrespondence");
        paid.remove(paid.keys().next());
        invalid(p, missingLink, "empty Fast paid map");
    }

    private static void checkDependentCardinalityEdit(Pair forward, Path root, String label, boolean measured) throws Exception {
        checkDependentDomains(forward);
        var reverse = new Pair(forward.right, forward.left, forward.exactRight, forward.exactLeft);
        int[] oneEdit = {1, 0, 1, 0};
        int[] expectedFast = measured ? new int[]{3, 0, 1, 2} : oneEdit;
        for (var p : List.of(forward, reverse)) {
            String direction = p == forward ? "forward" : "reverse";
            var result = checkDeclarationCosts(p, root.resolve(label + "-" + direction + ".json"), expectedFast, oneEdit);
            if (measured) {
                check(result.status() == NativeOperationComparison.Status.UNCHECKABLE
                        && result.reason().equals("MIXED_MULTIPLICITY_ORDER_UNSUPPORTED"), "published dependent cardinality boundary");
                continue;
            }
            var actions = checkedMixedActions(p, result);
            var permutation = actions.getJSONObject(0);
            check(permutation.getString("stage").equals("declarationPermutation")
                    && permutation.getJSONArray("source").toList().equals(List.of(0, 1))
                    && permutation.getJSONArray("target").toList().equals(List.of(0, 1)), "both owners precede their dependent");
            for (int i = 0; i < 2; i++) {
                var action = actions.getJSONObject(i + 1);
                check(action.getString("stage").equals("declaration") && action.getInt("source") == i && action.getInt("target") == i
                        && action.getInt("cost") == i && action.getString("kind").equals(i == 0 ? "keep" : "update"),
                        "keep the owner x and charge only the changed cardinality of y");
            }
            var report = result.evidence().getJSONObject("diagnostic");
            for (String arm : List.of("fast", "certified")) {
                var tampered = copy(report);
                var components = tampered.getJSONObject(arm).getJSONObject("declarationSlice").getJSONArray("components");
                var edits = components.getJSONObject(components.length() - 1).getJSONObject("receipt").getJSONArray("operations");
                edits.getJSONObject(1).put("rightIndex", 0);
                invalid(p, tampered, arm + " cannot assign the dependent's paid update to its owner");
            }
        }
    }

    private static void dependentMixedPair(Path root, boolean measured) throws Exception {
        String declarations = "sig A { r:set A } ";
        checkOrderedDependencyEdits(root, measured, declarations
                + "pred inv { all x:A, y:x | x.r = y } pred invc { all x:set A, y:lone x | x.r = y }",
                "dependent-two-edits", List.of(1, 1), 0, new int[]{2, 0, 2, 0}, new int[]{2, 0, 2, 0});
        checkOrderedDependencyEdits(root, measured, declarations
                + "pred inv { all x:set A, y:lone x | x.r = y } pred invc { all x:set A, y:set x | x.r = y }",
                "dependent-original-order", List.of(0, 1), 0, new int[]{1, 0, 1, 0}, new int[]{5, 0, 1, 4});
        checkOrderedDependencyEdits(root, measured, declarations
                + "pred inv { all x:one A, y:set x.r | x.r = y } pred invc { all x:set A, y:lone x.r | y.r = x }",
                "dependent-crossed-owners", List.of(1, 1), 2, new int[]{4, 0, 1, 3}, new int[]{3, 0, 1, 2});
        checkOrderedDependencyEdits(root, measured, "sig A { r, s:set A } "
                + "pred inv { all x:A, y:x | x.r = y } pred invc { all x:A, y:set x | x.s = y }",
                "dependent-body-field", List.of(0, 1), 1, new int[]{4, 0, 1, 3}, new int[]{2, 0, 1, 1});
        stableDependentChain(root, measured);
    }

    private static void stableDependentChain(Path root, boolean measured) throws Exception {
        String domains = "sig A { r, s:set A } pred inv { all x:set A, y:one x.r, z:one y.r | x.r = y and y.s = z } ";
        String renamed = "pred invc { all a:set A, b:one a.r, c:one b.r | ";
        var charges = List.of(0, 0, 0);
        int[] zero = {0, 0, 0, 0}, priorFlip = {2, 0, 0, 2};
        checkOrderedDependencyEdits(root, measured, domains + renamed + "a.r = b and b.s = c }",
                "unchanged-dependent-chain", charges, 0, zero, zero);
        checkOrderedDependencyEdits(root, measured, domains + renamed + "a.r = c and c.s = b }",
                "flipped-dependent-chain", charges, 3, priorFlip, priorFlip);

        // All declaration tuples still agree when c reads a rather than b.
        // An edit of this owner cannot reuse the zero-cost keep path.
        var changed = pair(domains + renamed.replace("c:one b.r", "c:one a.r") + "a.r = b and b.s = c }", "inv", "invc");
        for (var p : List.of(changed, new Pair(changed.right, changed.left, changed.exactRight, changed.exactLeft))) {
            var rejected = compare(p);
            check(rejected.status() == NativeOperationComparison.Status.UNCHECKABLE
                    && rejected.reason().equals("MIXED_MULTIPLICITY_ORDER_UNSUPPORTED"), "crossed predecessor on an unpaid chain");
        }
    }

    private static void checkOrderedDependencyEdits(Path root, boolean measured, String source, String label,
            List<Integer> charges, int matrixCost, int[] measuredFast, int[] measuredCertified) throws Exception {
        var forward = pair(source, "inv", "invc");
        checkDependentDomains(forward, charges.size());
        var reverse = new Pair(forward.right, forward.left, forward.exactRight, forward.exactLeft);
        int declarationCost = charges.stream().mapToInt(Integer::intValue).sum();
        int[] workspace = {declarationCost + matrixCost, 0, declarationCost, matrixCost};
        for (boolean backwards : List.of(false, true)) {
            var p = backwards ? reverse : forward;
            var result = checkDeclarationCosts(p, root.resolve(label + (backwards ? "-reverse" : "-forward") + ".json"),
                    measured ? measuredFast : workspace, measured ? measuredCertified : workspace);
            if (measured) {
                check(result.status() == NativeOperationComparison.Status.UNCHECKABLE
                        && result.reason().equals("MIXED_MULTIPLICITY_ORDER_UNSUPPORTED"), "measured dependent binder boundary");
                continue;
            }
            var actions = checkedMixedActions(p, result);
            var originalOrder = java.util.stream.IntStream.range(0, charges.size()).boxed().toList();
            for (String side : List.of("source", "target"))
                check(actions.getJSONObject(0).getJSONArray(side).toList().equals(originalOrder), "a dependency fixes the native order");
            for (int i = 0; i < charges.size(); i++) {
                var action = actions.getJSONObject(i + 1);
                check(action.getString("stage").equals("declaration") && action.getInt("source") == i && action.getInt("target") == i
                        && action.getInt("cost") == charges.get(i) && action.getString("kind").equals(charges.get(i) == 0 ? "keep" : "update"),
                        "the original owner receives the recorded charge");
            }
            var bad = copy(result.evidence().getJSONObject("diagnostic"));
            int last = charges.size() - 1;
            bad.getJSONObject("certified").getJSONArray("selectedGlobalMapping").put(last - 1, last).put(last, last - 1);
            invalid(p, bad, "a dependent cannot be transported to its own predecessor");
            if (declarationCost == 0) {
                for (String arm : List.of("fast", "certified")) {
                    var fabricated = copy(result.evidence().getJSONObject("diagnostic"));
                    var payment = fabricated.getJSONObject(arm).getJSONObject(arm.equals("fast")
                            ? "selectedPaidDeclarationCorrespondence" : "selectedQuantifierCorrespondence");
                    check(payment.isEmpty(), "a kept chain has no paid links");
                    payment.put(arm.equals("fast") ? "_q0" : "0", arm.equals("fast") ? "_q0" : 0);
                    invalid(p, fabricated, arm + " rejects a payment for a zero-cost keep");

                    rejectForgedChainProgram(p, result.evidence().getJSONObject("diagnostic"), arm, matrixCost);
                }
            }
        }
    }

    private static void rejectForgedChainProgram(Pair p, JSONObject report, String arm, int matrixCost) {
        var forged = copy(report);
        var operations = forged.getJSONObject(arm).getJSONArray("phases").getJSONObject(0)
                .getJSONObject("program").getJSONArray("operations");
        if (matrixCost == 0) {
            operations.getJSONObject(0).getJSONObject("after").put("head", "foreign matrix node");
        } else {
            var charged = new ArrayList<JSONObject>();
            for (Object item : operations) {
                var operation = (JSONObject) item;
                if (operation.getInt("cost") == 1) charged.add(operation);
            }
            check(charged.size() == matrixCost, arm + " emits all three body edits");
            charged.get(0).put("cost", 0);
        }
        invalid(p, forged, arm + " executable matrix edit disagrees with its fixed derivation");
    }

    private static void paidMixedSwap(Path root, boolean measured) throws Exception {
        String model = "sig A { r,s:set A } "
                + "pred inv { all x:lone A, y:set A | y in x.r and y in x.s } "
                + "pred invc { all x:one A, y:one A | x in y.r and x in y.s }";
        var original = pair(model, "inv", "invc");
        var reverse = new Pair(original.right, original.left, original.exactRight, original.exactLeft);
        int[] expected = {2, 0, 2, 0};
        for (boolean backwards : List.of(false, true)) {
            var p = backwards ? reverse : original;
            String direction = backwards ? "reverse" : "forward";
            var result = checkDeclarationCosts(p, root.resolve("multiplicity-paid-swap-" + direction + ".json"), expected, expected);
            if (measured) {
                check(result.status() == NativeOperationComparison.Status.UNCHECKABLE
                        && result.reason().equals("MIXED_MULTIPLICITY_ORDER_UNSUPPORTED"),
                        "published v42 paid mixed swap correspondence boundary");
                continue;
            }
            var actions = checkedMixedActions(p, result);
            var permutation = actions.getJSONObject(0);
            var sourceOrder = backwards ? List.of(1, 0) : List.of(0, 1);
            var targetOrder = backwards ? List.of(0, 1) : List.of(1, 0);
            check(permutation.getString("stage").equals("declarationPermutation")
                    && permutation.getJSONArray("source").toList().equals(sourceOrder)
                    && permutation.getJSONArray("target").toList().equals(targetOrder), "only the two ONE binders exchange");
            for (int i = 0; i < 2; i++) {
                var action = actions.getJSONObject(i + 1);
                check(action.getString("stage").equals("declaration") && action.getString("kind").equals("update")
                        && action.getInt("source") == sourceOrder.get(i) && action.getInt("target") == targetOrder.get(i)
                        && action.getInt("cost") == 1, "paid update links the exchanged source and target ordinals");
            }
        }
    }

    private static void checkMixedDirections(Pair p, int cost, List<String> order, Path root, String filename, boolean measured)
            throws Exception {
        checkMixedPair(p, cost, order, root.resolve(filename + ".json"), measured);
        var reverse = new Pair(p.right, p.left, p.exactRight, p.exactLeft);
        checkMixedPair(reverse, cost, order, root.resolve(filename + "-reverse.json"), measured);
    }

    public static void main(String[] args)throws Exception {
        if (args.length > 2 || args.length == 2 && !args[1].equals("--measured-v34"))
            throw new IllegalArgumentException("Usage: NativeOperationComparisonTest [receipt-directory [--measured-v34]]");
        Path root=args.length==0?Files.createTempDirectory("native-operation-comparison-"):Path.of(args[0]);Files.createDirectories(root);
        var evidence=new JSONArray();
        for(var witness:List.of(new String[]{"SASEHD8jPo2HgsuoJ_inv14","inv14","27"},new String[]{"JoNXaXfKNJzGh3BFa_inv12","inv12","22"})) {
            String text=Files.readString(Path.of("classified-data/classroom_fol/both",witness[0]+".als"));var p=pair(text,witness[1],witness[1]+"c");
            for(int direction=0;direction<2;direction++) {
                var q=direction==0?p:new Pair(p.right,p.left,p.exactRight,p.exactLeft);var result=compare(q);
                Files.writeString(root.resolve(witness[0]+"-"+direction+".json"),result.evidence().toString(2),StandardOpenOption.CREATE_NEW);
                check(result.status()==NativeOperationComparison.Status.MATCHED,"natural source typed replay/operation equality "+witness[0]+" "+direction+": "+result.evidence());
                var report=result.evidence().getJSONObject("diagnostic");int total=Integer.parseInt(witness[2]);
                check(report.getJSONObject("fast").getInt("distance")==total && report.getJSONObject("certified").getInt("distance")==total,"natural scalar unchanged");
                check(NativeOperationComparison.compareCaptured(q.left,q.right,report).status()==NativeOperationComparison.Status.MATCHED,"independent captured replay");
                var alias=copy(report);var immutable=NativeOperationComparison.compareCaptured(q.left,q.right,alias);
                alias.getJSONObject("fast").put("distance",-1);
                check(immutable.evidence().getJSONObject("diagnostic").getJSONObject("fast").getInt("distance")==total,"checked result retains immutable receipt snapshot");
                var bad=copy(report);bad.getJSONArray("nativeOperationEndpoints").put(0,"foreign-source");invalid(q,bad,"source substitution");
                bad=copy(report);bad.getJSONObject("fast").getJSONArray("phases").getJSONObject(0).getJSONObject("alphaMapping").put("foreign","_q0");invalid(q,bad,"binder corruption");
                bad=copy(report);bad.getJSONObject("fast").getJSONObject("declarationSlice").getJSONArray("components").getJSONObject(0)
                        .getJSONObject("receipt").getJSONArray("source").getJSONObject(0).getJSONArray("tuple").put(1,"foreign-type");invalid(q,bad,"type corruption");
                bad=copy(report);bad.getJSONObject("fast").getJSONArray("phases").getJSONObject(0).getJSONObject("receipt").put("cost",-1);invalid(q,bad,"matrix charge corruption");
                bad=copy(report);bad.getJSONObject("certified").getJSONObject("selectedDeclarationPermutation").getJSONArray("left").put(0,999);invalid(q,bad,"source permutation corruption");
                bad=copy(report);bad.getJSONObject("fast").put("declarationSlice",new JSONObject().put("status","BLOCKED"));
                check(NativeOperationComparison.compareCaptured(q.left,q.right,bad).status()==NativeOperationComparison.Status.UNCHECKABLE,"missing receipt not matched or invented mismatch");
                int[] drift={total+1,0,report.getJSONObject("fast").getInt("quantifierDistance"),report.getJSONObject("fast").getInt("matrixDistance")+1};
                check(result.bindScanCosts(drift,drift).status()==NativeOperationComparison.Status.INVALID_REPLAY,"both recaptured arms drift from exact scan arrays");
                evidence.put(new JSONObject().put("source",witness[0]).put("direction",direction).put("status",result.status().name()));
            }
        }
        var temporal=pair("sig A {} pred inv { always some A } pred invc { eventually no A }","inv","invc");
        var temporalResult=compare(temporal);
        check(temporalResult.status()==NativeOperationComparison.Status.MATCHED
                &&temporalResult.evidence().getBoolean("orderedBlockEffectsEqual")
                &&temporalResult.evidence().getBoolean("allNativeEntriesRetained"),"source-linked temporal native blocks including zero operations");
        var grouped=pair("sig A { r:set A } pred inv { all x:A | some x.r implies (one y,z:A | y in x.r and z in y.r) } pred invc { some A }","inv","invc");
        check(groupedOwner(grouped.left.normalizedForms().get(0).getCertificationMatrixEGraph()),"negative fixture actually retains grouped local source owner");
        var groupedResult=compare(grouped);
        Files.writeString(root.resolve("grouped-boundary.json"),groupedResult.evidence().toString(2),StandardOpenOption.CREATE_NEW);
        check(groupedResult.status()==NativeOperationComparison.Status.MATCHED
                && groupedResult.evidence().getBoolean("sourceCertificatesChecked")
                && groupedResult.evidence().getJSONArray("fastActions").similar(groupedResult.evidence().getJSONArray("certifiedActions")),
                "retained grouped owner uses its actual selected representative: "+groupedResult.evidence());
        mixedMultiplicity(root, args.length == 2);
        paidMixedSwap(root, args.length == 2);
        dependentMixedPair(root, args.length == 2);
        dependentCardinalityEdit(root, args.length == 2);
        mixedBinderBudget();
        try { NativeOperationComparison.uniqueOccurrence(List.of("same","same"),"same",Set.of());throw new AssertionError("Ambiguous occurrence matched"); }
        catch(RuntimeException expected){check(expected.getMessage().equals("AMBIGUOUS_OCCURRENCE_BIJECTION"),"ambiguity has explicit unchecked reason");}
        check(NativeOperationComparison.uniqueOccurrence(List.of("other","same"),"same",Set.of())==1,"unique occurrence bridge");
        var p=simple();var captured=compare(p);
        Files.writeString(root.resolve("reduced-captured.json"),captured.evidence().toString(2),StandardOpenOption.CREATE_NEW);
        check(captured.status()==NativeOperationComparison.Status.MATCHED || captured.status()==NativeOperationComparison.Status.MISMATCH,"reduced fixture fully checked");
        var different=differing(p,captured);
        Files.writeString(root.resolve("different-valid-actions.json"),different.evidence().toString(2),StandardOpenOption.CREATE_NEW);
        check(different.status()==NativeOperationComparison.Status.MISMATCH,"equal costs but distinct independently valid action orders");
        check(different.evidence().has("firstDifference") && different.evidence().getBoolean("fixedChoiceReplaysChecked"),"first action discrepancy after independent replay");
        evidence.put(new JSONObject().put("reducedCapturedStatus",captured.status().name()).put("syntheticReorderingUsed",captured.status()!=NativeOperationComparison.Status.MISMATCH));
        Files.writeString(root.resolve("checks.json"),new JSONObject().put("checks",checks).put("cases",evidence).put("certificationStatus","BLOCKED").toString(2),StandardOpenOption.CREATE_NEW);
        System.out.println("NativeOperationComparisonTest: "+checks+" checks passed; real reduced capture="+captured.status());
    }
}
