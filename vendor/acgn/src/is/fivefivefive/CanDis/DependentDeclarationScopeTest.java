package is.fivefivefive.CanDis;

import java.util.Arrays;
import java.util.List;
import java.util.StringJoiner;
import java.util.stream.IntStream;
import org.json.JSONArray;
import org.json.JSONObject;
import is.fivefivefive.CanDis.core.SourceDependencyScope;
import is.fivefivefive.CanDis.metric.DeclarationReplay;

import static is.fivefivefive.CanDis.NativeOperationComparisonTest.Pair;
import static is.fivefivefive.CanDis.NativeOperationComparisonTest.checkedMixedActions;

/** Exercises the original-owner path against cheaper and tied gapped alignments. */
public final class DependentDeclarationScopeTest {
    private enum Path { POSITIONAL, TIED, CHEAPER_GAPS, COSCOPED }

    private static void check(boolean ok, String message) {
        if (!ok) throw new AssertionError(message);
    }

    private static String predicate(String name, String variable, String cards, List<String> domains) {
        var declarations = new StringJoiner(", ");
        var body = new StringJoiner(" and ");
        for (int i = 0; i < cards.length(); i++) {
            var cardinality = switch (cards.charAt(i)) {
                case 'O' -> "one";
                case 'S' -> "set";
                case 'L' -> "lone";
                case 'M' -> "some";
                default -> throw new IllegalArgumentException(cards);
            };
            String domain = domains.isEmpty() ? (i == 0 ? "A" : variable + (i - 1) + ".r")
                    : domains.get(i).replace("@", variable);
            declarations.add(variable + i + ":" + cardinality + " " + domain);
            if (i > 0) body.add(variable + i + ".s = " + variable + (i - 1));
        }
        return "pred " + name + " { all " + declarations + " | " + body + " }";
    }

    private static void checkPair(String left, String right, Path path, String... domains) throws Exception {
        checkPredicates(left, right, path, predicate("beforeEdit", "x", left, List.of(domains)),
                predicate("afterEdit", "y", right, List.of(domains)));
    }

    private static void checkPredicates(String left, String right, Path path, String before, String after) throws Exception {
        checkPredicates(left, right, path, before, after, 0);
    }

    private static void checkPredicates(String left, String right, Path path, String before, String after,
            int matrixCost) throws Exception {
        var forward = NativeOperationComparisonTest.pair("sig A { r,s:set A } " + before + " " + after,
                "beforeEdit", "afterEdit");
        var reverse = new Pair(forward.right(), forward.left(), forward.exactRight(), forward.exactLeft());
        var ordinals = IntStream.range(0, left.length()).boxed().toList();
        int changes = (int) ordinals.stream().filter(i -> left.charAt(i) != right.charAt(i)).count();
        for (var p : List.of(forward, reverse)) {
            boolean admitted = SourceDependencyScope.admits(p.left().normalizedForms().get(0), p.right().normalizedForms().get(0));
            check(admitted == (path == Path.POSITIONAL || path == Path.TIED), "Unexpected admission for " + left + " / " + right);
            var result = NativeOperationComparisonTest.compare(p);
            if (path == Path.CHEAPER_GAPS) {
                checkRotation(p, result, p == forward, 4);
                continue;
            }
            if (path == Path.COSCOPED) {
                checkedMixedActions(p, result);
                var report = result.evidence().getJSONObject("diagnostic");
                for (String arm : List.of("fast", "certified"))
                    check(report.getJSONObject(arm).has("coScopedDeclarationDomains"), "Missing original domains");
                continue;
            }
            var fast = Canonical.distanceBreakdown(p.left(), p.right());
            var certified = CanonicalAlloyPipeline.distanceEvaluation(p.exactLeft(), p.exactRight());
            int[] f = {fast.distance(), fast.temporalDistance(), fast.quantifierDistance(), fast.matrixDistance()};
            int[] c = {certified.distance(), certified.temporalDistance(), certified.quantifierDistance(), certified.matrixDistance()};
            int[] expected = {changes + matrixCost, 0, changes, matrixCost};
            check(Arrays.equals(f, expected) && Arrays.equals(c, expected),
                    left + " / " + right + " expected " + Arrays.toString(expected)
                            + ", Fast " + Arrays.toString(f) + ", Certified " + Arrays.toString(c));
            var actions = checkedMixedActions(p, result.bindScanCosts(f, c));
            check(actions.getJSONObject(0).getJSONArray("source").toList().equals(ordinals)
                    && actions.getJSONObject(0).getJSONArray("target").toList().equals(ordinals),
                    "The paid path keeps the original source and target owners");
            for (int i : ordinals) {
                var move = actions.getJSONObject(i + 1);
                boolean changed = left.charAt(i) != right.charAt(i);
                check(move.getString("stage").equals("declaration") && move.getInt("source") == i
                        && move.getInt("target") == i && move.getInt("cost") == (changed ? 1 : 0)
                        && move.getString("kind").equals(changed ? "update" : "keep"),
                        "Incorrect original-owner action at slot " + i);
            }
            if (path == Path.TIED) rejectGappedMinimum(p, result);
            if (ordinals.size() == 7 && changes == 1) {
                var report = result.evidence().getJSONObject("diagnostic");
                var selected = report.getJSONObject("certified").getJSONArray("selectedGlobalMapping");
                int first = selected.getInt(0);
                selected.put(0, selected.getInt(1)).put(1, first);
                check(NativeOperationComparison.compareCaptured(p.left(), p.right(), report).status()
                        == NativeOperationComparison.Status.INVALID_REPLAY, "Accepted exchanged original owners");
            }
        }
    }

    private static void checkRotation(Pair p, NativeOperationComparison.Result result, boolean forward,
            int matrixCost) {
        var f = Canonical.distanceBreakdown(p.left(), p.right());
        var c = CanonicalAlloyPipeline.distanceEvaluation(p.exactLeft(), p.exactRight());
        int[] expected = {2 + matrixCost, 0, 2, matrixCost};
        int[] fast = {f.distance(), f.temporalDistance(), f.quantifierDistance(), f.matrixDistance()};
        int[] certified = {c.distance(), c.temporalDistance(), c.quantifierDistance(), c.matrixDistance()};
        check(Arrays.equals(fast, expected) && Arrays.equals(certified, expected),
                "Gapped scan costs " + Arrays.toString(fast) + " / " + Arrays.toString(certified));
        var actions = checkedMixedActions(p, result.bindScanCosts(fast, certified));
        for (int i = 0; i <= 4; i++) {
            var move = actions.getJSONObject(i + 1);
            int a = i == 4 ? -1 : i;
            int b = i - 1;
            int source = forward ? a : b, target = forward ? b : a;
            check(move.getString("stage").equals("declaration")
                    && (source < 0 ? move.isNull("source") : move.getInt("source") == source)
                    && (target < 0 ? move.isNull("target") : move.getInt("target") == target)
                    && move.getString("kind").equals(source < 0 ? "insert" : target < 0 ? "delete" : "keep")
                    && move.getInt("cost") == (source < 0 || target < 0 ? 1 : 0),
                    "Wrong original owner or charge on rotation action " + i);
        }
        for (String arm : List.of("fast", "certified")) {
            var report = result.evidence().getJSONObject("diagnostic");
            var side = report.getJSONObject(arm);
            if (arm.equals("fast")) {
                var mapping = side.getJSONArray("phases").getJSONObject(0).getJSONObject("alphaMapping");
                String absentSource = side.getJSONArray("sourceBindingContexts").getJSONObject(0)
                        .getJSONArray("bindings").getJSONObject(forward ? 0 : 3).getString("alphaName");
                String absentTarget = side.getJSONArray("targetBindingContexts").getJSONObject(0)
                        .getJSONArray("bindings").getJSONObject(forward ? 3 : 0).getString("alphaName");
                check(!mapping.has(absentSource) && !mapping.toMap().containsValue(absentTarget), "missing source/target gap");
                mapping.put(absentSource, absentTarget);
            } else {
                var mapping = side.getJSONArray("selectedGlobalMapping");
                int absentSource = mapping.toList().indexOf(-1);
                int absentTarget = IntStream.range(0, 4).filter(i -> !mapping.toList().contains(i)).findFirst().orElseThrow();
                mapping.put(absentSource, absentTarget);
            }
            check(NativeOperationComparison.compareCaptured(p.left(), p.right(), report).status()
                    == NativeOperationComparison.Status.INVALID_REPLAY, arm + " accepted a free completion of two gaps");
        }
    }

    // The two minimum-Q paths both pay one update and two gaps. Their matrix
    // costs are 7 and 8. Backtracing the first Q path picks 8 in reverse.
    private static void cheaperMatrixOnTiedGaps() throws Exception {
        String reads = " and some x.r and some y.r and some w.r and some z.r } ";
        var forward = NativeOperationComparisonTest.pair("sig A { r,s:set A } "
                + "pred p { all x:lone A, y:set x.r, w:set x.s, z:lone y.r | z.s=x" + reads
                + "pred q { all x:set A, y:lone x.r, w:lone x.s, z:set y.r | z.s=y" + reads, "p", "q");
        var reverse = new Pair(forward.right(), forward.left(), forward.exactRight(), forward.exactLeft());
        for (var p : List.of(forward, reverse)) {
            var f = Canonical.distanceBreakdown(p.left(), p.right());
            var c = CanonicalAlloyPipeline.distanceEvaluation(p.exactLeft(), p.exactRight());
            int[] fast = {f.distance(), f.temporalDistance(), f.quantifierDistance(), f.matrixDistance()};
            int[] certified = {c.distance(), c.temporalDistance(), c.quantifierDistance(), c.matrixDistance()};
            int[] expected = {10, 0, 3, 7};
            check(Arrays.equals(fast, expected) && Arrays.equals(certified, expected), "Wrong matrix cost on tied gaps");
            var actions = checkedMixedActions(p, NativeOperationComparisonTest.compare(p).bindScanCosts(fast, certified));
            for (int i = 0; i < 3; i++) {
                var diagonal = actions.getJSONObject(i + 2);
                check(diagonal.getString("stage").equals("declaration")
                        && diagonal.getInt("source") == (p == forward ? i : i + 1)
                        && diagonal.getInt("target") == (p == forward ? i + 1 : i)
                        && diagonal.getString("kind").equals(i == 1 ? "update" : "keep")
                        && diagonal.getInt("cost") == (i == 1 ? 1 : 0), "Selected wrong minimum-Q path");
            }
        }
    }

    private static List<DeclarationReplay.Atom> atoms(JSONArray rows) {
        return IntStream.range(0, rows.length()).mapToObj(rows::getJSONObject).map(row -> {
            var tuple = row.getJSONArray("tuple");
            return new DeclarationReplay.Atom(row.getString("occurrence"),
                    IntStream.range(0, tuple.length()).mapToObj(tuple::getString).toList(), row.getString("admission"));
        }).toList();
    }

    // This five-action path also attains cost four. Its surviving links change
    // the source owners, which a declaration-only minimum cannot detect.
    private static void rejectGappedMinimum(Pair p, NativeOperationComparison.Result result) {
        var path = List.of(new DeclarationReplay.Move(0, -1), new DeclarationReplay.Move(1, 0),
                new DeclarationReplay.Move(2, 1), new DeclarationReplay.Move(3, 2), new DeclarationReplay.Move(-1, 3));
        for (String arm : List.of("fast", "certified")) {
            JSONObject report = result.evidence().getJSONObject("diagnostic");
            var components = report.getJSONObject(arm).getJSONObject("declarationSlice").getJSONArray("components");
            var receipt = components.getJSONObject(components.length() - 1).getJSONObject("receipt");
            var shifted = DeclarationReplay.captureSelected(atoms(receipt.getJSONArray("source")),
                    atoms(receipt.getJSONArray("target")), path, 4);
            receipt.put("operations", shifted.getJSONArray("operations"));
            check(NativeOperationComparison.compareCaptured(p.left(), p.right(), report).status()
                    == NativeOperationComparison.Status.INVALID_REPLAY, arm + " accepted a foreign minimum path");
        }
    }

    private static void coScopedGuardTransport() throws Exception {
        var pair = NativeOperationComparisonTest.pair("sig A { r,s:set A } "
                + "pred p { all x:set A, y:set A, z:set x.r, w:lone y.s | x.r=y and z.s=w } "
                + "pred q { all x:lone A, y:lone A, z:lone y.r, w:lone x.s | x.r=y and z.s=w }", "p", "q");
        var reverse = new Pair(pair.right(), pair.left(), pair.exactRight(), pair.exactLeft());
        for (var direction : List.of(pair, reverse)) {
            var result = NativeOperationComparisonTest.compare(direction);
            // Three changed multiplicities and two redirected reads of earlier owners.
            int[] expected = {5, 0, 3, 2};
            var checked = result.bindScanCosts(expected, expected);
            checkedMixedActions(direction, checked);
            var evidence = checked.evidence();
            check(evidence.getJSONArray("guardedCarrierMatrixActions").length() == 4,
                    "Expected the two original range guards on each endpoint");
            for (String arm : List.of("fast", "certified")) {
                var report = evidence.getJSONObject("diagnostic");
                var old = report.getJSONObject(arm).getJSONObject("coScopedDeclarationDomains")
                        .getJSONArray("target").getJSONObject(2).getJSONArray("ownerOrdinals");
                int original = old.getInt(0);
                old.put(0, 1 - original);
                check(NativeOperationComparison.compareCaptured(direction.left(), direction.right(), report).status()
                        == NativeOperationComparison.Status.INVALID_REPLAY, arm + " accepted a substituted domain owner");
                old.put(0, original);
                var presentation = report.getJSONObject(arm).getJSONObject("selectedPaidDeclarationPresentation");
                var target = presentation.getJSONArray("targetOriginalOrdinals");
                int first = target.getInt(0);
                target.put(0, target.getInt(1)).put(1, first);
                check(NativeOperationComparison.compareCaptured(direction.left(), direction.right(), report).status()
                        == NativeOperationComparison.Status.INVALID_REPLAY, arm + " accepted an unexecuted tuple presentation");
                target.put(1, target.get(0)).put(0, first);
            }
        }
    }

    private static void fixedCoScopedParameters() throws Exception {
        String body = " | x.r=y and u.s=x and z.s=w and v.r=y } ";
        var pair = NativeOperationComparisonTest.pair("sig A { r,s:set A } "
                + "pred p[u:A,v:A] { all x:one A,y:set x.r,z:lone x.r,w:one x.s" + body
                + "pred q[u:A,v:A] { all x:set A,y:lone x.r,z:one x.r,w:one x.s" + body, "p", "q");
        var reverse = new Pair(pair.right(), pair.left(), pair.exactRight(), pair.exactLeft());
        for (var direction : List.of(pair, reverse)) {
            var result = NativeOperationComparisonTest.compare(direction);
            int[] expected = {9, 0, 0, 9};
            var actions = checkedMixedActions(direction, result.bindScanCosts(expected, expected));
            for (int i = 0; i < 2; i++) {
                var action = actions.getJSONObject(i);
                check(action.getString("role").equals("parameter") && action.getString("kind").equals("keep")
                        && action.getInt("source") == i && action.getInt("target") == i && action.getInt("cost") == 0,
                        "Positional parameter actions must precede the original quantified declaration program");
            }
            for (String arm : List.of("fast", "certified")) {
                var nativeTrace = arm.equals("fast") ? CanonicalRepairTraces.fast(direction.left(), direction.right())
                        : CanonicalRepairTraces.certified(direction.exactLeft(), direction.exactRight());
                var wire = nativeTrace.json();
                var program = arm.equals("fast") ? wire.getJSONObject("nativeParameterProgram")
                        : wire.getJSONArray("nativeDeclarationPrograms").getJSONObject(0);
                var source = program.getJSONArray("source");
                source.put(0, source.getJSONObject(1));
                try {
                    nativeTrace.replay(wire);
                    throw new AssertionError(arm + " replay accepted a different parameter with the same tuple");
                } catch (RuntimeException expectedFailure) {
                    // The two equal-type parameters have distinct source-issued occurrences.
                }
                var report = result.evidence().getJSONObject("diagnostic");
                var selected = report.getJSONObject(arm);
                program = arm.equals("fast") ? selected.getJSONObject("nativeParameterProgram")
                        : selected.getJSONArray("nativeDeclarationPrograms").getJSONObject(0);
                program.getJSONArray("operations").getJSONObject(0).put("rightIndex", 1);
                check(NativeOperationComparison.compareCaptured(direction.left(), direction.right(), report).status()
                        == NativeOperationComparison.Status.INVALID_REPLAY, arm + " accepted a reassigned parameter");
            }
        }
    }

    private static void independentNonSingletonRenaming() throws Exception {
        for (String card : List.of("lone", "some", "set")) {
            String prefix = " x:" + card + " A, y:" + card + " A";
            var pair = NativeOperationComparisonTest.pair("sig A { r,s:set A } "
                    + "pred p { all" + prefix + " | x in y.r and x in y.s } "
                    + "pred q { all" + prefix + " | y in x.r and y in x.s }", "p", "q");
            zeroCostRenaming(pair, List.of(1, 0));
        }
        // A three-cycle under an existential checks the direction of owner transport.
        var cycle = NativeOperationComparisonTest.pair("sig A { r,s:set A } "
                + "pred p { some x:set A,y:set A,z:set A | y.r=x and z.s=y } "
                + "pred q { some x:set A,y:set A,z:set A | z.r=y and x.s=z }", "p", "q");
        zeroCostRenaming(cycle, List.of(1, 2, 0));
    }

    private static void zeroCostRenaming(Pair pair, List<Integer> targetOrder) {
        var reverse = new Pair(pair.right(), pair.left(), pair.exactRight(), pair.exactLeft());
        var original = IntStream.range(0, targetOrder.size()).boxed().toList();
        var inverse = original.stream().map(targetOrder::indexOf).toList();
        for (var direction : List.of(pair, reverse)) {
            var result = NativeOperationComparisonTest.compare(direction);
            int[] zero = {0, 0, 0, 0};
            var actions = checkedMixedActions(direction, result.bindScanCosts(zero, zero));
            var expected = direction == pair ? targetOrder : inverse;
            var permutation = actions.getJSONObject(0);
            check(permutation.getJSONArray("source").toList().equals(original)
                    && permutation.getJSONArray("target").toList().equals(expected), "Wrong source binder renaming");
            for (int i = 0; i < original.size(); i++) {
                var keep = actions.getJSONObject(i + 1);
                check(keep.getString("kind").equals("keep") && keep.getInt("cost") == 0
                        && keep.getInt("source") == i && keep.getInt("target") == expected.get(i),
                        "Renamed variables must be linked to their native declaration keeps");
            }
            for (String arm : List.of("fast", "certified")) {
                var report = result.evidence().getJSONObject("diagnostic");
                report.getJSONObject(arm).getJSONObject("selectedPaidDeclarationPresentation")
                        .put("targetOriginalOrdinals", new JSONArray(original));
                check(NativeOperationComparison.compareCaptured(direction.left(), direction.right(), report).status()
                        == NativeOperationComparison.Status.INVALID_REPLAY, arm + " accepted a substituted identity order");
            }
        }
    }

    public static void main(String[] args) throws Exception {
        coScopedGuardTransport();
        fixedCoScopedParameters();
        independentNonSingletonRenaming();
        checkPair("OOSL", "OOSL", Path.POSITIONAL);
        checkPair("OOOS", "SSSO", Path.TIED);
        checkPair("OOOOO", "SLSLS", Path.POSITIONAL);
        checkPair("OOOOOO", "SLSLSL", Path.POSITIONAL);
        checkPair("SLSLSLS", "SLSLSLL", Path.POSITIONAL);
        checkPair("OOOOOOO", "SSSSSSS", Path.POSITIONAL);
        checkPair("OSOSOSOS", "LMLMLMLM", Path.POSITIONAL, "A", "@0.r", "@0.s", "@1.r",
                "@1.s", "@2.r", "@2.s", "(@3 + @4)");
        checkPair("SLSLSLS", "SLSLSLL", Path.COSCOPED, "A", "@0.r", "@0.r", "@1.s",
                "@2.s", "@3.r", "@4.r");
        checkPair("OSLOSLO", "SLOSLOS", Path.COSCOPED);
        String chain = "all a:one A, b:set a.r, c:lone b.r, d:set c.r, e:lone d.r, f:set e.r, g:one f.r | ";
        String uses = " and some b and some c and some d and some e and some f }";
        checkPredicates("OSLSLSO", "OSLSLSS", Path.POSITIONAL,
                "pred beforeEdit { " + chain + "g.s=a" + uses,
                "pred afterEdit { " + chain.replace("g:one", "g:set") + "g.s=b" + uses, 1);
        checkPair("OSLO", "SLOS", Path.CHEAPER_GAPS);
        cheaperMatrixOnTiedGaps();
        String fork = " | z.s=x and some x.r and some y.r and some w.r and some z.r }";
        var live = NativeOperationComparisonTest.pair("sig A { r,s:set A } "
                + "pred p { all x:one A, y:set x.r, w:lone x.s, z:one y.r" + fork
                + "pred q { all x:set A, y:lone x.r, w:one x.s, z:set y.r" + fork, "p", "q");
        var inverse = new Pair(live.right(), live.left(), live.exactRight(), live.exactLeft());
        checkRotation(live, NativeOperationComparisonTest.compare(live), true, 8);
        checkRotation(inverse, NativeOperationComparisonTest.compare(inverse), false, 8);
        checkPair("OOOO", "SLSL", Path.POSITIONAL, "A", "@0", "@0.r", "@0.s");
        checkPair("OOOO", "SLSL", Path.POSITIONAL, "A", "@0.r", "@0.s", "(@1 + @2)");
        checkPair("OOOO", "SLSL", Path.COSCOPED, "A", "@0", "@0", "@0.s");

        String flatFork = "pred beforeEdit { all x:one A, y:one x, z:one x.s | x.r=y and z.s=x }";
        String nestedFork = "pred afterEdit { all x:lone A | all y:some x, z:set x.s | x.r=y and z.s=x }";
        checkPredicates("OOO", "LMS", Path.COSCOPED, flatFork, nestedFork);
        String nestedChain = "pred beforeEdit { all x:one A | all y:one x, z:one y.s | x.r=y and z.s=x }";
        String editedChain = "pred afterEdit { all x:one A | all y:some x, z:set y.s | x.r=y and z.s=x }";
        checkPredicates("OOO", "OMS", Path.POSITIONAL, nestedChain, editedChain);
        checkPredicates("OOO", "LMS", Path.COSCOPED, nestedChain, editedChain.replace("x:one A", "x:lone A"));
        System.out.println("Original declaration paths checked for chains, forks, two-owner domains, ties and cheaper gaps");
    }
}
