package is.fivefivefive.CanDis.augmentation.rules;

import edu.mit.csail.sdg.ast.Sig;
import edu.mit.csail.sdg.parser.CompModule;
import java.util.*;

/**
 * Closed, static instances of docs/predicate-rules/proofs/EscapeLaws.lean.
 * The existing structural engine covers inclusionAsEmptyDifference (R0-REL-028
 * and SideRules.noDifference), disjointAsPointwiseExclusion (R0-BIND-002,
 * all_one_negative_membership_iff_intersection_empty), implicationAsDisjunction
 * (R0-CORE-004) and universalAsNoCounterexample (R0-CORE-011/012).
 * changeAbsorbedDisjunct is exactly the composition of two reductions by
 * existsAbsorbedByNonempty, so it needs no enumeration of alternative bodies.
 */
final class EscapeAlternatives {
    private final Map<String,Sig> sigs = new HashMap<>();
    private final Map<String,Integer> arities = new HashMap<>();
    private final Map<FormulaShape,List<String>> choices = new TreeMap<>(SideRules.ORDER);

    private EscapeAlternatives() {}

    private boolean declarations(CompModule module) {
        if (module.getAllReachableFacts().hasTemporal()) return false;
        for (Sig sig : module.getAllReachableSigs()) {
            if (sig.builtin) continue;
            String name = "sig:" + sig.label;
            if (sig.isVariable != null || sigs.put(name, sig) != null) return false;
            arities.put(name, 1);
            for (Sig.Field field : sig.getFields()) {
                if (field.isVariable != null || arities.put("field:" + sig.label + "/" + field.label,
                        field.type().arity()) != null) return false;
            }
        }
        return true;
    }

    private static FormulaShape at(FormulaShape t, int i) { return t.children().get(i); }
    private static FormulaShape binary(String tag, FormulaShape a, FormulaShape b) {
        return new FormulaShape(tag, List.of(a, b));
    }

    // Positive arity denotes an ordinary relation, zero a formula. Reject
    // integer terms, temporal constructs, calls and multiplicity arrows:
    // "r in A -> one B" is not plain set inclusion.
    private int type(FormulaShape term, int depth) {
        String op = term.tag();
        int n = term.children().size();
        if (n == 0) {
            if (op.startsWith("bound:")) {
                int index = Integer.parseInt(op.substring(6));
                return 0 < index && index <= depth ? 1 : -1;
            }
            if (op.equals("TRUE") || op.equals("FALSE")) return 0;
            return arities.getOrDefault(op, -1);
        }
        if (n == 2 && (op.equals("qt:ALL") || op.equals("qt:SOME"))) {
            var d = at(term, 0);
            if (!d.tag().equals("decl:1:false:false:false") || d.children().size() != 1) return -1;
            var domain = at(d, 0);
            return domain.tag().equals("ONEOF") && domain.children().size() == 1
                    && type(at(domain, 0), depth) == 1 && type(at(term, 1), depth + 1) == 0 ? 0 : -1;
        }
        int a = type(at(term, 0), depth);
        if (n == 1) return switch (op) {
            case "NOT" -> a == 0 ? 0 : -1;
            case "SOME", "NO", "LONE", "ONE" -> a > 0 ? 0 : -1;
            case "TRANSPOSE", "CLOSURE", "RCLOSURE" -> a == 2 ? 2 : -1;
            default -> -1;
        };
        if (n != 2) return -1;
        int b = type(at(term, 1), depth);
        return switch (op) {
            case "IMPLIES", "AND", "OR", "IFF" -> a == 0 && b == 0 ? 0 : -1;
            case "IN", "NOT_IN", "EQUALS", "NOT_EQUALS" -> a > 0 && a == b ? 0 : -1;
            case "MINUS", "PLUS", "INTERSECT" -> a > 0 && a == b ? a : -1;
            case "ARROW" -> a > 0 && b > 0 ? a + b : -1;
            case "JOIN" -> a > 0 && b > 0 && a + b > 2 ? a + b - 2 : -1;
            default -> -1;
        };
    }

    private static boolean sameDomain(FormulaShape occupied, FormulaShape quantified, String kind) {
        return occupied.tag().equals("SOME") && quantified.tag().equals(kind)
                && at(occupied, 0).equals(at(at(at(quantified, 0), 0), 0));
    }

    private void add(FormulaShape input, FormulaShape output, String theorem) {
        if (SideRules.ORDER.compare(output, input) < 0) choices.put(output, List.of("ESCAPE:" + theorem));
    }

    private void propose(FormulaShape input) {
        var a = at(input, 0);
        var b = at(input, 1);
        switch (input.tag()) {
            case "IN" -> {
                if (a.tag().equals("MINUS"))
                    add(input, binary("IN", binary("MINUS", at(a, 0), b), at(a, 1)), "differenceExchange");
                // Multiplicity on a field is per owner. Only whole signature
                // declarations supply these two global multiplicity premises.
                Sig small = sigs.get(b.tag()), inhabited = sigs.get(a.tag());
                if (small != null && (small.isLone != null || small.isOne != null)
                        && inhabited != null && (inhabited.isSome != null || inhabited.isOne != null))
                    add(input, binary("EQUALS", b, a), "equalityFromLoneAndSome");
            }
            case "AND" -> {
                if (a.tag().equals("IN") && b.tag().equals("IN")
                        && at(a, 0).equals(at(b, 1)) && at(a, 1).equals(at(b, 0)))
                    add(input, binary("EQUALS", at(a, 0), at(a, 1)), "equalityAsInclusions");
            }
            case "OR" -> {
                if (sameDomain(a, b, "qt:SOME")) add(input, a, "existsAbsorbedByNonempty");
                if (sameDomain(b, a, "qt:SOME")) add(input, b, "existsAbsorbedByNonempty");
            }
            case "IMPLIES" -> {
                if (sameDomain(a, b, "qt:ALL")) add(input, b, "nonemptyGuardOnUniversal");
            }
        }
    }

    static Map<FormulaShape,List<String>> candidates(CompModule m, FormulaShape term) {
        if (m == null || term == null || term.children().size() != 2
                || !Set.of("IN", "AND", "OR", "IMPLIES").contains(term.tag())) return Map.of();
        var reader = new EscapeAlternatives();
        try {
            if (!reader.declarations(m) || reader.type(term, 0) != 0) return Map.of();
            reader.propose(term);
            return Collections.unmodifiableMap(reader.choices);
        } catch (NumberFormatException unsupportedIndex) {
            return Map.of();
        }
    }
}
