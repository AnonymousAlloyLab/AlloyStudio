package is.fivefivefive.CanDis.augmentation.rules;

import edu.mit.csail.sdg.ast.Sig;
import java.util.*;

/** Witness sets for one-variable quantifiers. All bound indices are one-based
 *  distances to declarations. Null means that no justified projection was found. */
final class WitnessProjection {
    private final Map<String,Sig> sigs;
    private final Map<String,Sig.Field> fields;
    private final List<String> steps;
    private static final FormulaShape HERE = node("bound:1");
    private static final String SINGLE = "decl:1:false:false:false";

    WitnessProjection(Map<String,Sig> sigs, Map<String,Sig.Field> fields, List<String> steps) {
        this.sigs = sigs;
        this.fields = fields;
        this.steps = steps;
    }

    private static FormulaShape node(String tag, FormulaShape... xs) {
        return new FormulaShape(tag, List.of(xs));
    }
    private static FormulaShape left(FormulaShape t) { return t.children().get(0); }
    private static FormulaShape right(FormulaShape t) { return t.children().get(1); }
    static boolean quantified(FormulaShape t) {
        return t.tag().equals("qt:SOME") || t.tag().equals("qt:ONE")
                || t.children().stream().anyMatch(WitnessProjection::quantified);
    }

    // Only a resolved field's own domain is redundant. Overloaded fields retain
    // the owner in their tag. A restriction to a smaller subset is significant.
    FormulaShape stripOwner(FormulaShape t) {
        if (t.tag().equals("DOMAIN")) {
            var f = fields.get(right(t).tag());
            if (f != null && sigs.get(left(t).tag()) == f.sig) return right(t);
        }
        if (t.children().isEmpty()) return t;
        return new FormulaShape(t.tag(), t.children().stream().map(this::stripOwner).toList());
    }

    // Each returned column is an upper bound. A null entry gives only arity.
    private List<Sig> columns(FormulaShape t) {
        var sig = sigs.get(t.tag());
        if (sig != null) return List.of(sig);
        if (t.tag().startsWith("bound:")) return Collections.singletonList(null);
        var f = fields.get(t.tag());
        if (f != null) {
            var types = f.type().fold();
            if (types.size() != 1) return List.of();
            var a = new ArrayList<Sig>(types.get(0));
            a.set(0, f.sig);
            return a;
        }
        return switch (t.tag()) {
            case "TRANSPOSE" -> {
                var a = new ArrayList<>(columns(left(t)));
                Collections.reverse(a);
                yield a;
            }
            case "CLOSURE", "INTERSECT", "MINUS" -> columns(left(t));
            case "JOIN" -> {
                var a = columns(left(t));
                var b = columns(right(t));
                if (a.isEmpty() || b.isEmpty()) yield List.of();
                var joined = new ArrayList<>(a.subList(0, a.size()-1));
                joined.addAll(b.subList(1, b.size()));
                yield joined;
            }
            default -> List.of();
        };
    }

    private boolean covers(FormulaShape domain, FormulaShape value) {
        if (domain.equals(value)) return true;
        var type = columns(value);
        return type.size() == 1 && SideRules.subset(type.get(0), sigs.get(domain.tag()));
    }

    private static void factors(FormulaShape t, List<FormulaShape> out) {
        if (t.tag().equals("INTERSECT")) {
            factors(left(t), out);
            factors(right(t), out);
        } else if (!out.contains(t)) out.add(t);
    }

    private FormulaShape intersection(List<FormulaShape> values) {
        var terms = new ArrayList<FormulaShape>();
        for (var v : values) factors(v, terms);
        terms.sort(Comparator.comparing(FormulaShape::toString));
        for (int i = terms.size()-1; i >= 0; i--) {
            var d = terms.get(i);
            if (sigs.containsKey(d.tag()) && terms.stream().anyMatch(t -> t != d && covers(d, t)))
                terms.remove(i);
        }
        FormulaShape result = terms.get(0);
        for (int i = 1; i < terms.size(); i++) result = node("INTERSECT", result, terms.get(i));
        return result;
    }

    // Move a relational term outside exactly one binder. Never capture a
    // reference to that binder or traverse a nested declaration.
    private static FormulaShape outside(FormulaShape t) {
        if (t.tag().startsWith("bound:")) {
            int index = Integer.parseInt(t.tag().substring(6));
            return index == 1 ? null : node("bound:" + (index-1));
        }
        if (t.tag().startsWith("qt:") || t.tag().startsWith("decl:")) return null;
        if (t.children().isEmpty()) return t;
        var children = new ArrayList<FormulaShape>();
        for (var c : t.children()) {
            var lowered = outside(c);
            if (lowered == null) return null;
            children.add(lowered);
        }
        return new FormulaShape(t.tag(), List.copyOf(children));
    }

    private static void tuple(FormulaShape t, List<FormulaShape> out) {
        if (t.tag().equals("ARROW")) {
            tuple(left(t), out);
            tuple(right(t), out);
        } else out.add(t);
    }

    private boolean atom(FormulaShape t) {
        var s = sigs.get(t.tag());
        return t.tag().startsWith("bound:") || s != null && s.isOne != null;
    }

    // Given P(z), compute a unary relation containing precisely the satisfying z.
    private FormulaShape select(FormulaShape p) {
        if (p.tag().equals("AND")) {
            var terms = new ArrayList<FormulaShape>();
            for (var child : p.children()) {
                var factor = select(child);
                if (factor == null) return null;
                terms.add(factor);
            }
            return terms.isEmpty() ? null : intersection(terms);
        }
        if (!p.tag().equals("IN")) return null;
        var t = left(p);
        var r = right(p);
        if (t.equals(HERE)) return outside(r);
        // x in z.R means z in R.x, with the dual orientation for x in R.z.
        if (atom(t) && r.tag().equals("JOIN")) {
            if (left(r).equals(HERE) && columns(right(r)).size() == 2)
                return outside(node("JOIN", right(r), t));
            if (right(r).equals(HERE) && columns(left(r)).size() == 2)
                return outside(node("JOIN", t, left(r)));
        }
        var parts = new ArrayList<FormulaShape>();
        tuple(t, parts);
        if (parts.size() < 2 || parts.size() != columns(r).size()
                || !parts.stream().allMatch(this::atom) || Collections.frequency(parts, HERE) != 1)
            return null;
        // For x -> y -> z in R, fix the prefix from the left and suffix from the right.
        int pivot = parts.indexOf(HERE);
        for (int i = 0; i < pivot; i++) r = node("JOIN", parts.get(i), r);
        for (int i = parts.size()-1; i > pivot; i--) r = node("JOIN", r, parts.get(i));
        return outside(r);
    }

    // Existential projection is valid for an image. A unique source is not
    // necessarily a unique target, so there is deliberately no ONE analogue.
    private FormulaShape image(FormulaShape d, FormulaShape t) {
        var parts = new ArrayList<FormulaShape>();
        factors(t, parts);
        var terms = new ArrayList<FormulaShape>();
        FormulaShape edge = null;
        boolean forward = false;
        for (var p : parts) {
            var term = outside(p);
            if (term == null) {
                if (edge != null || !p.tag().equals("JOIN")) return null;
                forward = left(p).equals(HERE);
                if (!forward && !right(p).equals(HERE)) return null;
                var r = outside(forward ? right(p) : left(p));
                if (r == null || columns(r).size() != 2) return null;
                edge = r;
            } else terms.add(term);
        }
        if (edge == null) return null;
        if (!forward && !terms.isEmpty()) {
            steps.add("somePreimage");
            var preimage = node("JOIN", intersection(terms), edge);
            return multiplicity("SOME", intersection(List.of(preimage,d)));
        }
        steps.add(terms.isEmpty() ? "someImage" : "someRestrictedImage");
        terms.add(forward ? node("JOIN",d,edge) : node("JOIN",edge,d));
        return multiplicity("SOME", intersection(terms));
    }

    private FormulaShape multiplicity(String kind, FormulaShape t) {
        if (kind.equals("SOME") && t.tag().equals("JOIN")) {
            for (int i = 0; i < 2; i++) {
                var r = t.children().get(i);
                var d = t.children().get(1-i);
                var columns = columns(r);
                if (columns.size() == 2 && SideRules.subset(columns.get(1-i), sigs.get(d.tag()))) {
                    steps.add("someField");
                    return node(kind, r);
                }
            }
        }
        return node(kind, t);
    }

    private FormulaShape bind(String op, FormulaShape decl, FormulaShape body) {
        var d = left(left(decl));
        if (decl.tag().equals(SINGLE) && !op.equals("qt:ALL")) {
            var selected = select(body);
            if (selected != null) {
                String k = op.substring(3);
                steps.add(k.toLowerCase(Locale.ROOT) + "Witness");
                return multiplicity(k, intersection(List.of(d, selected)));
            }
            if (op.equals("qt:SOME") && body.tag().equals("SOME")) {
                var projected = image(d, left(body));
                if (projected != null) return projected;
            }
        }
        // Commute two independent, closed universal ranges only. Quantifiers
        // remaining inside the body require a deeper reindexing, so skip those.
        if (op.equals("qt:ALL") && decl.tag().equals(SINGLE) && body.tag().equals(op)
                && left(body).tag().equals(SINGLE) && sigs.containsKey(d.tag())) {
            var next = left(left(left(body)));
            if (sigs.containsKey(next.tag()) && d.tag().compareTo(next.tag()) > 0
                    && !hasBinder(right(body))) {
                return node(op, left(body), node(op, decl, swap(right(body))));
            }
        }
        return node(op, decl, body);
    }

    private static boolean hasBinder(FormulaShape t) {
        return t.tag().startsWith("qt:") || t.children().stream().anyMatch(WitnessProjection::hasBinder);
    }

    private static FormulaShape swap(FormulaShape t) {
        if (t.equals(HERE)) return node("bound:2");
        if (t.tag().equals("bound:2")) return HERE;
        return new FormulaShape(t.tag(), t.children().stream().map(WitnessProjection::swap).toList());
    }

    FormulaShape normalize(FormulaShape t) {
        if (t.children().isEmpty()) return t;
        var xs = t.children().stream().map(this::normalize).toList();
        var op = t.tag();
        if (op.startsWith("qt:")) {
            // Joint ONE and NO do not distribute into nested binders.
            if ((op.equals("qt:ONE") || op.equals("qt:NO")) && xs.size() > 2)
                return new FormulaShape(op, xs);
            var body = xs.get(xs.size()-1);
            for (int i = xs.size()-2; i >= 0; i--) {
                var decl = xs.get(i);
                body = bind(op, decl, body);
            }
            return body;
        }
        if (op.equals("INTERSECT")) return intersection(xs);
        if (op.equals("AND")) return new FormulaShape(op,
                xs.stream().sorted(Comparator.comparing(FormulaShape::toString)).toList());
        if (op.equals("SOME") || op.equals("ONE") || op.equals("NO"))
            return multiplicity(op, xs.get(0));
        return new FormulaShape(op, xs);
    }
}
