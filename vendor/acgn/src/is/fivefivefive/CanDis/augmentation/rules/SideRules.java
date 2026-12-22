package is.fivefivefive.CanDis.augmentation.rules;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.*;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.CommandScopeFrame;
import java.nio.file.Path;
import java.util.*;

/** Whole-predicate rules for static models. Structural use has no command,
 * scope or bitwidth assumptions. The scoped reader also supports bounded counts. */
public final class SideRules {
    private record Rule(String id, String guard, FormulaShape left, FormulaShape right,
                        boolean binds) {}
    private static final String FILE = Path.of(System.getProperty("java.io.tmpdir"),
            "side-rules.als").toAbsolutePath().toString();
    private static final Set<String> CONNECTIVES = Set.of("NOT", "IMPLIES", "IFF", "AND", "OR");
    private static final Set<String> RELATIONS = Set.of("MINUS", "PLUS", "INTERSECT", "JOIN",
            "ARROW", "TRANSPOSE", "CLOSURE", "RCLOSURE");
    private static final Set<String> TESTS = Set.of("EQUALS", "NOT_EQUALS", "IN", "NOT_IN",
            "NO", "SOME", "ONE", "LONE", "GT", "CARDINALITY", "CAST2SIGINT", "const:NUMBER:0:");
    private static final List<Rule> RULES = load();
    private static final Set<String> QUANTIFIERS = Set.of("qt:ALL", "qt:NO", "qt:SOME", "qt:ONE", "qt:LONE");
    private static final java.util.regex.Pattern ATOM_DECL =
            java.util.regex.Pattern.compile("decl:([1-9][0-9]*):(?:true|false):false:false");
    private final CompModule module;
    private final Command command;
    private final Map<String, Sig> sigs = new HashMap<>();
    private final Map<String, Sig.Field> fields = new HashMap<>();
    private Map<Sig.PrimSig, Integer> caps;
    private final int width;

    private static CompModule parse(String text) {
        return CompUtil.parseEverything_fromFile(A4Reporter.NOP, new HashMap<>(Map.of(FILE, text)), FILE);
    }

    private static FormulaShape formula(CompModule m, String text) {
        Expr e = CompUtil.parseOneExpression_fromString(m, text);
        if (!e.type().is_bool || !e.errors.isEmpty()) throw new IllegalArgumentException("Formula required");
        return FormulaShape.of(e);
    }

    private static List<Rule> load() {
        var m = parse("sig A { R : set A } sig B, C in A {} one sig X in A {}");
        var rules = new ArrayList<Rule>();
        var seen = new HashSet<String>();
        for (var line : LeanPatterns.ROWS) {
            var t = line.split("\t", -1);
            if (t.length != 4 || !t[0].startsWith("SideRules.Rule.") ||
                    !t[1].startsWith("SideRules.Guard.") || !seen.add(t[0]))
                throw new IllegalArgumentException("Invalid Lean registry");
            var a = formula(m, t[2]);
            var b = formula(m, t[3]);
            rules.add(new Rule(t[0].substring("SideRules.Rule.".length()),
                    t[1].substring("SideRules.Guard.".length()), a, b,
                    a.tag().startsWith("qt:") || b.tag().startsWith("qt:")));
        }
        return List.copyOf(rules);
    }

    /** Called after the assertion has been resolved to its two predicate declarations. */
    public static List<String> match(CompModule module, int index, Func left, Func right, int bitwidth) {
        if (index < 0 || index >= module.getAllCommands().size() || bitwidth < 0 || bitwidth > 32
                || left == right || !left.isPred || !right.isPred || left.count() != 0 || right.count() != 0
                || !module.getAllFunc().contains(left) || !module.getAllFunc().contains(right)
                || left.getBody().hasTemporal() || right.getBody().hasTemporal()) return List.of();
        SideRules matcher;
        FormulaShape a, b;
        try {
            matcher = new SideRules(module, index, bitwidth);
            a = FormulaShape.of(left.getBody());
            b = FormulaShape.of(right.getBody());
        } catch (IllegalArgumentException unsupported) {
            return List.of();
        }
        if (a.equals(b)) return List.of();
        return matcher.proof(a, b);
    }

    private List<String> proof(FormulaShape a, FormulaShape b) {
        var proof = compare(a, b);
        if (!proof.rules.isEmpty()) return proof.rules.stream().map(id -> "SIDE:" + id).toList();
        return ranked(a, b).limit(1).toList();
    }

    java.util.stream.Stream<String> ranked(FormulaShape a, FormulaShape b) {
        return new RankedRules(sigs, fields).matches(a,b);
    }

    SideRules(CompModule module, int ordinal, int bitwidth) {
        this(module, module.getAllCommands().get(ordinal), bitwidth);
    }

    private SideRules(CompModule module, Command command, int bitwidth) {
        this.module = module;
        this.width = bitwidth;
        this.command = command;
        if (command == null ? module.getAllReachableFacts().hasTemporal() :
                command.parent != null || !command.getGrowableSigs().isEmpty() ||
                CompUtil.isTemporalModel(module.getAllReachableSigs(), command))
            throw new IllegalArgumentException("Expected a fixed static command");
        for (Sig s : module.getAllReachableSigs()) {
            if (s.builtin) continue;
            if (s.isVariable != null || sigs.put("sig:" + s.label, s) != null)
                throw new IllegalArgumentException("Mutable or ambiguous signature");
            for (Sig.Field f : s.getFields())
                if (f.isVariable != null || fields.put("field:" + s.label + "/" + f.label, f) != null)
                    throw new IllegalArgumentException("Mutable or ambiguous field");
        }
    }

    static int nodes(FormulaShape t) {
        int n = 1;
        for (var child : t.children()) n += nodes(child);
        return n;
    }

    static final Comparator<FormulaShape> ORDER = Comparator.comparingInt(SideRules::nodes)
            .thenComparing(FormulaShape::toString);

    // Check the lexical scope before treating a de Bruijn reference as a single atom.
    // In a declaration list, each domain sees only earlier declarations.
    private boolean closed(FormulaShape t, int depth) {
        var op = t.tag();
        int n = t.children().size();
        if (op.startsWith("bound:")) {
            int i = Integer.parseInt(op.substring(6));
            return n == 0 && i > 0 && i <= depth;
        }
        if (n == 0) return sigs.containsKey(op) || fields.containsKey(op)
                || op.equals("sig:none") || op.equals("const:IDEN:0:");
        if (op.startsWith("qt:")) {
            if (n < 2 || !QUANTIFIERS.contains(op)) return false;
            for (int i = 0; i < n - 1; i++) {
                var d = child(t, i);
                var decl = ATOM_DECL.matcher(d.tag());
                if (!decl.matches() || d.children().size() != 1) return false;
                var domain = child(d, 0);
                if (!domain.tag().equals("ONEOF") || domain.children().size() != 1
                        || !closed(child(domain, 0), depth)) return false;
                depth += Integer.parseInt(decl.group(1));
            }
            return closed(child(t, n - 1), depth);
        }
        boolean accepted = switch (op) {
            case "AND", "OR" -> true;
            case "NOT", "SOME", "NO", "ONE", "LONE", "CLOSURE", "RCLOSURE", "TRANSPOSE" -> n == 1;
            case "IN", "NOT_IN", "EQUALS", "NOT_EQUALS", "IFF", "IMPLIES", "PLUS", "MINUS",
                 "INTERSECT", "DOMAIN", "JOIN", "ARROW", "ANY_ARROW_LONE", "LONE_ARROW_ANY",
                 "SOME_ARROW_ANY", "ANY_ARROW_SOME", "ONE_ARROW_ANY", "ANY_ARROW_ONE", "ONE_ARROW_SOME" -> n == 2;
            default -> false; // In particular no cardinality, casts, calls or temporal operators.
        };
        if (!accepted) return false;
        for (var c : t.children()) if (!closed(c, depth)) return false;
        return true;
    }

    /** Recheck the two resolved endpoints independently of candidate generation. */
    public static List<String> structural(CompModule module, FormulaShape left, FormulaShape right) {
        if (module == null || left == null || right == null || left.equals(right)) return List.of();
        try {
            var reader = new SideRules(module, null, 0);
            if (!reader.closed(left, 0) || !reader.closed(right, 0)) return List.of();
            var ids = new TreeSet<>(reader.proof(left, right));
            ids.addAll(reader.proof(right, left));
            return List.copyOf(ids);
        } catch (IllegalArgumentException unsupported) {
            return List.of();
        }
    }

    /** Strict descent in (tree size, spelling), independent of any comparison partner. */
    public static List<FormulaShape> candidates(CompModule module, FormulaShape input) {
        if (module == null || input == null) return List.of();
        try {
            var reader = new SideRules(module, null, 0);
            if (!reader.closed(input, 0)) return List.of();
            var results = new TreeSet<>(ORDER);
            var steps = new ArrayList<String>();
            var witness = new WitnessProjection(reader.sigs, reader.fields, steps);
            var stripped = witness.stripOwner(input);
            var expanded = reader.expandArrow(stripped, steps);
            if (reader.supported(expanded)) {
                var reduced = reader.reduce(expanded);
                if (!reduced.equals(expanded) || !steps.isEmpty()) results.add(reduced);
                if (WitnessProjection.quantified(expanded)) {
                    var projected = witness.normalize(expanded);
                    if (!steps.isEmpty()) results.add(projected);
                }
            }
            results.removeIf(x -> !reader.closed(x, 0) || reader.compare(input, x).rules.isEmpty());
            new RankedRules(reader.sigs, reader.fields).candidates(input, stripped, results);
            return List.copyOf(results.headSet(input));
        } catch (IllegalArgumentException unsupported) {
            return List.of();
        }
    }

    // Substitute only symbols obtained from the source or its field declaration.
    private FormulaShape rewrite(Rule rule, FormulaShape from, FormulaShape to, FormulaShape value) {
        if (!from.tag().equals(value.tag()) || rule.guard.equals("modulo") || rule.guard.equals("signed"))
            return null;
        var args = new HashMap<String, FormulaShape>();
        if (!unify(from, value, args, rule.binds)) return null;
        if (rule.guard.equals("endpoints") || rule.guard.equals("domain")) {
            var field = fields.get(args.get("R").tag());
            if (field == null) return null;
            args.putIfAbsent("A", new FormulaShape("sig:" + field.sig.label, List.of()));
            if (rule.guard.equals("endpoints") && !args.containsKey("B")) {
                var target = range(field);
                if (target == null || !sigs.containsKey("sig:" + target.label)) return null;
                args.put("B", new FormulaShape("sig:" + target.label, List.of()));
            }
        }
        return guard(rule.guard, args) ? instantiate(to, args) : null;
    }

    // Congruence follows exactly the Boolean contexts and unchanged domains
    // recognized by compare. Never rewrite a binder domain or relation operand.
    private FormulaShape reduce(FormulaShape value) {
        FormulaShape best = value;
        for (var rule : RULES) {
            var next = rewrite(rule, rule.left, rule.right, value);
            if (next != null && ORDER.compare(next, best) < 0) best = next;
            next = rewrite(rule, rule.right, rule.left, value);
            if (next != null && ORDER.compare(next, best) < 0) best = next;
        }
        boolean binds = value.tag().startsWith("qt:");
        if (binds || CONNECTIVES.contains(value.tag())) {
            var children = new ArrayList<>(value.children());
            for (int i = binds ? children.size() - 1 : 0; i < children.size(); i++)
                children.set(i, reduce(children.get(i)));
            var nested = new FormulaShape(value.tag(), List.copyOf(children));
            if (ORDER.compare(nested, best) < 0) best = nested;
        }
        return best;
    }

    private static FormulaShape child(FormulaShape x, int i) { return x.children().get(i); }

    // Only single-atom binders. No calls, lets, implicit casts or temporal operators.
    private boolean supported(FormulaShape x) {
        String op = x.tag();
        if (sigs.containsKey(op) || fields.containsKey(op) || op.startsWith("bound:")) return true;
        if (op.startsWith("decl:"))
            return op.endsWith(":false:false:false") && child(x, 0).tag().equals("ONEOF")
                    && supported(child(child(x, 0), 0));
        if (!(op.equals("qt:ALL") || op.equals("qt:NO") || CONNECTIVES.contains(op)
                || op.equals("qt:SOME") || op.equals("qt:ONE")
                || RELATIONS.contains(op) || TESTS.contains(op))) return false;
        return x.children().stream().allMatch(this::supported);
    }

    private boolean relation(FormulaShape x) {
        return sigs.containsKey(x.tag()) || fields.containsKey(x.tag()) || x.tag().startsWith("bound:")
                || RELATIONS.contains(x.tag()) && x.children().stream().allMatch(this::relation);
    }

    private boolean single(FormulaShape x) {
        var s = sigs.get(x.tag());
        return s != null && s.isOne != null || x.tag().startsWith("bound:")
                || x.tag().equals("ARROW") && single(child(x, 0)) && single(child(x, 1));
    }

    private static String slot(FormulaShape p) {
        return switch (p.tag()) {
            case "sig:this/A" -> "A";
            case "sig:this/B" -> "B";
            case "sig:this/C" -> "C";
            case "sig:this/X" -> "X";
            case "field:this/A/R" -> "R";
            default -> null;
        };
    }

    private boolean unify(FormulaShape p, FormulaShape v, Map<String, FormulaShape> args,
                          boolean binds) {
        String slot = slot(p);
        if (slot != null) {
            // Parameters travelling across binders must be closed. R may itself be ^F.
            if (slot.equals("R")) {
                var base = v.tag().equals("CLOSURE") ? child(v, 0) : v;
                var f = fields.get(base.tag());
                if (f == null || f.type().arity() != 2) return false;
            } else if (binds ? !sigs.containsKey(v.tag()) : !relation(v)) return false;
            var prior = args.putIfAbsent(slot, v);
            return prior == null || prior.equals(v);
        }
        if (!p.tag().equals(v.tag()) || p.children().size() != v.children().size()) return false;
        for (int i = 0; i < p.children().size(); i++)
            if (!unify(child(p, i), child(v, i), args, binds)) return false;
        return true;
    }

    static boolean subset(Sig s, Sig a) {
        if (s == null || a == null || s.builtin) return false;
        if (s == a) return true;
        if (s instanceof Sig.PrimSig p) return subset(p.parent, a);
        return s instanceof Sig.SubsetSig u && !u.parents.isEmpty()
                && u.parents.stream().allMatch(parent -> subset(parent, a));
    }

    private static Sig range(Sig.Field f) {
        if (f == null) return null;
        Expr e = f.decl().expr.deNOP();
        if (e instanceof ExprUnary u && switch (u.op) {
            case SETOF, ONEOF, SOMEOF, LONEOF -> true;
            default -> false;
        }) e = u.sub.deNOP();
        return e instanceof Sig target ? target : null;
    }

    private static boolean rangeInside(Sig.Field f, Sig a) {
        return subset(range(f), a);
    }

    private void resolveCaps() {
        if (caps != null) return;
        class Bounds extends A4Reporter {
            int calls;
            Map<Sig.PrimSig, Integer> sizes;
            @Override public void actualScopes(Iterable<Sig> sigs, Map<Sig.PrimSig, Integer> actual,
                                               Set<Sig> exact) {
                calls++;
                sizes = new IdentityHashMap<>(actual);
            }
        }
        var b = new Bounds();
        var options = new A4Options();
        options.noOverflow = false;
        var frame = CommandScopeFrame.compute(b, options, module.getAllReachableSigs(),
                command);
        if (b.calls != 1 || frame.getBitwidth() != width) throw new IllegalStateException("Scope drift");
        caps = b.sizes;
    }

    // Only unary counts with a defensible bound. Unknown or wider types fail closed.
    private long upper(FormulaShape x) {
        if (single(x)) return 1;
        if (x.tag().equals("MINUS") || x.tag().equals("INTERSECT")) return upper(child(x, 0));
        if (x.tag().equals("JOIN")) {
            for (int i = 0; i < 2; i++) {
                var f = fields.get(child(x, i).tag());
                var other = child(x, 1 - i);
                if (f == null || f.type().arity() != 2 ||
                        !(sigs.containsKey(other.tag()) || other.tag().startsWith("bound:"))) continue;
                var cols = f.type().fold();
                if (cols.size() == 1) return cap(cols.get(0).get(i));
            }
        }
        var s = sigs.get(x.tag());
        if (s != null && s.type().fold().size() == 1) return cap(s.type().fold().get(0).get(0));
        return Long.MAX_VALUE;
    }

    private long cap(Sig.PrimSig s) {
        resolveCaps();
        var n = caps.get(s);
        return n == null || n < 0 || s.builtin ? Long.MAX_VALUE : n;
    }

    private boolean guard(String guard, Map<String, FormulaShape> args) {
        var a = sigs.get(args.get("A").tag());
        var b = args.containsKey("B") ? sigs.get(args.get("B").tag()) : null;
        var f = args.containsKey("R") ? fields.get(args.get("R").tag()) : null;
        return switch (guard) {
            case "plain" -> true;
            case "single" -> single(args.get("X"));
            case "cover" -> subset(b, a) && subset(sigs.get(args.get("C").tag()), a);
            case "subset" -> subset(b, a);
            case "domain" -> f != null && subset(f.sig, a);
            case "endpoints" -> f != null && subset(f.sig, a) && rangeInside(f, b);
            case "target" -> subset(b, a) || rangeInside(f, a);
            case "modulo", "signed" -> width >= 2 && upper(args.get("A")) <
                    (1L << (guard.equals("signed") ? width - 1 : width));
            default -> throw new IllegalStateException("Unimplemented Lean guard " + guard);
        };
    }

    private boolean match(Rule rule, FormulaShape l, FormulaShape r) {
        var args = new HashMap<String, FormulaShape>();
        return unify(rule.left, l, args, rule.binds) && unify(rule.right, r, args, rule.binds)
                && guard(rule.guard, args);
    }

    private static FormulaShape instantiate(FormulaShape pattern, Map<String,FormulaShape> args) {
        var name = slot(pattern);
        if (name != null) return args.get(name);
        if (pattern.children().isEmpty()) return pattern;
        var xs = new ArrayList<FormulaShape>();
        for (var c : pattern.children()) {
            var x = instantiate(c, args);
            if (x == null) return null;
            xs.add(x);
        }
        return new FormulaShape(pattern.tag(), List.copyOf(xs));
    }

    private FormulaShape expandArrow(FormulaShape t, List<String> steps) {
        if (t.tag().equals("IN") && child(t,1).tag().contains("_ARROW_")) {
            for (var rule : RULES) {
                if (!rule.guard.equals("endpoints")) continue;
                var args = new HashMap<String,FormulaShape>();
                if (unify(rule.left, t, args, true) && guard(rule.guard, args)) {
                    steps.add(rule.id);
                    return instantiate(rule.right,args);
                }
            }
        }
        if (t.children().isEmpty()) return t;
        return new FormulaShape(t.tag(), t.children().stream().map(c -> expandArrow(c,steps)).toList());
    }

    private static boolean counted(FormulaShape t) {
        return t.tag().equals("CARDINALITY") || t.children().stream().anyMatch(SideRules::counted);
    }

    // A six-atom truth table fits in one long. Only atom indices and fixed Boolean
    // operators reach Lean. No user-supplied identifiers or formula text are emitted.
    private record Bool(long bits, String term) {
        Bool not() { return new Bool(~bits, "(!" + term + ")"); }
        Bool and(Bool b) { return new Bool(bits & b.bits, "(" + term + " && " + b.term + ")"); }
        Bool or(Bool b) { return new Bool(bits | b.bits, "(" + term + " || " + b.term + ")"); }
        Bool iff(Bool b) { return new Bool(~(bits ^ b.bits), "(" + term + " == " + b.term + ")"); }
    }

    private final class Table {
        final List<FormulaShape> atoms = new ArrayList<>();
        final List<String> steps = new ArrayList<>();

        Bool atom(FormulaShape x) {
            if (!atoms.contains(x)) atoms.add(x);
            int n = atoms.indexOf(x);
            if (n >= 6) return null;
            long bits = 0;
            for (int i = 0; i < 64; i++) if ((i & (1 << n)) != 0) bits |= 1L << i;
            return new Bool(bits, "p" + n);
        }

        Bool read(FormulaShape x) {
            if (CONNECTIVES.contains(x.tag())) {
                if (x.children().isEmpty()) return null;
                Bool a = read(child(x, 0));
                if (a == null) return null;
                if (x.tag().equals("NOT")) return a.not();
                for (int i = 1; i < x.children().size(); i++) {
                    Bool b = read(child(x, i));
                    if (b == null) return null;
                    a = switch (x.tag()) {
                        case "AND" -> a.and(b);
                        case "OR" -> a.or(b);
                        case "IMPLIES" -> a.not().or(b);
                        case "IFF" -> a.iff(b);
                        default -> throw new IllegalStateException();
                    };
                }
                return a;
            }
            if (counted(x)) {
                for (var rule : RULES) {
                    if (!rule.guard.equals("signed") && !rule.guard.equals("modulo")) continue;
                    var args = new HashMap<String, FormulaShape>();
                    if (unify(rule.left, x, args, false) && guard(rule.guard, args)) {
                        steps.add(rule.id);
                        return read(new FormulaShape(rule.right.tag(), List.of(args.get("A"))));
                    }
                }
                return null;
            }
            boolean invert = x.tag().equals("NOT_IN") || x.tag().equals("SOME");
            if (x.tag().equals("NOT_IN")) x = new FormulaShape("IN", x.children());
            if (x.tag().equals("SOME")) x = new FormulaShape("NO", x.children());
            if ((x.tag().equals("NO") || x.tag().equals("ONE")) && child(x, 0).tag().equals("MINUS")
                    && relation(child(x, 0))) {
                var d = child(x, 0);
                if (x.tag().equals("NO")) steps.add("noDifference");
                else if (single(child(d, 0))) {
                    steps.add("missingTuple");
                    invert = true;
                } else return null;
                x = new FormulaShape("IN", d.children());
            }
            var a = atom(x);
            return invert && a != null ? a.not() : a;
        }
    }

    record Match(List<String> rules, List<String> tautologies) {}

    private boolean compare(FormulaShape l, FormulaShape r, Match trace) {
        if (l.equals(r)) return true;
        for (var rule : RULES) {
            if (match(rule, l, r) || match(rule, r, l)) {
                trace.rules.add(rule.id);
                return true;
            }
        }
        if (width != 0 && (counted(l) || counted(r))) {
            var table = new Table();
            var a = table.read(l);
            var b = table.read(r);
            if (a != null && b != null && a.bits == b.bits) {
                trace.rules.addAll(table.steps);
                StringJoiner vars = new StringJoiner(" ");
                for (int i = 0; i < table.atoms.size(); i++) vars.add("p" + i);
                trace.tautologies.add("∀ " + vars + " : Bool, " + a.term + " = " + b.term);
                return true;
            }
        }
        if (!l.tag().equals(r.tag()) || l.children().size() != r.children().size()) return false;
        if (l.tag().startsWith("qt:")) {
            int n = l.children().size() - 1;
            return l.children().subList(0, n).equals(r.children().subList(0, n))
                    && compare(child(l, n), child(r, n), trace);
        }
        if (!CONNECTIVES.contains(l.tag())) return false;
        for (int i = 0; i < l.children().size(); i++)
            if (!compare(child(l, i), child(r, i), trace)) return false;
        return true;
    }

    Match compare(FormulaShape l, FormulaShape r) {
        var empty = new Match(List.of(), List.of());
        if (l.equals(r)) return empty;
        var trace = new Match(new ArrayList<>(), new ArrayList<>());
        boolean project = WitnessProjection.quantified(l) || WitnessProjection.quantified(r);
        var w = new WitnessProjection(sigs, fields, trace.rules);
        if (project || command == null) {
            l = expandArrow(w.stripOwner(l), trace.rules);
            r = expandArrow(w.stripOwner(r), trace.rules);
        }
        if (!supported(l) || !supported(r)) return empty;
        int expanded = trace.rules.size();
        if (!compare(l, r, trace)) {
            if (!project) return empty;
            trace.rules.subList(expanded, trace.rules.size()).clear();
            trace.tautologies.clear();
            var a = w.normalize(l);
            var b = w.normalize(r);
            if (trace.rules.isEmpty() || !compare(a, b, trace)) return empty;
        }
        return new Match(List.copyOf(trace.rules), List.copyOf(trace.tautologies));
    }
}
