package is.fivefivefive.CanDis.augmentation.rules;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.*;
import edu.mit.csail.sdg.parser.*;
import is.fivefivefive.CanDis.WorkBudget;
import java.nio.file.Path;
import java.util.*;
import java.util.stream.IntStream;
import java.util.stream.Stream;

/** The same resolved trees are exported to the Lean generator and used as patterns.
 *  Each entry in a family is equivalent to its first entry under the common guards.
 *  Slots are named signatures or whole fields of fixed arity. */
final class RankedRules {
    record Form(String text, FormulaShape raw, FormulaShape pattern) {}
    record Family(String name, List<String> guards, List<Form> forms) {}
    private static final String MODEL = "sig U { R, S, T, V: set U, F: U -> U } sig A, B, C, D in U {}";
    private static final List<Family> FAMILIES = load();
    private static final Set<String> SWAPPABLE = Set.of("AND","OR","IFF","EQUALS","NOT_EQUALS","PLUS","INTERSECT");
    private final Map<String,Sig> sets;
    private final Map<String,Sig.Field> fields;

    static CompModule parse(String text) {
        var file = Path.of(System.getProperty("java.io.tmpdir"),"ranked.als").toAbsolutePath().toString();
        return CompUtil.parseEverything_fromFile(A4Reporter.NOP,new HashMap<>(Map.of(file,text)),file);
    }

    RankedRules(Map<String,Sig> sets, Map<String,Sig.Field> fields) {
        this.sets = sets;
        this.fields = fields;
    }

    private static List<Family> load() {
        var m = parse(MODEL);
        var families = new ArrayList<Family>();
        for (String line : FamilyPatterns.LINES) {
            if (line.startsWith("@")) {
                var words = List.of(line.substring(1).split(" "));
                families.add(new Family(words.get(0),words.subList(1,words.size()),new ArrayList<>()));
            } else {
                var e = CompUtil.parseOneExpression_fromString(m,line);
                if (!e.errors.isEmpty() || !e.type().is_bool) throw new IllegalArgumentException(line);
                var raw = FormulaShape.of(e);
                families.get(families.size()-1).forms.add(new Form(line,raw,normalize(raw)));
            }
        }
        return families.stream().map(f -> new Family(f.name, f.guards, List.copyOf(f.forms))).toList();
    }

    static List<Family> families() {
        return FAMILIES;
    }

    private static FormulaShape n(String op, FormulaShape... args) {
        return new FormulaShape(op,List.of(args));
    }

    private static boolean variable(FormulaShape x) { return x.tag().startsWith("bound:"); }
    private static boolean field(FormulaShape x) { return x.tag().startsWith("field:"); }

    // Split only grouped, non-disjoint all declarations with closed unary domains.
    // Positional references in the body retain their original indices.
    private static FormulaShape normalize(FormulaShape t) {
        if (t.children().isEmpty()) return t;
        String op = t.tag();
        var xs = t.children().stream().map(RankedRules::normalize).toList();
        var first = xs.get(0);
        if (op.equals("qt:ALL")) {
            var body = xs.get(xs.size()-1);
            for (int i=xs.size()-2; i>=0; i--) {
                var d = xs.get(i);
                if (d.tag().endsWith(":false:false:false") && d.children().get(0).tag().equals("ONEOF")
                        && d.children().get(0).children().get(0).tag().startsWith("sig:")) {
                    int count = Integer.parseInt(d.tag().split(":")[1]);
                    var single = n("decl:1:false:false:false", d.children().get(0));
                    for (int j=0; j<count; j++) body = n(op,single,body);
                } else body = n(op,d,body);
            }
            return body;
        }
        if (op.equals("NOT") && first.tag().equals("IN"))
            return new FormulaShape("NOT_IN",first.children());
        if (op.equals("NOT") && first.tag().equals("EQUALS"))
            return new FormulaShape("NOT_EQUALS",first.children());
        // Only bound single atoms and a field can match the corresponding
        // template positions. Preserve the orientation of the edge.
        if (xs.size()==2) {
            var second = xs.get(1);
            if ((op.equals("IN") || op.equals("NOT_IN")) && variable(first) && second.tag().equals("JOIN")) {
                var a = second.children().get(0);
                var b = second.children().get(1);
                if (variable(a) && field(b)) return n(op,n("ARROW",a,first),b);
                if (variable(b) && field(a)) return n(op,n("ARROW",first,b),a);
            }
            if (op.equals("JOIN") && variable(first) && second.tag().equals("TRANSPOSE")
                    && field(second.children().get(0))) return n("JOIN",second.children().get(0),first);
            if (op.equals("JOIN") && variable(second) && first.tag().equals("TRANSPOSE")
                    && field(first.children().get(0))) return n("JOIN",second,first.children().get(0));
        }
        return new FormulaShape(op,xs);
    }

    private static String slot(String tag) {
        return switch (tag) {
            case "sig:this/A","sig:this/B","sig:this/C","sig:this/D",
                 "field:this/U/R","field:this/U/S","field:this/U/T","field:this/U/V",
                 "field:this/U/F" -> tag.substring(tag.length()-1);
            default -> null;
        };
    }

    // Return every consistent substitution. A commutative child can constrain a
    // later sibling, so selecting only the first successful ordering is incomplete.
    private List<Map<String,String>> unify(FormulaShape p, FormulaShape v, Map<String,String> bound) {
        WorkBudget.charge(1);
        String name = slot(p.tag());
        if (name != null) {
            if (field(p)) {
                var f = fields.get(v.tag());
                if (f == null || f.type().arity()!=(name.equals("F") ? 3 : 2)) return List.of();
            } else if (!sets.containsKey(v.tag())) return List.of();
            if (bound.containsKey(name)) return bound.get(name).equals(v.tag()) ? List.of(bound) : List.of();
            var copy = new HashMap<>(bound);
            copy.put(name,v.tag());
            return List.of(copy);
        }
        int size = p.children().size();
        if (!p.tag().equals(v.tag()) || size!=v.children().size()) return List.of();
        if (size==0) return List.of(bound);
        boolean swap = size==2 && SWAPPABLE.contains(p.tag());
        var answers = new ArrayList<Map<String,String>>();
        for (int flip=0;flip<=(swap?1:0);flip++) {
            List<Map<String,String>> envs = List.of(bound);
            for (int i=0;i<size && !envs.isEmpty();i++) {
                var next = new ArrayList<Map<String,String>>();
                for (var env : envs)
                    next.addAll(unify(p.children().get(i),v.children().get(flip==0?i:1-i),env));
                envs = next;
            }
            answers.addAll(envs);
        }
        return answers;
    }

    // A partition needs *both* disjointness and coverage. A subset signature or
    // an abstract parent with a third child does not establish the premise.
    private boolean partition(Map<String,String> args) {
        if (!(sets.get(args.get("B")) instanceof Sig.PrimSig b)
                || !(sets.get(args.get("C")) instanceof Sig.PrimSig c)
                || b == c || b.parent != c.parent || b.parent == null
                || b.parent.builtin || b.parent.isAbstract == null || b.parent.children().size()!=2)
            return false;
        args.putIfAbsent("A","sig:"+b.parent.label);
        return sets.get(args.get("A")) == b.parent;
    }

    private static boolean ternaryColumn(Sig.Field f, int column, Sig upper) {
        if (f == null || f.type().arity()!=3) return false;
        if (column==0) return SideRules.subset(f.sig,upper);
        // A field may have a union type. Require the bound on every alternative.
        var products = f.type().fold();
        return !products.isEmpty() && products.stream().allMatch(p ->
                p.size()==3 && SideRules.subset(p.get(column),upper));
    }

    private boolean guarded(Family family, Map<String,String> args) {
        if (family.guards.contains("partition:A:B:C") && !partition(args)) return false;
        for (var guard : family.guards) {
            if (guard.equals("partition:A:B:C")) continue;
            var g = guard.split(":");
            var upper = sets.get(args.get(g[2]));
            // A fresh upper parameter unused in BOTH expressions can be
            // instantiated with the universe. Never infer a missing lower bound.
            if (upper == null) {
                if (args.containsKey(g[2]) || family.guards.stream().anyMatch(h -> h.startsWith("sub:"+g[2]+":")))
                    return false;
                continue;
            }
            var key = args.get(g[1]);
            var f = fields.get(key);
            boolean valid = switch (g[0]) {
                case "sub" -> SideRules.subset(sets.get(key),upper);
                case "dom" -> f != null && SideRules.subset(f.sig,upper);
                case "first" -> ternaryColumn(f,0,upper);
                case "middle" -> ternaryColumn(f,1,upper);
                case "last" -> ternaryColumn(f,2,upper);
                case "ran" -> {
                    if (f == null) yield false;
                    Expr e = f.decl().expr.deNOP();
                    if (e instanceof ExprUnary u && switch (u.op) {
                        case SETOF, ONEOF, SOMEOF, LONEOF -> true;
                        default -> false;
                    }) e = u.sub.deNOP();
                    yield e instanceof Sig s && SideRules.subset(s,upper);
                }
                default -> throw new IllegalStateException(guard);
            };
            if (!valid) return false;
        }
        return true;
    }

    private record Binding(int index, Map<String,String> args) {}
    private List<Binding> forms(Family family, FormulaShape raw, FormulaShape value) {
        // Both passes visit the entire family, even when no root tags match.
        WorkBudget.charge(2L * family.forms.size());
        var result = new ArrayList<Binding>();
        // Prefer the original spelling when several variants normalize alike.
        for (int i=0;i<family.forms.size();i++) {
            var pattern = family.forms.get(i).raw;
            if (!pattern.tag().equals(raw.tag())) continue;
            for (var env : unify(pattern,raw,Map.of())) result.add(new Binding(i,env));
        }
        for (int i=0;i<family.forms.size();i++) {
            var pattern = family.forms.get(i).pattern;
            if (!pattern.tag().equals(value.tag())) continue;
            for (var env : unify(pattern,value,Map.of())) result.add(new Binding(i,env));
        }
        return result;
    }

    // A family may omit an upper bound in one spelling, e.g. the target
    // type in "all x:A | some x.R". Bind it only to a declaration satisfying
    // every guard. No field, lower bound, or arbitrary formula can be invented.
    private Map<String,String> complete(Family family, Binding binding, List<String> names) {
        var args = new HashMap<>(binding.args);
        if (family.guards.contains("partition:A:B:C")) {
            // Only the other child of a proved two-way partition can fill a
            // missing child slot. Both children must occur in the final pair.
            for (String child : List.of("B", "C")) {
                if (args.containsKey(child)) continue;
                for (var name : names) {
                    args.put(child, name);
                    if (partition(args)) break;
                    args.remove(child);
                }
            }
        }
        if (!guarded(family, args)) return null;
        for (var guard : family.guards) {
            if (guard.startsWith("partition:")) continue;
            String upper = guard.substring(guard.lastIndexOf(':') + 1);
            if (args.containsKey(upper)) continue;
            for (var name : names) {
                args.put(upper, name);
                if (guarded(family, args)) break;
                args.remove(upper);
            }
        }
        return args;
    }

    private static FormulaShape instantiate(FormulaShape pattern, Map<String,String> args) {
        var name = slot(pattern.tag());
        if (name != null) return args.containsKey(name) ? n(args.get(name)) : null;
        if (pattern.children().isEmpty()) return pattern;
        var xs = new ArrayList<FormulaShape>();
        for (var c : pattern.children()) {
            var x = instantiate(c, args);
            if (x == null) return null;
            xs.add(x);
        }
        return new FormulaShape(pattern.tag(), List.copyOf(xs));
    }

    void candidates(FormulaShape input, FormulaShape stripped, Set<FormulaShape> output) {
        var value = normalize(stripped);
        var names = sets.keySet().stream().sorted().toList();
        for (var family : FAMILIES) {
            var best = input;
            int limit = SideRules.nodes(best);
            for (var binding : new LinkedHashSet<>(forms(family, input, value))) {
                var args = complete(family, binding, names);
                if (args == null) continue;
                for (int i = 0; i < family.forms.size(); i++) {
                    if (i == binding.index) continue;
                    var pattern = family.forms.get(i).raw;
                    if (SideRules.nodes(pattern) > limit) continue;
                    var target = instantiate(pattern, args);
                    if (target == null || SideRules.ORDER.compare(target, best) >= 0) continue;
                    // The original pair reader requires the two child names
                    // to occur across the union of both spellings.
                    if (family.guards.contains("partition:A:B:C") && !hasPartition(family, binding, target))
                        continue;
                    best = target;
                    limit = SideRules.nodes(best);
                }
            }
            if (best != input) output.add(best);
        }
    }

    private boolean hasPartition(Family family, Binding binding, FormulaShape target) {
        for (var candidate : forms(family, target, normalize(target))) {
            var args = new HashMap<>(binding.args);
            candidate.args.forEach(args::putIfAbsent);
            if (args.entrySet().containsAll(candidate.args.entrySet()) && guarded(family, args)) return true;
        }
        return false;
    }

    // Each variant has a theorem relating it to form zero. Prefer raw
    // matches, retaining distinct indices even when two forms normalize alike.
    Stream<String> matches(FormulaShape l, FormulaShape r) {
        if (l.equals(r)) return Stream.empty();
        var w = new WitnessProjection(sets,fields,new ArrayList<>());
        var a = normalize(w.stripOwner(l));
        var b = normalize(w.stripOwner(r));
        return IntStream.range(0, FAMILIES.size()).mapToObj(i -> {
            var family = FAMILIES.get(i);
            var left = forms(family,l,a);
            if (left.isEmpty()) return null;
            var right = forms(family,r,b);
            for (var x : left) for (var y : right) {
                if (x.index == y.index) continue;
                var args = new HashMap<>(x.args);
                y.args.forEach(args::putIfAbsent);
                if (!args.entrySet().containsAll(y.args.entrySet()) || !guarded(family,args)) continue;
                String stage = i < FamilyPatterns.RANKED_COUNT ? "RANKED:" : "MORE:";
                return stage+family.name+":"+x.index+"-"+y.index;
            }
            return null;
        }).filter(Objects::nonNull);
    }
}
