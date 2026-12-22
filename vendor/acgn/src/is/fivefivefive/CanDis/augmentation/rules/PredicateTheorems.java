package is.fivefivefive.CanDis.augmentation.rules;

import edu.mit.csail.sdg.ast.*;
import edu.mit.csail.sdg.parser.CompModule;
import java.nio.charset.StandardCharsets;
import java.security.*;
import java.util.*;
import java.util.function.*;
import static java.util.Arrays.copyOfRange;
import static java.lang.String.join;

/**
 * Reconstruct a closed Lean proposition from two resolved predicate bodies.
 * Symbols are numbered in order of use. Source paths, labels, corpus status and
 * solver results never enter theorem selection. Only complete statements,
 * including all hypotheses, can select a registered proof.
 */
public final class PredicateTheorems {
    private static final class Unsupported extends RuntimeException {
        Unsupported() { super(null, null, false, false); }
    }
    private static final Unsupported MISS = new Unsupported();
    private static void require(boolean condition) { if (!condition) throw MISS; }

    private final CompModule module;
    private enum Context { DECLARATIONS, MODEL_ROOT, COMMAND }
    private final Context context;
    private final boolean temporal, mutable, dynamicUniverse;
    private boolean observesPast;
    private final int width;
    private final Map<Expr,String> symbols = new LinkedHashMap<>();
    private final Set<Func> expanding = new HashSet<>();
    private int next, fuel = 8192;

    private PredicateTheorems(CompModule m, boolean temporal, int width, Context context) {
        module = m;
        this.context = context;
        this.width = width;
        boolean varies = false, dynamic = false;
        for (var s : m.getAllReachableSigs()) {
            if (s.builtin) continue;
            varies |= s.isVariable != null;
            dynamic |= s.isVariable != null && s instanceof Sig.PrimSig p && p.parent.builtin;
            for (var f : s.getFields()) varies |= f.isVariable != null;
        }
        mutable = varies;
        dynamicUniverse = dynamic;
        this.temporal = temporal || (context != Context.COMMAND && mutable);
    }

    public static List<String> match(CompModule m, Func a, Func b, boolean temporal, int width) {
        String forward = lookup(m, a, b, temporal, width);
        if (forward != null) return List.of(forward);
        String reverse = lookup(m, b, a, temporal, width);
        return reverse == null ? List.of() : List.of(reverse);
    }

    /**
     * Rebuild the entire proposition and its declaration premises independently
     * of the candidate index. Width zero disables arithmetic assumptions. An
     * Alloy carrier is finite, but no particular bound or fact may be assumed.
     */
    public static List<String> structural(CompModule m, Expr left, Expr right) {
        return bothOrders(m,left,right,Context.DECLARATIONS,0);
    }

    /** Whole predicates with resolved, time-invariant model facts. No check or
     * carrier cap is consulted. The integer profile supplies only positivity. */
    public static List<String> atRoot(CompModule m, Expr left, Expr right, boolean positiveWidth) {
        return bothOrders(m,left,right,Context.MODEL_ROOT,positiveWidth ? 1 : 0);
    }

    private static List<String> bothOrders(CompModule m, Expr left, Expr right, Context context, int width) {
        if (m == null || left == null || right == null || !left.errors.isEmpty() || !right.errors.isEmpty()
                || !left.type().is_bool || !right.type().is_bool) return List.of();
        boolean temporal = left.hasTemporal() || right.hasTemporal();
        var proofs = new TreeSet<String>();
        for (boolean swap : new boolean[]{false, true}) {
            try {
                var t = new PredicateTheorems(m, temporal, width, context);
                String hit = swap ? t.lookup(right, left) : t.lookup(left, right);
                if (hit != null) proofs.add(hit);
            } catch (Unsupported ignored) {
                // An unsupported translation cannot justify this orientation.
            }
        }
        return List.copyOf(proofs);
    }

    private static String lookup(CompModule m, Func a, Func b, boolean temporal, int width) {
        try {
            var t = new PredicateTheorems(m, temporal, width, Context.COMMAND);
            return t.lookup(a.getBody(), b.getBody());
        } catch (Unsupported ignored) {
            return null;
        }
    }

    private String fresh() {
        require(++next <= 512);
        return "x" + next;
    }
    private String[] variables(int n) {
        require(n > 0 && n <= 32);
        String[] vs = new String[n];
        Arrays.setAll(vs, i -> fresh());
        return vs;
    }
    private static String conj(List<String> xs) { return "(" + join(" ∧ ",xs) + ")"; }
    private static String union(List<String> xs) { return "(" + join(" ∨ ",xs) + ")"; }
    private static boolean variable(Expr e) {
        return e instanceof Sig s ? s.isVariable != null : ((Sig.Field)e).isVariable != null;
    }
    private String symbol(Expr e, String time) {
        require(!(e instanceof Sig s && s.builtin));
        return symbols.computeIfAbsent(e, k -> "p" + symbols.size()) + (variable(e) ? " " + time : "");
    }
    private record Rel(int arity, Function<String[],String> render, String atom) {
        Rel(int n, Function<String[],String> f) { this(n, f, null); }
        String apply(String... args) {
            require(args.length == arity);
            String out = render.apply(args);
            require(out.length() <= 65536);
            return out;
        }
    }
    private static String[] splice(String[] xs, int start, int end, String v, int index) {
        var result = new String[end-start+1];
        System.arraycopy(xs,start,result,index == 0 ? 1 : 0,end-start);
        result[index] = v;
        return result;
    }
    private static Rel atom(String v) { return new Rel(1, a -> "(" + a[0] + " = " + v + ")", v); }

    // Environments bind resolved ExprVar objects. Under temporal operators a
    // quantified atom stays fixed while mutable fields read the selected state.
    private final class Scope {
        final Map<ExprVar,Rel> env;
        final String time;
        Scope(Map<ExprVar,Rel> env, String time) { this.env = env; this.time = time; }
        Scope at(String t) { return new Scope(env,t); }
        Scope let(ExprLet e) {
            require(!temporal);
            var copy = new IdentityHashMap<>(env);
            copy.put(e.var, rel(e.expr));
            return new Scope(copy,time);
        }
        <T> T call(ExprCall c, boolean predicate, Function<Scope,T> body) {
            require((!temporal || !mutable) && c.fun.isPred == predicate && c.args.size() == c.fun.count());
            var args = new IdentityHashMap<ExprVar,Rel>();
            for (int i=0; i<c.args.size(); i++) args.put(c.fun.get(i),rel(c.args.get(i)));
            require(expanding.add(c.fun));
            try { return body.apply(new Scope(args,time)); }
            finally { expanding.remove(c.fun); }
        }

        Rel rel(Expr expr) {
            require(--fuel > 0);
            Expr e = expr.deNOP();
            if (e instanceof ExprVar v) {
                require(env.containsKey(v));
                return env.get(v);
            }
            if (e == Sig.NONE) return new Rel(1,a -> "False");
            if (e == Sig.UNIV) {
                require(!dynamicUniverse);
                return new Rel(1,a -> "True");
            }
            if (e instanceof ExprConstant c && c.op == ExprConstant.Op.IDEN) {
                require(!dynamicUniverse);
                return new Rel(2,a -> "(" + a[0] + " = " + a[1] + ")");
            }
            if (e instanceof Sig || e instanceof Sig.Field) {
                int n = e.type().arity();
                require(n >= 1 && n <= 3);
                String name = symbol(e,time);
                return new Rel(n, a -> "(" + name + " " + join(" ",a) + ")");
            }
            if (e instanceof ExprCall c) return call(c,false,s -> s.rel(c.fun.getBody()));
            if (e instanceof ExprLet l) return let(l).rel(l.sub);
            if (e instanceof ExprQt q && q.op == ExprQt.Op.COMPREHENSION) {
                require(!temporal && q.count() <= 3);
                return new Rel(q.count(), vs -> binding(q, vs, false));
            }
            if (e instanceof ExprUnary u) {
                if (u.op == ExprUnary.Op.PRIME) {
                    require(temporal);
                    return at("(" + time + " + 1)").rel(u.sub);
                }
                var r = rel(u.sub);
                require(r.arity == 2);
                if (u.op == ExprUnary.Op.TRANSPOSE) return new Rel(2, a -> r.apply(a[1],a[0]));
                boolean reflexive = u.op == ExprUnary.Op.RCLOSURE;
                require(reflexive ? !dynamicUniverse : u.op == ExprUnary.Op.CLOSURE);
                String v=fresh(), w=fresh(), edge="(fun " + v + " " + w + " => " + r.apply(v,w) + ")";
                return new Rel(2, a -> "(" + (reflexive ? a[0]+" = "+a[1]+" ∨ " : "")
                        + "Walk " + edge + " " + a[0] + " " + a[1] + ")");
            }
            if (!(e instanceof ExprBinary b)) throw MISS;
            Rel l=rel(b.left), r=rel(b.right);
            int n=l.arity, m=r.arity;
            switch (b.op) {
                case DOMAIN:
                    require(n == 1);
                    return new Rel(m, a -> "(" + l.apply(a[0]) + " ∧ " + r.apply(a) + ")");
                case RANGE:
                    require(m == 1);
                    return new Rel(n, a -> "(" + l.apply(a) + " ∧ " + r.apply(a[n-1]) + ")");
                case ARROW:
                    require(n+m <= 3);
                    return new Rel(n+m, a -> "(" + l.apply(copyOfRange(a,0,n)) + " ∧ "
                            + r.apply(copyOfRange(a,n,n+m)) + ")");
                case JOIN:
                    require(n+m > 2 && n+m <= 5);
                    return new Rel(n+m-2, a -> {
                        if (l.atom != null) return r.apply(splice(a,0,a.length,l.atom,0));
                        if (r.atom != null) return l.apply(splice(a,0,a.length,r.atom,a.length));
                        String v=fresh();
                        return "(∃ " + v + ", " + l.apply(splice(a,0,n-1,v,n-1)) + " ∧ "
                                + r.apply(splice(a,n-1,a.length,v,0)) + ")";
                    });
                default:
                    require(n == m);
                    String logic=switch (b.op) {
                        case PLUS -> " ∨ ";
                        case INTERSECT -> " ∧ ";
                        case MINUS -> " ∧ ¬ ";
                        default -> throw MISS;
                    };
                    return new Rel(n, a -> "(" + l.apply(a) + logic + r.apply(a) + ")");
            }
        }

        String binding(ExprQt q, String[] vs, boolean universal) {
            var parts = new ArrayList<String>();
            var bound = new IdentityHashMap<>(env);
            int i=0;
            for (var d : q.decls) {
                if (d.disjoint2 != null || d.isVar != null || !(d.expr.deNOP() instanceof ExprUnary u)
                        || u.op != ExprUnary.Op.ONEOF) throw MISS;
                var domain = new Scope(bound,time).rel(u.sub);
                require(domain.arity == 1);
                int begin=i;
                for (var v : d.names) {
                    parts.add(domain.apply(vs[i]));
                    bound.put((ExprVar)v,atom(vs[i++]));
                }
                if (d.disjoint != null) for (int j=begin; j<i; j++) for (int k=j+1; k<i; k++)
                    parts.add("("+vs[j]+" ≠ "+vs[k]+")");
            }
            require(i == vs.length);
            return "(" + conj(parts) + (universal ? " → " : " ∧ ") + new Scope(bound,time).prop(q.sub) + ")";
        }

        String mult(String op, Rel r) {
            String[] vs=variables(r.arity);
            String name=join(" ",vs);
            if (op.equals("SOME") || op.equals("NO")) {
                String exists="(∃ " + name + ", " + r.apply(vs) + ")";
                return op.equals("NO") ? "(¬ " + exists + ")" : exists;
            }
            require(op.equals("ONE") || op.equals("LONE"));
            String[] ws=variables(r.arity);
            List<String> eq=new ArrayList<>();
            for (int i=0;i<vs.length;i++) eq.add("("+vs[i]+" = "+ws[i]+")");
            String unique="(∀ " + join(" ",ws) + ", " + r.apply(ws) + " → "
                    + (vs.length == 1 ? ws[0]+" = "+vs[0] : conj(eq)) + ")";
            return (op.equals("ONE") ? "(∃ " : "(∀ ") + name + ", " + r.apply(vs)
                    + (op.equals("ONE") ? " ∧ " : " → ") + unique + ")";
        }

        String arrow(Rel r, ExprBinary product) {
            String[] sides=product.op.name().split("_ARROW_");
            Rel a=rel(product.left), b=rel(product.right);
            require(a.arity == 1 && b.arity == 1 && r.arity == 2 && sides.length == 2);
            String x=fresh(),y=fresh();
            var parts=new ArrayList<String>();
            parts.add("(∀ "+x+" "+y+", "+r.apply(x,y)+" → "+a.apply(x)+" ∧ "+b.apply(y)+")");
            if (!sides[0].equals("ANY")) parts.add("(∀ "+y+", "+b.apply(y)+" → "+mult(sides[0],
                    new Rel(1,t -> "("+a.apply(t)+" ∧ "+r.apply(t[0],y)+")"))+")");
            if (!sides[1].equals("ANY")) parts.add("(∀ "+x+", "+a.apply(x)+" → "+mult(sides[1],
                    new Rel(1,t -> "("+b.apply(t)+" ∧ "+r.apply(x,t[0])+")"))+")");
            return conj(parts);
        }

        String product(Rel f, ExprBinary outer, ExprBinary inner) {
            require(!temporal && f.arity == 3);
            Rel a=rel(outer.left), b=rel(inner.left), c=rel(inner.right);
            require(a.arity == 1 && b.arity == 1 && c.arity == 1);
            String x=fresh(), y=fresh(), z=fresh(), w=fresh();
            String domain="(∀ "+x+" "+y+" "+z+", "+f.apply(x,y,z)+" → "+a.apply(x)+" ∧ "+b.apply(y)+" ∧ "+c.apply(z)+")";
            String mult;
            if (outer.op == ExprBinary.Op.ARROW && inner.op == ExprBinary.Op.ANY_ARROW_LONE)
                mult="(∀ "+x+" "+y+", "+a.apply(x)+" → "+b.apply(y)+" → ∀ "+z+" "+w+", "+c.apply(z)
                    +" → "+c.apply(w)+" → "+f.apply(x,y,z)+" → "+f.apply(x,y,w)+" → "+z+" = "+w+")";
            else if (outer.op == ExprBinary.Op.ANY_ARROW_SOME && inner.op == ExprBinary.Op.ARROW)
                mult="(∀ "+x+", "+a.apply(x)+" → ∃ "+y+" "+z+", "+b.apply(y)+" ∧ "+c.apply(z)+" ∧ "+f.apply(x,y,z)+")";
            else throw MISS;
            return "("+domain+" ∧ "+mult+")";
        }

        List<String> tuple(Expr e) {
            if (e.deNOP() instanceof ExprVar v && env.containsKey(v) && env.get(v).atom != null)
                return List.of(env.get(v).atom);
            if (e.deNOP() instanceof ExprBinary b && b.op == ExprBinary.Op.ARROW) {
                var l=tuple(b.left);
                var r=tuple(b.right);
                if (!l.isEmpty() && !r.isEmpty()) {
                    var all=new ArrayList<>(l);
                    all.addAll(r);
                    return all;
                }
            }
            return List.of();
        }

        String comparison(ExprBinary b) {
            Expr left=b.left.deNOP(), right=b.right.deNOP();
            if (left instanceof ExprUnary u && u.op == ExprUnary.Op.CARDINALITY && right instanceof ExprConstant c
                    && c.op == ExprConstant.Op.NUMBER) {
                // The complete keyed proposition and its width theorem are
                // checked in registered(). Syntax alone never enables a count.
                require(!temporal && width > 0);
                Rel r=rel(u.sub);
                String v=fresh(), pred="(fun "+v+" => "+r.apply(v)+")";
                if (b.op == ExprBinary.Op.LT && c.num == 2) return "(BelowTwo "+pred+")";
                require(b.op == ExprBinary.Op.EQUALS && (c.num == 0 || c.num == 1));
                return "(CountEq "+pred+" "+c.num+")";
            }
            require(b.op == ExprBinary.Op.IN || b.op == ExprBinary.Op.NOT_IN
                    || b.op == ExprBinary.Op.EQUALS || b.op == ExprBinary.Op.NOT_EQUALS);
            var a=rel(left);
            if (b.op == ExprBinary.Op.IN && right instanceof ExprBinary p) {
                if (left instanceof Sig.Field && a.arity == 3 && p.right.deNOP() instanceof ExprBinary inner
                        && (p.op == ExprBinary.Op.ANY_ARROW_SOME || inner.op == ExprBinary.Op.ANY_ARROW_LONE))
                    return product(a,p,inner);
                if (p.op.name().contains("_ARROW_")) return arrow(a,p);
            }
            var other=rel(right);
            require(a.arity == other.arity);
            boolean in=b.op == ExprBinary.Op.IN || b.op == ExprBinary.Op.NOT_IN;
            List<String> atoms=in ? tuple(left) : List.of();
            String test;
            if (!atoms.isEmpty()) test=other.apply(atoms.toArray(String[]::new));
            else if (!in && a.atom != null && other.atom != null) test="("+a.atom+" = "+other.atom+")";
            else {
                String[] vs=variables(a.arity);
                test="(∀ "+join(" ",vs)+", "+a.apply(vs)+(in ? " → " : " ↔ ")+other.apply(vs)+")";
            }
            return b.op == ExprBinary.Op.NOT_IN || b.op == ExprBinary.Op.NOT_EQUALS ? "(¬ "+test+")" : test;
        }

        String temporal(String op, List<Expr> args) {
            require(temporal);
            // A proof anchored at time zero is shift-invariant for the
            // future-only fragment. A past operator can observe that origin.
            observesPast |= Set.of("BEFORE", "ONCE", "HISTORICALLY", "SINCE", "TRIGGERED").contains(op);
            if (op.equals("AFTER") || op.equals("BEFORE")) {
                boolean future=op.equals("AFTER");
                String body=at("("+time+(future ? " + 1)" : " - 1)")).prop(args.get(0));
                return future ? body : "(0 < "+time+" ∧ "+body+")";
            }
            String v=fresh();
            boolean past=Set.of("HISTORICALLY","ONCE","SINCE","TRIGGERED").contains(op);
            String le=past ? v+" ≤ "+time : time+" ≤ "+v;
            String end=at(v).prop(args.get(args.size()-1));
            if (op.equals("ALWAYS") || op.equals("HISTORICALLY")) return "(∀ "+v+" : Nat, "+le+" → "+end+")";
            if (op.equals("ONCE") || op.equals("EVENTUALLY")) return "(∃ "+v+" : Nat, "+le+" ∧ "+end+")";
            String w=fresh();
            String interval=past ? v+" < "+w+" ∧ "+w+" ≤ "+time : time+" ≤ "+w+" ∧ "+w+" < "+v;
            String mid=at(w).prop(args.get(0));
            return op.equals("UNTIL") || op.equals("SINCE")
                    ? "(∃ "+v+" : Nat, "+le+" ∧ "+end+" ∧ (∀ "+w+" : Nat, "+interval+" → "+mid+"))"
                    : "(∀ "+v+" : Nat, "+le+" → "+end+" ∨ (∃ "+w+" : Nat, "+interval+" ∧ "+mid+"))";
        }
        String prop(Expr expr) {
            require(--fuel > 0);
            Expr e=expr.deNOP();
            if (e instanceof ExprConstant c) {
                require(c.op == ExprConstant.Op.TRUE || c.op == ExprConstant.Op.FALSE);
                return c.op == ExprConstant.Op.TRUE ? "True" : "False";
            }
            if (e instanceof ExprLet l) return let(l).prop(l.sub);
            if (e instanceof ExprCall c) return call(c,true,s -> s.prop(c.fun.getBody()));
            if (e instanceof ExprITE t) {
                String a=prop(t.cond), b=prop(t.left), c=prop(t.right);
                return "(("+a+" → "+b+") ∧ (¬ "+a+" → "+c+"))";
            }
            if (e instanceof ExprQt q) {
                if (q.op == ExprQt.Op.ALL) {
                    var vs=variables(q.count());
                    return "(∀ "+join(" ",vs)+", "+binding(q,vs,true)+")";
                }
                return mult(q.op.name(),new Rel(q.count(),vs -> binding(q,vs,false)));
            }
            if (e instanceof ExprUnary u) return switch (u.op) {
                case NO, SOME, ONE, LONE -> mult(u.op.name(),rel(u.sub));
                case NOT -> "(¬ "+prop(u.sub)+")";
                case ALWAYS, HISTORICALLY, EVENTUALLY, ONCE, BEFORE, AFTER -> temporal(u.op.name(),List.of(u.sub));
                default -> throw MISS;
            };
            if (e instanceof ExprList list) {
                require(list.op == ExprList.Op.AND || list.op == ExprList.Op.OR);
                var parts=list.args.stream().map(this::prop).toList();
                return list.op == ExprList.Op.AND ? conj(parts) : union(parts);
            }
            if (!(e instanceof ExprBinary b)) throw MISS;
            return switch (b.op) {
                case AND, OR, IFF, IMPLIES -> {
                    String link=switch (b.op) {
                        case AND -> " ∧ ";
                        case OR -> " ∨ ";
                        case IFF -> " ↔ ";
                        default -> " → ";
                    };
                    yield "("+prop(b.left)+link+prop(b.right)+")";
                }
                case UNTIL, SINCE, RELEASES, TRIGGERED -> temporal(b.op.name(),List.of(b.left,b.right));
                default -> comparison(b);
            };
        }
    }

    private static List<Sig> parents(Sig s) {
        if (s instanceof Sig.PrimSig p) return p.parent.builtin ? List.of() : List.of(p.parent);
        return List.copyOf(((Sig.SubsetSig)s).parents);
    }
    private static Sig target(Sig.Field f) {
        return f.decl().expr.deNOP() instanceof ExprUnary u && u.sub.deNOP() instanceof Sig s
                && switch (u.op) { case SETOF, ONEOF, SOMEOF, LONEOF -> true; default -> false; } ? s : null;
    }
    private static List<Sig> columns(Sig.Field f) {
        var products=f.type().fold();
        require(products.size() == 1 && products.get(0).size() == f.type().arity());
        return new ArrayList<>(products.get(0));
    }

    /** Close the numbered parameters over all declarations needed for their bounds. */
    private List<Expr> parameters() {
        var keys=new ArrayList<>(symbols.keySet());
        Consumer<Expr> include=e -> {
            if (!symbols.containsKey(e)) {
                require(keys.size() < 128);
                symbol(e,"t");
                keys.add(e);
            }
        };
        for (int i=0; i<keys.size(); i++) {
            var e=keys.get(i);
            if (e instanceof Sig.Field f) {
                include.accept(f.sig);
                columns(f).forEach(include);
                if (target(f) != null) include.accept(target(f));
            } else if (e instanceof Sig s) {
                parents(s).forEach(include);
                if (s.isAbstract != null && s instanceof Sig.PrimSig p) {
                    for (var child : p.children()) include.accept(child);
                }
            }
        }
        return keys;
    }

    private String at(Expr e) { return symbol(e,"t"); }
    private List<String> guards(List<Expr> keys, boolean inhabited) {
        var hypotheses=new ArrayList<String>();
        Consumer<String> emit=h -> hypotheses.add((h.contains(" t ") || h.contains(" t)") ? "∀ t : Nat, " : "") + h);
        for (Expr k : keys) {
            String p=at(k);
            if (k instanceof Sig s) {
                if (inhabited) for (var child : module.getAllReachableSigs()) {
                    if (!child.builtin && (child.isSome != null || child.isOne != null) && parents(child).equals(List.of(s))) {
                        emit.accept("∃ x, "+p+" x");
                        break;
                    }
                }
                var ps=parents(s);
                if (!ps.isEmpty()) emit.accept("∀ x, "+p+" x → "+union(ps.stream().map(u -> at(u)+" x").toList()));
                if (s.isOne != null || s.isSome != null) emit.accept("∃ x, "+p+" x");
                if (s.isOne != null || s.isLone != null) emit.accept("∀ x y, "+p+" x → "+p+" y → x = y");
                if (s.isAbstract != null) {
                    var cs=keys.stream().filter(c -> c instanceof Sig.PrimSig child && child.parent == s).toList();
                    if (!cs.isEmpty()) emit.accept("∀ x, "+p+" x → "+union(cs.stream().map(c -> at(c)+" x").toList()));
                }
                continue;
            }
            Sig.Field f=(Sig.Field)k;
            var cols=columns(f);
            cols.set(0,f.sig);
            Sig target=target(f);
            if (cols.size() == 2 && target != null) cols.set(1,target);
            String args=cols.size() == 3 ? "x y z" : "x y";
            for (int i=0; i<cols.size(); i++)
                emit.accept("∀ "+args+", "+p+" "+args+" → "+at(cols.get(i))+" "+"xyz".charAt(i));
            if (cols.size() == 2 && target != null) {
                var op=((ExprUnary)f.decl().expr.deNOP()).op;
                if (op == ExprUnary.Op.ONEOF || op == ExprUnary.Op.SOMEOF)
                    emit.accept("∀ x, "+at(f.sig)+" x → ∃ y, "+p+" x y");
                if (op == ExprUnary.Op.ONEOF || op == ExprUnary.Op.LONEOF)
                    emit.accept("∀ x y z, "+p+" x y → "+p+" x z → y = z");
            }
        }
        for (int i=0; i<keys.size(); i++) for (int j=i+1; j<keys.size(); j++) {
            if (keys.get(i) instanceof Sig.PrimSig a && keys.get(j) instanceof Sig.PrimSig b && a.parent == b.parent)
                emit.accept("∀ x, "+at(a)+" x → ¬ "+at(b)+" x");
        }
        return hypotheses;
    }

    private static Sig.Field projection(Sig s, Expr expression) {
        if (expression.deNOP() instanceof ExprBinary j && j.op == ExprBinary.Op.JOIN
                && j.left.deNOP() == s && j.right.deNOP() instanceof Sig.Field f && f.sig == s && !variable(f))
            return f;
        return null;
    }

    /** Only a resolved totalOrder or an actual conjunct of the model facts supplies an extra premise. */
    private void layout(Expr e, List<String> premises) {
        Expr fact=e.deNOP();
        if (fact instanceof ExprList l && l.op == ExprList.Op.AND) {
            l.args.forEach(x -> layout(x,premises));
        } else if (fact instanceof ExprBinary b && b.op == ExprBinary.Op.AND) {
            layout(b.left,premises);
            layout(b.right,premises);
        } else if (fact instanceof ExprQt q && q.op == ExprQt.Op.ALL && q.count() == 1
                && q.decls.get(0).expr.deNOP() instanceof ExprUnary d && d.op == ExprUnary.Op.ONEOF
                && d.sub.deNOP() instanceof Sig carrier && symbols.containsKey(carrier) && !variable(carrier)
                && q.sub.deNOP() instanceof ExprUnary one && one.op == ExprUnary.Op.ONE
                && one.sub.deNOP() instanceof ExprBinary j && j.op == ExprBinary.Op.JOIN && j.right.deNOP() == q.get(0)
                && j.left.deNOP() instanceof Sig.Field f && symbols.containsKey(f) && !variable(f) && f.type().arity() == 2) {
            premises.add("(layout : ∀ y, "+at(carrier)+" y → ∃ x, "+at(f)+" x y)");
        }
    }
    // A declared singleton (or some signature) contained in a distinct
    // top-level signature supplies an outside atom even with zero Int atoms.
    private static boolean outside(Sig s, Sig.PrimSig target) {
        if (s.builtin || variable(s)) return false;
        if (s instanceof Sig.PrimSig p && p.parent == Sig.UNIV) return p != target;
        var ps = parents(s);
        return !ps.isEmpty() && ps.stream().allMatch(p -> outside(p,target));
    }

    private boolean foreignAtom(Sig.PrimSig target) {
        if (context == Context.COMMAND && width > 0) return true;
        for (var sig : module.getAllReachableSigs())
            if ((sig.isSome != null || sig.isOne != null) && outside(sig,target)) return true;
        return false;
    }

    private List<String> extras(List<Expr> keys) {
        var premises=new ArrayList<String>();
        if (temporal) layout(module.getAllReachableFacts(),premises);
        if (!temporal) for (Expr key : keys) {
            if (!(key instanceof Sig.PrimSig s) || variable(s)) continue;
            if (s.parent == Sig.UNIV && foreignAtom(s)) premises.add("(foreignAtom : ∃ a, ¬ "+at(s)+" a)");
            if (s.isOne == null) continue;
            for (var fact : s.getFacts()) {
                if (!(fact.deNOP() instanceof ExprList l) || l.op != ExprList.Op.TOTALORDER || l.args.size() != 3
                        || !(l.args.get(0).deNOP() instanceof Sig.PrimSig a) || variable(a) || !symbols.containsKey(a)) continue;
                var first=projection(s,l.args.get(1));
                var next=projection(s,l.args.get(2));
                if (first != null && next != null && first.type().arity() == 2 && next.type().arity() == 3
                        && symbols.containsKey(next))
                    premises.add("(line : Line "+at(a)+" (fun x y => ∃ i, "+at(s)+" i ∧ "+at(next)+" i x y))");
            }
        }
        return premises;
    }

    private String registered(String statement) {
        try {
            String hash=HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256")
                    .digest(statement.getBytes(StandardCharsets.UTF_8)));
            String group=TheoremIndex.BASIS.get(hash);
            if (group == null) return null;
            String guard=TheoremIndex.GENERALIZATIONS.get(hash);
            if (observesPast && context != Context.COMMAND && !"ANY_TIME".equals(guard)) return null;
            if (group.equals("FOUR_BIT_CERTIFICATE") && !(context == Context.COMMAND && width == 4)) {
                if ("POSITIVE_WIDTH".equals(guard) && width > 0
                        || "WIDTH_AT_LEAST_THREE".equals(guard) && context == Context.COMMAND && width >= 3)
                    return "GENERAL_COUNT:"+hash;
                return null;
            }
            return group+":"+hash;
        } catch (NoSuchAlgorithmException impossible) {
            throw new AssertionError(impossible);
        }
    }

    private String lookup(Expr left, Expr right) {
        var root=new Scope(Map.of(),"0");
        String lhs=root.prop(left), rhs=root.prop(right);
        var keys=parameters();
        var params=new StringBuilder("{U : Type}");
        for (var k : keys) {
            params.append(" (").append(symbols.get(k)).append(" : ");
            if (variable(k)) params.append("Nat → ");
            params.append("U → ".repeat(k.type().arity())).append("Prop)");
        }
        String tail=" :\n    "+lhs+" ↔\n    "+rhs;
        var hypotheses=guards(keys,false);
        String basic=header(params,hypotheses);
        String hit=registered(basic+tail);
        if (hit != null) return hit;
        hit=registered(basic.replace("{U : Type}", "{U : Type} (hf : ∃ xs : List U, ∀ x, x ∈ xs)")+tail);
        if (hit != null) return hit;
        var stronger=guards(keys,true);
        if (!stronger.equals(hypotheses)) {
            hit=registered(header(params,stronger)+tail);
            if (hit != null) return hit;
        }
        if (context == Context.DECLARATIONS) return null;
        for (String extra : extras(keys)) {
            hit=registered(basic+" "+extra+tail);
            if (hit != null) return hit;
        }
        if (context == Context.COMMAND && !temporal && width > 0 && left.deNOP() instanceof ExprQt q && q.op == ExprQt.Op.ALL
                && q.decls.get(0).expr.deNOP() instanceof ExprUnary u && u.op == ExprUnary.Op.ONEOF
                && u.sub.deNOP() == Sig.UNIV && lhs.startsWith("(∀ x1,"))
            return registered(basic+" (inh : Nonempty U)"+tail.replaceFirst("∀ x1,", "∀ _x1 : U,"));
        return null;
    }

    private static String header(StringBuilder params, List<String> premises) {
        StringBuilder text=new StringBuilder(params);
        for (int i=0; i<premises.size(); i++) text.append(" (_h").append(i).append(" : ").append(premises.get(i)).append(")");
        return text.toString();
    }
}
