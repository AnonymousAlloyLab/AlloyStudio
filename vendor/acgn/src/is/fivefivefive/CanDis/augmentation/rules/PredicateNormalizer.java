package is.fivefivefive.CanDis.augmentation.rules;

import edu.mit.csail.sdg.alloy4.Err;
import edu.mit.csail.sdg.alloy4.Pos;
import edu.mit.csail.sdg.ast.*;
import edu.mit.csail.sdg.parser.CompModule;
import is.fivefivefive.CanDis.WorkBudget;
import is.fivefivefive.CanDis.augmentation.ScopedClassifier;
import is.fivefivefive.CanDis.theory.SemanticProfile;
import java.util.*;

/**
 * Normalization of a single closed predicate before temporal decomposition.
 * A template is only a proposal. The actual resolved bodies must instantiate a
 * checked law under this module's declarations, without an exercise command.
 */
public final class PredicateNormalizer {
    private PredicateNormalizer() {}

    public static final class Replacement {
        public final CompModule module;
        public final Func source;
        public final Expr body;
        public final List<String> steps;
        private Replacement(CompModule module, Func source, Expr body, List<String> steps) {
            this.module = module;
            this.source = source;
            this.body = body;
            this.steps = List.copyOf(steps);
        }
    }

    /** Total extraction order on closed predicate syntax, modulo binder spelling. */
    public static int compare(Func a, Func b) {
        return SideRules.ORDER.compare(FormulaShape.of(a.getBody()),FormulaShape.of(b.getBody()));
    }

    /** Check a root edge without computing a command scope or invoking a solver. */
    public static List<String> structural(CompModule m, Func left, Func right) {
        return structural(m,left,right,SemanticProfile.alloyOverflowForbidding());
    }

    public static List<String> structural(CompModule m, Func left, Func right, SemanticProfile profile) {
        if (!left.isPred || !right.isPred || left.count() != 0 || right.count() != 0
                || !m.getAllFunc().contains(left) || !m.getAllFunc().contains(right)) return List.of();
        var proofs = new TreeSet<String>();
        try {
            var a = FormulaShape.of(left.getBody());
            var b = FormulaShape.of(right.getBody());
            if (a.equals(b)) return List.of();
            proofs.addAll(SideRules.structural(m,a,b));
            var escape = EscapeAlternatives.candidates(m,a).get(b);
            if (escape == null) escape = EscapeAlternatives.candidates(m,b).get(a);
            if (escape != null) proofs.addAll(escape);
        } catch (IllegalArgumentException unsupported) {
            // The independent theorem translation can still support the original AST.
        }
        if (ScopedClassifier.structural(m,left,right)) proofs.add("CLASSIFIER:tuples");
        proofs.addAll(PredicateTheorems.atRoot(m,left.getBody(),right.getBody(),profile.bitwidth()>0));
        return List.copyOf(proofs);
    }

    public static Optional<Replacement> normalize(CompModule m, Func source) {
        return normalize(m,source,SemanticProfile.alloyOverflowForbidding());
    }

    public static Optional<Replacement> normalize(CompModule m, Func source, SemanticProfile profile) {
        if (!source.isPred || source.count() != 0 || !m.getAllFunc().contains(source)) return Optional.empty();
        WorkBudget.charge(1);
        var expr = source.getBody();
        FormulaShape term;
        try {
            term = FormulaShape.of(expr);
        } catch (IllegalArgumentException unsupported) {
            return Optional.empty();
        }
        Builder builder = null;
        List<String> steps = new ArrayList<>();
        // First choose the same universal spelling for all forms of a tuple
        // classifier. Do this once, before descending extraction. A set
        // comprehension can be shorter than its universal spelling.
        var classifier = ScopedClassifier.structuralKey(m,expr);
        if (classifier.isPresent()) {
            builder = new Builder(m);
            try {
                var body = builder.classifier(classifier.get());
                if (classifier.equals(ScopedClassifier.structuralKey(m,body))
                        && !term.equals(FormulaShape.of(body))) {
                    expr = body;
                    term = FormulaShape.of(body);
                    steps.add("CLASSIFIER:tuples");
                }
            } catch (IllegalArgumentException | Err unsupported) {
                // Keep the source when the local binding cannot be rebuilt.
            }
        }
        // Strictly descending extraction prevents cycles, including symmetric rules.
        while (true) {
            WorkBudget.charge(1L + SideRules.nodes(term));
            var side = SideRules.candidates(m,term);
            var indexed = IndexedAlternatives.candidates(m,term);
            var escape = EscapeAlternatives.candidates(m,term);
            var choices = new TreeSet<>(SideRules.ORDER);
            choices.addAll(side);
            choices.addAll(indexed);
            choices.addAll(escape.keySet());
            boolean reduced = false;
            for (var candidate : choices) {
                WorkBudget.charge(1L + SideRules.nodes(candidate));
                if (SideRules.ORDER.compare(candidate,term) >= 0) break;
                if (builder == null) builder = new Builder(m);
                Expr body;
                try {
                    body = builder.read(candidate,new ArrayList<>());
                    if (!body.type().is_bool || !body.errors.isEmpty() || body.ambiguous
                            || !FormulaShape.of(body).equals(candidate)) continue;
                } catch (IllegalArgumentException | Err unsupported) {
                    continue;
                }
                List<String> proof = side.contains(candidate) ? SideRules.structural(m,term,candidate) : List.of();
                if (proof.isEmpty()) proof = escape.getOrDefault(candidate,List.of());
                if (proof.isEmpty() && indexed.contains(candidate))
                    proof = PredicateTheorems.atRoot(m,expr,body,profile.bitwidth()>0);
                if (proof.isEmpty()) continue;
                steps.addAll(proof);
                expr = body;
                term = candidate;
                reduced = true;
                break;
            }
            if (!reduced) break;
        }
        return steps.isEmpty() ? Optional.empty() : Optional.of(new Replacement(m,source,expr,steps));
    }

    /** Rebind de Bruijn indices to fresh variables and use the original relation objects. */
    private static final class Builder {
        private static final Pos P = Pos.UNKNOWN;
        private final Map<String,Expr> names = new HashMap<>();
        private final Set<String> ambiguous = new HashSet<>();
        private final Set<String> reserved = new HashSet<>();

        private void put(String key, Expr value) {
            if (names.putIfAbsent(key,value) != null && names.get(key) != value) ambiguous.add(key);
            reserved.add(key.substring(key.lastIndexOf('/')+1));
        }

        Builder(CompModule module) {
            for (Sig sig : module.getAllReachableSigs()) {
                put("sig:"+sig.label,sig);
                for (Sig.Field field : sig.getFields()) put("field:"+sig.label+"/"+field.label,field);
            }
            for (var m : module.getAllReachableModules())
                for (Func f : m.getAllFunc()) put("call:"+f.label,f);
        }

        private ExprVar fresh(int i, Expr domain) {
            String name = "acgnBound"+i;
            while (reserved.contains(name)) name = name + "_";
            return ExprVar.make(P,name,domain.type());
        }

        Expr classifier(ScopedClassifier.TupleKey k) {
            var domain = k.domain().oneOf();
            var x = fresh(0,domain);
            var binder = new Decl(null,null,null,null,List.of(x),domain);
            var member = (k.negated() ? ExprBinary.Op.NOT_IN : ExprBinary.Op.IN)
                    .make(P,P,x,k.selected());
            var fiber = k.column() ? k.field().join(x) : x.join(k.field());
            return member.iff(k.multiplicity().make(P,fiber)).forAll(binder);
        }

        Expr read(FormulaShape t, List<ExprVar> env) {
            String op = t.tag();
            var children = t.children();
            if (ambiguous.contains(op)) throw new IllegalArgumentException("Overloaded symbol");
            if (op.startsWith("bound:")) {
                int index = env.size() - Integer.parseInt(op.substring(6));
                if (index<0 || index>=env.size()) throw new IllegalArgumentException("Free variable");
                return env.get(index);
            }
            if (op.startsWith("qt:")) {
                var local = new ArrayList<>(env);
                var ds = new ArrayList<Decl>();
                for (int i=0; i<children.size()-1; i++) {
                    var decl = children.get(i);
                    var flags = decl.tag().split(":");
                    if (flags.length!=5 || !flags[0].equals("decl") || !flags[4].equals("false"))
                        throw new IllegalArgumentException("Unsupported declaration");
                    var domain = read(decl.children().get(0),local);
                    var vars = new ArrayList<ExprVar>();
                    int arity = Integer.parseInt(flags[1]);
                    for (int n=0; n<arity; n++) vars.add(fresh(local.size()+n,domain));
                    ds.add(new Decl(null,Boolean.parseBoolean(flags[2]) ? P : null,
                            Boolean.parseBoolean(flags[3]) ? P : null,null,vars,domain));
                    local.addAll(vars);
                }
                return ExprQt.Op.valueOf(op.substring(3)).make(P,P,ds,read(children.get(ds.size()),local));
            }
            if (op.equals("let")) {
                Expr value = read(children.get(0),env);
                var var = fresh(env.size(),value);
                var local = new ArrayList<>(env);
                local.add(var);
                return ExprLet.make(P,var,value,read(children.get(1),local));
            }
            if (op.startsWith("const:NUMBER:")) return ExprConstant.makeNUMBER(Integer.parseInt(op.split(":")[2]));
            if (op.equals("const:IDEN:0:")) return ExprConstant.IDEN;
            if (op.equals("TRUE")) return ExprConstant.TRUE;
            if (op.equals("FALSE")) return ExprConstant.FALSE;
            var args = children.stream().map(x -> read(x,env)).toList();
            if (names.get(op) instanceof Func f) return ExprCall.make(P,P,f,args,0);
            if (names.containsKey(op) && args.isEmpty()) return names.get(op);
            if (op.equals("ite")) return ExprITE.make(P,args.get(0),args.get(1),args.get(2));
            if (op.equals("AND") || op.equals("OR") || op.equals("DISJOINT") || op.equals("TOTALORDER"))
                return ExprList.make(P,P,ExprList.Op.valueOf(op),args);
            if (args.size()==1) return ExprUnary.Op.valueOf(op).make(P,args.get(0));
            if (args.size()==2) return ExprBinary.Op.valueOf(op).make(P,P,args.get(0),args.get(1));
            throw new IllegalArgumentException("Unsupported operator "+op);
        }
    }
}
