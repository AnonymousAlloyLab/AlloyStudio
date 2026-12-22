package is.fivefivefive.CanDis.augmentation;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.*;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import java.util.*;

/** Classification by one field row or column, with a separate count-free structural route. */
public final class ScopedClassifier {
    private ScopedClassifier() {}
    public enum Observation { SIGNED, TUPLES, RESIDUE }
    public record Key(Sig domain,Sig selected,Sig.Field field,boolean column,ExprBinary.Op op,int literal) {}
    public record Read(Key key,ExprBinary.Op operandFirstOp,int sourceLiteral,boolean complemented,
                       Optional<ExprUnary.Op> multiplicity,Optional<FiberWitness.Proof> witness,List<Integer> excluded) {
        public Observation observation() {
            return !excluded.isEmpty()?Observation.RESIDUE:multiplicity.isPresent()?Observation.TUPLES:Observation.SIGNED;
        }
    }
    public record Match(Command command,Sig.PrimSig varying,int cap,int width,Key key,
                        Map<Func,List<SplitClassifier.Arm>> arms,Map<Func,List<ExprUnary.Op>> frames) {
        Read first(Func f) {return arms.get(f).get(0).read();}
    }

    // The two readers share the checked quantifiers, implication arms and
    // projections. Only the command reader interprets integer observations.
    interface Reader<T> {
        T test(Expr source, Expr owner, Sig domain, Sig selected, boolean negated);
        T witness(Sig domain, Sig selected, FiberWitness.Term term, boolean negated);
        Sig domain(T read);
        Sig selected(T read);
        boolean projects(T read, Sig.Field field, boolean column);
    }

    record CommandReader(int width) implements Reader<Read> {
        public Read test(Expr source, Expr owner, Sig d, Sig s, boolean negated) {
            return ScopedClassifier.test(source,owner,d,s,negated,width);
        }
        public Read witness(Sig d, Sig s, FiberWitness.Term term, boolean negated) {
            return ScopedClassifier.witness(d,s,term,negated,width);
        }
        public Sig domain(Read read) { return read.key.domain; }
        public Sig selected(Read read) { return read.key.selected; }
        public boolean projects(Read read, Sig.Field field, boolean column) {
            return read.key.field==field && read.key.column==column && ClassifiedSet.rejectsZero(read.key);
        }
    }

    /** all t:domain | t in selected iff [not] multiplicity (column ? field.t : t.field). */
    public record TupleKey(Sig domain, Sig selected, Sig.Field field, boolean column,
                           ExprUnary.Op multiplicity, boolean negated) {}

    private static final Reader<TupleKey> TUPLES = new Reader<>() {
        public Sig domain(TupleKey read) { return read.domain; }
        public Sig selected(TupleKey read) { return read.selected; }
        public boolean projects(TupleKey read, Sig.Field field, boolean column) {
            // AdaptiveClassifierProjection.project/project_right require an
            // incident edge of this exact relation whenever the test holds.
            if (read.field != field || read.column != column) return false;
            return switch (read.multiplicity) {
                case SOME, ONE -> !read.negated;
                case NO, LONE -> read.negated;
                default -> false;
            };
        }
        public TupleKey test(Expr source, Expr owner, Sig d, Sig s, boolean negated) {
            Expr e = source.deNOP();
            while (e instanceof ExprUnary u && u.op == ExprUnary.Op.NOT) {
                negated = !negated;
                e = u.sub.deNOP();
            }
            if (!(e instanceof ExprUnary u)) {
                var term = FiberWitness.read(e,owner);
                return term == null ? null : witness(d,s,term,negated);
            }
            // Only a tuple multiplicity on the actual bound atom is allowed.
            // A cardinality, excluded count, cast or altered relation is a miss.
            if (!(u.sub.deNOP() instanceof ExprBinary join)) return null;
            var fiber = ScopedFiberRun.join(join,owner);
            if (fiber == null) return null;
            var op = u.op;
            switch (op) {
                case NO, SOME -> {
                    if (negated) op = op == ExprUnary.Op.NO ? ExprUnary.Op.SOME : ExprUnary.Op.NO;
                    negated = false;
                }
                case ONE, LONE -> { }
                default -> { return null; }
            }
            return new TupleKey(d,s,fiber.field(),fiber.column(),op,negated);
        }
        public TupleKey witness(Sig d, Sig s, FiberWitness.Term term, boolean negated) {
            // AdaptiveFiberWitness.grouped and some_not_one both prove ¬lone.
            var fiber = term.fiber();
            return new TupleKey(d,s,fiber.field(),fiber.column(),ExprUnary.Op.LONE,!negated);
        }
    };

    /** Extract a complete declaration-only classifier, including freshly rebuilt bodies. */
    public static Optional<TupleKey> structuralKey(CompModule m, Expr body) {
        if (m == null || body == null || body.ambiguous || !body.errors.isEmpty()
                || !body.type().is_bool || body.hasTemporal()) return Optional.empty();
        var arms = SplitClassifier.classify(body.deNOP(),TUPLES);
        if (arms.isEmpty()) return Optional.empty();
        var key = arms.get(0).read();
        // AdaptiveClassifierArms.classify_split and duplicate require every
        // necessary and sufficient test to classify the very same fiber.
        for (var arm : arms) if (!key.equals(arm.read())) return Optional.empty();
        var products = key.field.type().fold();
        if (products.size() != 1 || products.get(0).size() != 2
                || products.get(0).get(key.column ? 0 : 1).builtin
                || !ScopedOperands.contained(key.selected,key.domain)) return Optional.empty();
        boolean domain = false, selected = false, field = false;
        for (var sig : m.getAllReachableSigs()) {
            if (sig.builtin) continue;
            if (sig.isVariable != null) return Optional.empty();
            domain |= sig == key.domain;
            selected |= sig == key.selected;
            for (var f : sig.getFields()) {
                if (f.isVariable != null) return Optional.empty();
                field |= f == key.field;
            }
        }
        return domain && selected && field ? Optional.of(key) : Optional.empty();
    }

    public static boolean structural(CompModule m, Func a, Func b) {
        if (m == null || a == null || b == null || a == b || !a.isPred || !b.isPred
                || a.count() != 0 || b.count() != 0 || !m.getAllFunc().contains(a)
                || !m.getAllFunc().contains(b)) return false;
        var left = structuralKey(m,a.getBody());
        return left.isPresent() && left.equals(structuralKey(m,b.getBody()));
    }

    static <T> T read(Expr body,Reader<T> reader) {
        Expr e=body.deNOP();
        if(e instanceof ExprQt q && q.op==ExprQt.Op.ALL && q.sub.deNOP() instanceof ExprBinary b && b.op==ExprBinary.Op.IFF) {
            var first=iff(q,b.left,b.right,reader);
            return first!=null ? first : iff(q,b.right,b.left,reader);
        }
        if(e instanceof ExprBinary b && b.op==ExprBinary.Op.EQUALS) {
            var first=comprehension(b.left,b.right,reader);
            return first!=null ? first : comprehension(b.right,b.left,reader);
        }
        return null;
    }
    private static Sig domain(ExprQt q) {
        return q.decls.size()==1 && ScopedOperands.singletonDomain(q.decls.get(0)) instanceof Sig s && !s.builtin ? s : null;
    }
    private static <T> T comprehension(Expr name,Expr set,Reader<T> reader) {
        if(!(name.deNOP() instanceof Sig s) || s.builtin || !(set.deNOP() instanceof ExprQt q) ||
                q.op!=ExprQt.Op.COMPREHENSION) return null;
        var d=domain(q);
        return d!=null && ScopedOperands.contained(s,d) ?
                reader.test(q.sub,q.decls.get(0).names.get(0),d,s,false) : null;
    }
    private static <T> T iff(ExprQt q,Expr membership,Expr test,Reader<T> reader) {
        var d=domain(q); if(d==null) return null;
        Expr x=q.decls.get(0).names.get(0), e=membership.deNOP();
        boolean neg=false;
        while(e instanceof ExprUnary u && u.op==ExprUnary.Op.NOT) {neg=!neg; e=u.sub.deNOP();}
        if(!(e instanceof ExprBinary b) || (b.op!=ExprBinary.Op.IN && b.op!=ExprBinary.Op.NOT_IN) ||
                b.left.deNOP()!=x || !(b.right.deNOP() instanceof Sig s) || s.builtin) return null;
        return reader.test(test,x,d,s,neg^(b.op==ExprBinary.Op.NOT_IN));
    }
    static Read test(Expr source,Expr x,Sig d,Sig s,boolean neg,int width) {
        Expr e=source.deNOP();
        while(e instanceof ExprUnary u && u.op==ExprUnary.Op.NOT) {neg=!neg; e=u.sub.deNOP();}
        var count=CardinalityThreshold.read(e,width).orElse(null);
        ExprUnary.Op mult=null;
        if(count==null) {
            if(!(e instanceof ExprUnary u)) {
                var term=FiberWitness.read(e,x);
                if(term!=null) return witness(d,s,term,neg,width);
                var omitted=ExcludedFiber.read(e,x,width);
                return omitted==null ? null : finish(d,s,omitted.fiber(),ExprBinary.Op.GT,omitted.k(),neg,width,
                        null,null,omitted.literals());
            }
            mult=u.op;
            count=switch(mult) {
                case NO, ONE -> new CardinalityThreshold.Read(u.sub,ExprBinary.Op.EQUALS,mult==ExprUnary.Op.NO?0:1,width);
                case LONE -> new CardinalityThreshold.Read(u.sub,ExprBinary.Op.LTE,1,width);
                case SOME -> new CardinalityThreshold.Read(u.sub,ExprBinary.Op.GT,0,width);
                default -> null;
            };
        }
        if(count==null || !(count.relation().deNOP() instanceof ExprBinary j)) return null;
        var fiber=ScopedFiberRun.join(j,x);
        return fiber==null?null:finish(d,s,fiber,count.comparison(),count.literal(),neg,width,mult,null,List.of());
    }
    static Read witness(Sig d,Sig s,FiberWitness.Term term,boolean neg,int width) {
        return finish(d,s,term.fiber(),ExprBinary.Op.LTE,1,!neg,width,ExprUnary.Op.LONE,term.proof(),List.of());
    }
    private static Read finish(Sig d,Sig s,ScopedFiberRun.Fiber fiber,ExprBinary.Op op,int k,boolean neg,
                               int width,ExprUnary.Op mult,FiberWitness.Proof witness,List<Integer> excluded) {
        var bound=CardinalityThreshold.inclusive(neg?CardinalityThreshold.complement(op):op,k,width);
        return new Read(new Key(d,s,fiber.field(),fiber.column(),bound.comparison(),bound.literal()),
                op,k,neg,Optional.ofNullable(mult),Optional.ofNullable(witness),excluded);
    }
    private static boolean safe(ExprUnary.Op mult,int cap,int width) {
        long modulus=1L<<width;
        return switch(mult) {
            case NO -> cap<modulus;
            case ONE -> cap<=modulus;
            case SOME,LONE -> 2L*cap<modulus;
            default -> false;
        };
    }
    private static boolean compatible(Read a,Read b,int cap,int width) {
        var x=a.observation(); var y=b.observation();
        if(x==y) return true;
        if(x==Observation.RESIDUE || y==Observation.RESIDUE) {
            boolean signed=x==Observation.SIGNED || y==Observation.SIGNED;
            return (signed?2L*cap:cap)<(1L<<width);
        }
        return safe(a.multiplicity.or(()->b.multiplicity).orElseThrow(),cap,width);
    }
    public static Optional<Match> match(ScopedFiberRun run,Func a,Func b) {
        var ends=run.atSameFrame(a,b).orElse(null);
        if(ends==null) return Optional.empty();
        int width=run.solution().getBitwidth();
        var l=SplitClassifier.read(ends.left(),width); var r=SplitClassifier.read(ends.right(),width);
        if(l.isEmpty() || r.isEmpty()) return Optional.empty();
        var k=l.get(0).read().key; var products=k.field.type().fold();
        if(products.size()!=1 || products.get(0).size()!=2) return Optional.empty();
        var varying=products.get(0).get(k.column?0:1);
        var bound=run.targetBound(a,b,varying).orElse(null);
        if(varying.builtin || bound==null) return Optional.empty();
        var arms=new ArrayList<>(l); arms.addAll(r);
        for(int i=0;i<arms.size();i++) {
            var read=arms.get(i).read();
            if(!k.equals(read.key)) return Optional.empty();
            for(int j=0;j<i;j++) if(!compatible(read,arms.get(j).read(),bound.cap(),width)) return Optional.empty();
        }
        return Optional.of(new Match(bound.command(),varying,bound.cap(),width,k,
                a==b?Map.of(a,l):Map.of(a,l,b,r),ends.sourceFrames()));
    }
    public static void main(String[] args) throws Exception {
        if(args.length<4 || args.length%2!=0) throw new IllegalArgumentException("module.als command-index predicate reference [predicate reference ...]");
        var m=CompUtil.parseEverything_fromFile(A4Reporter.NOP,null,args[0]);
        var run=ScopedFiberRun.execute(m,Integer.parseInt(args[1]));
        for(int i=2;i<args.length;i+=2) {
            var a=ScopedFiberRun.predicate(m,args[i]); var b=ScopedFiberRun.predicate(m,args[i+1]);
            var result=match(run,a,b).map(v->"SCOPED_CLASSIFIER "+v.key+" varying="+v.varying.label+" cap="+v.cap+
                    " width="+v.width+" command="+v.command+" "+a.label+"="+v.arms.get(a)+" "+b.label+"="+v.arms.get(b))
                    .orElse("NO_CLASSIFIER_RULE");
            System.out.println(args[i]+" / "+args[i+1]+": "+result);
        }
    }
}
