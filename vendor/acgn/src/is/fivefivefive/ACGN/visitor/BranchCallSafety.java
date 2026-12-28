package is.fivefivefive.ACGN.visitor;

import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Set;

import edu.mit.csail.sdg.ast.Decl;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.ast.ExprBinary;
import edu.mit.csail.sdg.ast.ExprCall;
import edu.mit.csail.sdg.ast.ExprConstant;
import edu.mit.csail.sdg.ast.ExprITE;
import edu.mit.csail.sdg.ast.ExprLet;
import edu.mit.csail.sdg.ast.ExprList;
import edu.mit.csail.sdg.ast.ExprQt;
import edu.mit.csail.sdg.ast.ExprUnary;
import edu.mit.csail.sdg.ast.ExprVar;
import edu.mit.csail.sdg.ast.Func;
import edu.mit.csail.sdg.ast.Sig;
import edu.mit.csail.sdg.parser.CompModule;
import is.fivefivefive.ACGN.alloy.CallSymbol;
import parser.ast.nodes.Call;
import parser.ast.nodes.ModelUnit;
import parser.ast.nodes.Node;
import parser.ast.nodes.ResolvedCallOrigins;

/** Evidence for one occurrence, issued before lowering can hide arithmetic behind a CALL or REF. */
final class BranchCallSafety {
    // A deeper tree can safely fall back to retaining its branch.
    private static final int MAX_DEPTH = 192;
    static boolean isSafe(CompModule module, CallSymbol source, Call call) {
        if (source.getKind() != CallSymbol.Kind.FORMULA || !source.isDeclarationBound()
                || source.getDeclaredArity() != 0 || !call.getArguments().isEmpty()) return false;
        ExprCall original = ResolvedCallOrigins.original(call);
        if (original == null || !original.args.isEmpty()) return false;
        Node owner = call;
        int remaining = MAX_DEPTH;
        while (owner != null && !(owner instanceof ModelUnit) && remaining-- > 0) owner = owner.getParent();
        if (!(owner instanceof ModelUnit tree) || !tree.wasParsedFrom(module)
                || ResolvedCallOrigins.sessionIdentity(call) != ResolvedCallOrigins.sessionIdentity(tree)) return false;
        String name = source.getSourceName();
        String label = name.startsWith("this/") ? name : "this/" + name;
        return original.fun.label.equals(label) && new BranchCallSafety(module).safe(original, MAX_DEPTH);
    }

    /** Local to one inspection. Shared subtrees are checked once, active back edges fail closed. */
    private final Set<Func> locals = Collections.newSetFromMap(new IdentityHashMap<>());
    private final IdentityHashMap<Expr, Boolean> checked = new IdentityHashMap<>();

    private BranchCallSafety(CompModule module) {
        for (Func fun : module.getAllFunc()) locals.add(fun);
    }

    private boolean safe(Expr e, int depth) {
        if (e == null || depth == 0 || e.ambiguous || !e.errors.isEmpty() || e.type().is_int()) return false;
        Boolean prior = checked.putIfAbsent(e, false);
        if (prior != null) return prior;
        if (!inspect(e, depth - 1)) return false;
        checked.put(e, true);
        return true;
    }

    private boolean domains(Iterable<Decl> decls, int depth) {
        for (Decl decl : decls) if (!safe(decl.expr, depth)) return false;
        return true;
    }

    private boolean inspect(Expr e, int depth) {
        if (e instanceof ExprCall call) {
            Func fun = call.fun;
            if (!locals.contains(fun) || !fun.isPred || !call.type().is_bool
                    || call.args.size() != fun.count()) return false;
            for (Expr arg : call.args) if (!safe(arg, depth)) return false;
            return domains(fun.decls, depth) && safe(fun.getBody(), depth);
        }
        if (e instanceof ExprQt qt) return switch (qt.op) {
            case ALL, NO, SOME, ONE, LONE, COMPREHENSION ->
                domains(qt.decls, depth) && safe(qt.sub, depth);
            default -> false;
        };
        if (e instanceof ExprUnary u) return switch (u.op) {
            case SOMEOF, LONEOF, ONEOF, SETOF, EXACTLYOF, NOT, AFTER, ALWAYS, EVENTUALLY,
                    BEFORE, HISTORICALLY, ONCE, NO, SOME, LONE, ONE, TRANSPOSE, PRIME,
                    RCLOSURE, CLOSURE, NOOP -> safe(u.sub, depth);
            default -> false;
        };
        if (e instanceof ExprBinary b) return switch (b.op) {
            case ARROW, ANY_ARROW_SOME, ANY_ARROW_ONE, ANY_ARROW_LONE,
                    SOME_ARROW_ANY, SOME_ARROW_SOME, SOME_ARROW_ONE, SOME_ARROW_LONE,
                    ONE_ARROW_ANY, ONE_ARROW_SOME, ONE_ARROW_ONE, ONE_ARROW_LONE,
                    LONE_ARROW_ANY, LONE_ARROW_SOME, LONE_ARROW_ONE, LONE_ARROW_LONE,
                    JOIN, DOMAIN, RANGE, INTERSECT, PLUSPLUS, PLUS, MINUS, EQUALS, NOT_EQUALS,
                    IMPLIES, IN, NOT_IN, AND, OR, IFF, UNTIL, RELEASES, SINCE, TRIGGERED ->
                safe(b.left, depth) && safe(b.right, depth);
            default -> false;
        };
        if (e instanceof ExprList list) return switch (list.op) {
            case AND, OR, DISJOINT, TOTALORDER -> {
                for (Expr arg : list.args) if (!safe(arg, depth)) yield false;
                yield true;
            }
            default -> false;
        };
        if (e instanceof ExprLet let) return safe(let.expr, depth) && safe(let.sub, depth);
        if (e instanceof ExprITE ite)
            return safe(ite.cond, depth) && safe(ite.left, depth) && safe(ite.right, depth);
        if (e instanceof ExprConstant c) return switch (c.op) {
            case TRUE, FALSE, IDEN, EMPTYNESS, STRING -> true;
            default -> false;
        };
        return e instanceof Sig || e instanceof Sig.Field || e instanceof ExprVar;
    }
}
