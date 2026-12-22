package is.fivefivefive.CanDis;

import java.util.List;
import java.util.Set;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import is.fivefivefive.CanDis.core.EGraphNode;
import is.fivefivefive.CanDis.core.EGraphNode.Opcode;
import parser.ast.nodes.ModelUnit;

/** Parsed relations observed against an arbitrary binary field on both distance paths. */
public final class RexGenClosureTest {
    private static Canonical.Prepared prepare(CompModule module, String predicate) {
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of(predicate), module);
        visitor.visit(new ModelUnit(null, module), null);
        return Canonical.prepare(visitor.getForest().get(visitor.getForestId(predicate)));
    }

    private static void pair(String left, String right, boolean equal) throws Exception {
        String signatures = "sig N { r, s, target: set N } sig Other {}\n";
        pair(signatures, left, right, equal);
    }

    private static void pair(String signatures, String left, String right, boolean equal) throws Exception {
        checkPair(signatures, left, right, equal, false);
    }

    private static void checkPair(String signatures, String left, String right, boolean equal,
            boolean temporal) throws Exception {
        CompModule module = CompUtil.parseEverything_fromString(A4Reporter.NOP, signatures
                + "pred lhs { (" + left + ") = target }\n"
                + "pred rhs { (" + right + ") = target }\n"
                + (temporal ? "check { always ((" + left + ") = (" + right
                        + ")) } for 3 but 1..3 steps" : ""));
        if (temporal) {
            var options = new A4Options();
            options.solver = kodkod.engine.satlab.SATFactory.get("sat4j");
            boolean counterexample = TranslateAlloyToKodkod.execute_command(A4Reporter.NOP,
                    module.getAllReachableSigs(), module.getAllCommands().get(0), options).satisfiable();
            if (counterexample == equal) throw new AssertionError("Unexpected temporal Alloy result: " + left + " vs " + right);
        }
        var a = prepare(module, "lhs");
        var b = prepare(module, "rhs");
        int fast = Canonical.distance(a, b);
        int certified = CanonicalAlloyPipeline.distance(
                CanonicalAlloyPipeline.prepare(a), CanonicalAlloyPipeline.prepare(b));
        if ((fast == 0) != equal || (certified == 0) != equal) {
            throw new AssertionError(left + " vs " + right + ", fast=" + fast + ", certified=" + certified);
        }
    }

    private static EGraphNode expression(Opcode op, ExactAlloyType type, EGraphNode... operands) {
        EGraphNode node = new EGraphNode(1, op, List.of(operands), false, operands.length,
                false, EGraphNode.Metatype.SET);
        node.setExactAlloyType(type);
        return node;
    }

    private static ExactAlloyType type(CompModule module, String expr) throws Exception {
        return ExactAlloyType.fromParser(module.parseOneExpressionFromString(expr).type(), module);
    }

    /** Inspect the representative and preserved source enode before and after saturation. */
    private static void saturationControl(boolean foreignBase) throws Exception {
        String source = "sig N { r : set N }";
        CompModule module = CompUtil.parseEverything_fromString(A4Reporter.NOP, source);
        CompModule other = foreignBase
                ? CompUtil.parseEverything_fromString(A4Reporter.NOP, source) : module;
        EGraphNode edge = expression(Opcode.GLOBALBINDING, type(module, "r"));
        EGraphNode inner = expression(Opcode.GLOBALBINDING, type(other, "r"));
        edge.setSourceName("r");
        inner.setSourceName("r");
        EGraphNode star = expression(Opcode.RCLOSURE, type(module, "*r"), inner);
        EGraphNode lhs = expression(Opcode.JOIN, type(module, "r.(*r)"), edge, star);
        var originalClass = lhs.getEClassRef();
        lhs.saturate();
        if (foreignBase) {
            if (lhs.getOpcode() != Opcode.JOIN) throw new AssertionError("foreign-module path basis admitted");
        } else if (lhs.getOpcode() != Opcode.CLOSURE || !lhs.getExactAlloyType()
                .sameOccurrenceEvidenceAs(type(module, "^r"))
                || !lhs.getEClassRef().equivalentTo(originalClass)
                || lhs.getEClass().getNodes().stream().noneMatch(n -> n.getOpcode() == Opcode.JOIN)) {
            throw new AssertionError("path basis, output type or source e-class lost");
        }
    }

    private static void unionedOperands() throws Exception {
        CompModule module = CompUtil.parseEverything_fromString(A4Reporter.NOP, "sig N { r, s: set N }");
        EGraphNode r = expression(Opcode.GLOBALBINDING, type(module, "r"));
        EGraphNode s = expression(Opcode.GLOBALBINDING, type(module, "s"));
        r.setSourceName("r");
        s.setSourceName("s");
        EGraphNode star = expression(Opcode.RCLOSURE, type(module, "*s"), s);
        EGraphNode joined = expression(Opcode.JOIN, type(module, "r.(*s)"), r, star);
        if (r.getEClassRef().equivalentTo(s.getEClassRef())) throw new AssertionError("expected two classes");
        EGraphNode.union(r.getEClassRef(), s.getEClassRef());
        EGraphNode n = expression(Opcode.GLOBALBINDING, type(module, "N"));
        n.setSourceName("N");
        EGraphNode left = expression(Opcode.ARROW, type(module, "N -> (r.(*s))"), n, joined);
        EGraphNode right = expression(Opcode.ARROW, type(module, "(r.(*s)) -> N"), joined, n);
        EGraphNode together = expression(Opcode.ARROW, type(module, "(N -> (r.(*s))) -> ((r.(*s)) -> N)"),
                left, right);
        together.saturate();
        ExactAlloyType triple = type(module, "N -> N -> N");
        if (!left.getExactAlloyType().sameOccurrenceEvidenceAs(triple)
                || !right.getExactAlloyType().sameOccurrenceEvidenceAs(triple)) {
            throw new AssertionError("the narrowed path type must reach both parents of the shared JOIN");
        }
        if (joined.getOpcode() != Opcode.CLOSURE || !joined.getChildClasses().get(0).equivalentTo(r.getEClassRef())) {
            throw new AssertionError("the distinct but unioned path bases were not matched");
        }
    }

    private static void timeVaryingUniverse() throws Exception {
        String module = "var sig N { var r, target: set N } sig S { var bounded: set S }\n";
        for (String expression : List.of("(r').(*(r'))", "(*(r')).(r')", "(^(r')).(*(r'))", "(*(r')).(^(r'))")) {
            checkPair(module, expression, "^(r')", false, true);
        }
        checkPair(module, "(*(r')).(*(r'))", "*(r')", false, true);
        checkPair(module, "((r').iden)", "r'", false, true);
        checkPair(module, "(iden.(r'))", "r'", false, true);
        checkPair(module, "r.(*r)", "^r", true, true);
        checkPair(module, "(bounded').(*(bounded'))", "^(bounded')", true, true);
        checkPair(module, "(*r).(*r)", "*r", true, true);
        checkPair(module, "iden.r", "r", true, true);
        checkPair(module, "(^(r')).(r')", "(r').(^(r'))", true, true);
        checkPair(module, "(^(r')).(^(r'))", "(r').(^(r'))", true, true);
        checkPair(module, "^(*(r'))", "*(r')", true, true);
        checkPair(module, "*(*(r'))", "*(r')", true, true);
        checkPair(module, "*(^(r'))", "*(r')", true, true);
        checkPair(module, "~(*(r'))", "*(~(r'))", true, true);
        checkPair(module, "*iden", "iden", true, true);

        // Exactly one endpoint of the primed field is always in the current
        // universe. Swapping the fixed side swaps the admitted products.
        for (boolean fixedDomain : List.of(false, true)) {
            String schema = fixedDomain
                    ? "sig S { var e, target: set N } var sig N {}\n"
                    : "var sig N { var e, target: set S } sig S {}\n";
            checkPair(schema, "(*(e')).(e')", "^(e')", fixedDomain, true);
            checkPair(schema, "(*(e')).(^(e'))", "^(e')", fixedDomain, true);
            checkPair(schema, "(e').(*(e'))", "^(e')", !fixedDomain, true);
            checkPair(schema, "(^(e')).(*(e'))", "^(e')", !fixedDomain, true);
            checkPair(schema, "(*(e')).(*(e'))", "*(e')", true, true);
        }
    }

    public static void main(String[] args) throws Exception {
        timeVaryingUniverse();
        unionedOperands();
        saturationControl(false);
        saturationControl(true);
        pair("r.(*r)", "^r", true);
        pair("(N -> (r.(*r))).N", "(N -> (^r)).N", true);
        pair("(N -> ((r.(*r)) + s)).N", "(N -> ((^r) + s)).N", true);
        pair("(N -> (some N => (r.(*r)) else s)).N", "(N -> (some N => (^r) else s)).N", true);
        pair("abstract sig N { target: set N } sig A extends N { p: set B } "
                        + "sig B extends N { q: set C } sig C extends N {}\n",
                "(p+q).(*(p+q))", "^(p+q)", true);
        pair("(*r).r", "^r", true);
        pair("(*r).(*r)", "*r", true);
        pair("(*r).(^r)", "^r", true);
        pair("(^r).(*r)", "^r", true);
        pair("(^r).r", "r.(^r)", true);
        pair("(^r).(^r)", "r.(^r)", true);
        pair("^(N -> N)", "N -> N", true);
        pair("~(r.s)", "(~s).(~r)", true);
        pair("~(r.(~s))", "s.(~r)", true);
        pair("~(r + ~s)", "(~r) + s", true);
        pair("~(r & ~s)", "(~r) & s", true);
        pair("~(r - ~s)", "(~r) - s", true);
        pair("~(^r)", "^(~r)", true);
        pair("~(*r)", "*(~r)", true);
        pair("~(~r)", "r", true);
        pair("^(*r)", "*r", true);
        pair("*(^r)", "*r", true);
        pair("(^r).(^r)", "^r", false);
        pair("r.(*s)", "^r", false);
        pair("~(r.s)", "(~r).(~s)", false);
        pair("~(r.(~s))", "(~r).s", false);
        System.out.println("RexGenClosureTest passed");
    }
}
