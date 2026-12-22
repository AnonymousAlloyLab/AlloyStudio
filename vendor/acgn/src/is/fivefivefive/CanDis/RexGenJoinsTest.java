package is.fivefivefive.CanDis;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import is.fivefivefive.ACGN.alloy.SigSymbol;
import is.fivefivefive.CanDis.core.EGraphNode;
import java.util.Collections;
import java.util.List;
import java.util.Set;
import parser.ast.nodes.ModelUnit;

/** Parser-to-e-graph rewrites and native Alloy countermodels for their guard boundaries. */
public final class RexGenJoinsTest {
    private static final String DECLS = """
        sig A { r, s: set A }
        sig B {}
        sig Part extends A { toWide: set A }
        sig More { toPart: set Part }
        sig Slice in A {}
        one sig Key in A {}
        lone sig Maybe in A {}
        some sig Many in A {}
        """;

    public static void main(String[] args) throws Exception {
        pair("unary converse left", "Slice.(~r)", "r.Slice", true);
        pair("unary converse right", "(~r).Slice", "Slice.r", true);
        pair("product right", "r.(Slice -> B)", "(r.Slice) -> B", true);
        pair("product left", "(B -> Slice).r", "B -> (Slice.r)", true);
        pair("positive projection left", "Key.(Key -> B)", "B", true);
        pair("positive projection right", "(B -> Many).Many", "B", true);
        pair("typed projection left", "A.(A -> r)", "r", true);
        pair("typed projection right", "(r -> A).A", "r", true);
        pair("optional projection", "Slice.(Slice -> B)", "B", false);
        pair("erased subset projection", "Slice.(Slice -> r)", "r", false);
        pair("carrier positive left", "A.(^r)", "A.r", true);
        pair("carrier positive right", "(^r).A", "r.A", true);
        pair("carrier star left", "A.(*r)", "A", true);
        pair("carrier star right", "(*r).A", "A", true);
        pair("subset carrier", "Slice.(*r)", "Slice", false);
        pair("difference left boundary", "(A - Slice).(Slice -> B)", "B - B", true);
        pair("difference right boundary", "(B -> Slice).(A - Slice)", "B - B", true);
        pair("removed left boundary", "Slice.((A - Slice) -> B)", "B - B", true);
        pair("removed right boundary", "(B -> (A - Slice)).Slice", "B - B", true);
        pair("singleton intersection left", "(Maybe.r) & (Maybe.s)", "Maybe.(r & s)", true);
        pair("singleton intersection right", "(r.Key) & (s.Key)", "(r & s).Key", true);
        pair("unrestricted join intersection", "(A.r) & (A.s)", "A.(r & s)", false);
        pair("higher-arity difference", "(r - s).(s -> B)", "(none -> none -> none)", false);
        // Binary tuples are nonempty here but their join boundary is disjoint.
        formulaPair("higher-arity nonempty projection",
                "some ((Key -> B).((Key -> B) -> A))", "some A",
                "some B and not (lhs iff rhs)",
                false);
        formulaPair("alpha-renamed unary boundary", "all x : A | some (x.(~r))",
                "all y : A | some (r.y)", "not (lhs iff rhs)", true);
        for (String decl : List.of("A", "one A", "some A", "lone A", "set A")) {
            boolean positive = decl.equals("A") || decl.equals("one A") || decl.equals("some A");
            boolean unique = decl.equals("A") || decl.equals("one A") || decl.equals("lone A");
            String quant = "some x : " + decl + " | ";
            formulaPair("bound projection " + decl, quant + "no x.r and x.(x -> B) = B",
                    quant + "no x.r and B = B", quant + "x.(x -> B) != B", positive);
            formulaPair("bound intersection " + decl, quant + "(x.r & x.s) = A",
                    quant + "x.(r & s) = A", quant + "(x.r & x.s) != x.(r & s)", unique);
        }
        formulaPair("shadowed declaration", "some x:A | some x.r and (some x:set A | no x and x.(x->B) = B)",
                "some x:A | some x.r and (some x:set A | no x and B = B)",
                "some B and some r and (some x:set A | no x and x.(x->B) != B)", false);
        formulaPair("an individual is not its full carrier", "all x:A | x.(*r) = x",
                "all x:A | x = x", "some x:A | x.(*r) != x", false);
        compare("called parameter multiplicity", "[x: one A]", "x.(x -> B) = B", "B = B",
                "not (lhs[none] iff rhs[none])", false);
        compare(DECLS + "var sig Moving { var edge: set Moving }", "mutable carrier at a different state", "",
                "Moving.(*(edge')) = Moving", "Moving = Moving",
                "some Moving.(*(edge')) - Moving", false);
        pair("domain-only positive left", "Part.(^toWide)", "Part.toWide", true);
        pair("domain-only positive right", "(^toWide).Part", "toWide.Part", true);
        pair("range-only positive left", "Part.(^toPart)", "Part.toPart", true);
        pair("range-only positive right", "(^toPart).Part", "toPart.Part", true);
        pair("range-only star", "Part.(*toPart)", "Part", true);
        pair("domain-only star", "(*toWide).Part", "Part", true);
        pair("domain does not contain the range", "Part.(*toWide)", "Part", false);
        pair("range does not contain the domain", "(*toPart).Part", "Part", false);
        pair("restricted arbitrary unary carrier", "Slice.(* (r :> Slice))", "Slice", true);
        pair("restricted arbitrary unary carrier mirror", "(*(Slice <: r)).Slice", "Slice", true);
        checkOpenActuals();
        checkNestedDeclarationAuthority();
        rejectForeignMultiplicity();
        RexGenTemporalCarrierTest.check();
        System.out.println("RexGenJoinsTest passed");
    }

    private static void pair(String name, String left, String right, boolean equal) throws Exception {
        CompModule schema = CompUtil.parseEverything_fromString(A4Reporter.NOP, DECLS);
        int arity = CompUtil.parseOneExpression_fromString(schema, left).type().arity();
        String columns = String.join(" -> ", Collections.nCopies(arity, "univ"));
        String params = "[expected: set (" + columns + ")]";
        compare(name, params, "(" + left + ") = expected", "(" + right + ") = expected",
                "(" + left + ") != (" + right + ")", equal);
    }

    private static void formulaPair(String name, String left, String right, String inequivalence,
            boolean equal) throws Exception {
        compare(name, "", left, right, inequivalence, equal);
    }

    private static void compare(String name, String params, String left, String right, String inequivalence,
            boolean equal) throws Exception {
        compare(DECLS, name, params, left, right, inequivalence, equal);
    }

    private static void compare(String declarations, String name, String params, String left, String right,
            String inequivalence, boolean equal) throws Exception {
        String source = declarations + "\npred lhs" + params + " { " + left + " }\npred rhs" + params + " { " + right + " }";
        CompModule module = CompUtil.parseEverything_fromString(A4Reporter.NOP, source);
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of("lhs", "rhs"), module);
        visitor.visit(new ModelUnit(null, module), null);
        var lhs = Canonical.prepare(visitor.getForest().get(visitor.getForestId("lhs")));
        var rhs = Canonical.prepare(visitor.getForest().get(visitor.getForestId("rhs")));
        if ((Canonical.distance(lhs, rhs) == 0) != equal)
            throw new AssertionError(name + " canonical distance: " + Canonical.irTemporalFol(lhs)
                    + " compared with " + Canonical.irTemporalFol(rhs));
        var certifiedLeft = CanonicalAlloyPipeline.prepare(lhs);
        var certifiedRight = CanonicalAlloyPipeline.prepare(rhs);
        if ((CanonicalAlloyPipeline.distance(certifiedLeft, certifiedRight) == 0) != equal
                || certifiedLeft.canonicalObservation().equivalentTo(certifiedRight.canonicalObservation()) != equal) {
            throw new AssertionError(name + " certified canonical distance or observation");
        }
        var diff = CompUtil.parseOneExpression_fromString(module, inequivalence);
        boolean counterexample = satisfiable(module, new Command(false, 3, 4, 4, null, diff));
        if (equal == counterexample) throw new AssertionError(name + " unexpected Alloy SAT=" + counterexample);
    }

    private static void checkOpenActuals() throws Exception {
        String declarations = "var sig A {} sig B {} fun echo[x:B]: B {x} fun future: B {B + A'}";
        for (String formal : List.of("A", "one A", "some A")) {
            compare(declarations, "empty actual for " + formal, "[x:" + formal + "]", "x in none", "some none",
                    "not (lhs[none] iff rhs[none])", false);
            compare(declarations, "negated empty actual for " + formal, "[x:" + formal + "]", "x not in none",
                    "no none", "not (lhs[none] iff rhs[none])", false);
        }
        String wider = "not (lhs[A' + B] iff rhs[A' + B])";
        for (String body : List.of("x in univ", "x in B", "(x + x) in B", "no (x - B)",
                "all y:x | y in B", "all y:x | y in univ", "echo[x] in B", "future in B",
                "future in univ")) {
            compare(declarations, "wider actual for " + body, "[x:B]", body, "no none", wider, false);
        }
        checkCallableMatrix(declarations);
        for (String domain : List.of("x", "echo[x]", "A'")) {
            String carrier = domain.equals("A'") ? "A" : "B";
            checkRoundTrip(declarations, "B", "some y:" + domain + " | y != " + carrier, "A'+(B-B)");
        }
        for (String formal : List.of("one B", "some B")) {
            checkRoundTrip(declarations, formal, "no A and (all y:B | y != B)", "none");
        }
        compare(declarations, "negated wider actual", "[x:B]", "x not in univ", "some none", wider, false);
        compare(declarations, "wider closure range", "[x:B->B]", "x.(*x) = ^x", "no none",
                "not (lhs[B->(A'+(B-B))] iff rhs[B->(A'+(B-B))])", false);
        compare(declarations, "wider carrier range", "[x:B->B]", "B.(*x) = B", "no none",
                "not (lhs[B->(A'+(B-B))] iff rhs[B->(A'+(B-B))])", false);
        compare(declarations, "wider restricted domain", "[x:B->B]", "(B <: x) = x", "no none",
                "not (lhs[(A'+(B-B))->B] iff rhs[(A'+(B-B))->B])", false);
        compare(declarations, "explicitly restricted actual", "[x:B]", "(x & B) in B", "no none", wider, true);
        compare(declarations, "quantified singleton remains inhabited", "", "all y:B | y not in none",
                "no none", "not (lhs iff rhs)", true);
    }

    private static void checkRoundTrip(String declarations, String formal, String body, String actual)
            throws Exception {
        String source = declarations + "\npred original[x:" + formal + "] { " + body + " }";
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, source);
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of("original"), module);
        visitor.visit(new ModelUnit(null, module), null);
        var forms = Canonical.prepare(visitor.getForest().get(visitor.getForestId("original"))).normalizedForms();
        String rewritten = CanonicalBacktranslator.formula(forms);
        String name = forms.get(0).getParams().get(0).getName();
        var oracle = CompUtil.parseEverything_fromString(A4Reporter.NOP, source
                + "\npred rewritten[" + name + ":" + formal + "] { " + rewritten + " }"
                + "\ncheck { original[" + actual + "] iff rewritten[" + actual + "] } for 3 but 1..3 steps");
        if (satisfiable(oracle, oracle.getAllCommands().get(0))) {
            throw new AssertionError(body + " changed truth in " + rewritten);
        }
    }

    private static void checkNestedDeclarationAuthority() throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP,
                "sig B {} pred p {all x:B | some y:x | y=x}");
        var tree = new ModelUnit(null, module);
        var outer = (parser.ast.nodes.QtFormula) parser.util.AlloyUtil.unwrapAst(tree.getPredDeclList().get(0).getBody());
        var inner = (parser.ast.nodes.QtFormula) parser.util.AlloyUtil.unwrapAst(outer.getBody());
        var nested = inner.getVarDecls().get(0);
        var slots = parser.ast.nodes.ResolvedBindingOrigins.declaration(nested);
        if (slots.size() != 1 || !slots.get(0).hasSourceTypeBound()) {
            throw new AssertionError("nested quantified read lost its genuine source upper bound");
        }
        var domain = outer.getVarDecls().get(0).getExpr();
        while (domain instanceof parser.ast.nodes.UnaryExpr unary) domain = unary.getSub();
        ((parser.ast.nodes.SigExpr) domain).setName("forged");
        if (!parser.ast.nodes.ResolvedBindingOrigins.declaration(nested).isEmpty()) {
            throw new AssertionError("nested read retained a bound from an edited outer declaration");
        }
    }

    private static void checkCallableMatrix(String declarations) throws Exception {
        String source = declarations + "\n" + """
                pred pass[x:B->B] { no none }
                run { let actual = (A + (B-B))->B | pass[actual] and actual not in B->B } for 3
                """;
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, source);
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of("pass"), module);
        visitor.visit(new ModelUnit(null, module), null);
        var pass = Canonical.prepare(visitor.getForest().get(visitor.getForestId("pass")));
        var params = pass.normalizedForms().get(0).getParams();
        if (params.size() != 1 || params.get(0).getExactAlloyType().relationArity() != 2) {
            throw new AssertionError("callable declaration must retain its binary parameter type");
        }
        if (Canonical.irTemporalFol(pass).toString().contains(" in ")) {
            throw new AssertionError("callable parameter domain became an extra predicate conjunct");
        }
        if (!satisfiable(module, module.getAllCommands().get(0))) {
            throw new AssertionError("a wider actual must satisfy the original constant predicate");
        }
    }

    private static boolean satisfiable(CompModule module, Command command) throws Exception {
        var options = new A4Options();
        options.solver = kodkod.engine.satlab.SATFactory.get("sat4j");
        return TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, module.getAllReachableSigs(),
                command, options).satisfiable();
    }

    private static void rejectForeignMultiplicity() throws Exception {
        CompModule local = CompUtil.parseEverything_fromString(A4Reporter.NOP, "sig Same {}");
        CompModule foreign = CompUtil.parseEverything_fromString(A4Reporter.NOP, "one sig Same {}");
        SigSymbol plain = SigSymbol.fromParser(local.getAllReachableUserDefinedSigs().get(0), local);
        SigSymbol singleton = SigSymbol.fromParser(foreign.getAllReachableUserDefinedSigs().get(0), foreign);
        if (plain.isParserAtMostOneSignature() || plain.isParserNonemptySignature()
                || !singleton.isParserAtMostOneSignature() || !singleton.isParserNonemptySignature()) {
            throw new AssertionError("parser declaration multiplicity");
        }
        EGraphNode.beginGraph();
        try {
            EGraphNode leaf = new EGraphNode(1, EGraphNode.Opcode.GLOBALBINDING, List.of(), false, 0, false,
                    EGraphNode.Metatype.ATOMIC);
            leaf.setSourceName(plain.getName());
            leaf.setSourceType("Signature");
            leaf.setSemanticIdentity(plain.getSemanticIdentity());
            leaf.setExactAlloyType(plain.parserExactType());
            leaf.attachParserSignatureEvidence(plain);
            try {
                leaf.attachParserSignatureEvidence(singleton);
                throw new AssertionError("foreign singleton declaration accepted");
            } catch (IllegalArgumentException expected) {
                // A matching name and shape cannot authenticate a different module.
            }
        } finally {
            EGraphNode.endGraph();
        }
    }
}
