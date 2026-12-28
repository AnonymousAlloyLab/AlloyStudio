package is.fivefivefive.CanDis;

import java.util.Set;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import parser.ast.nodes.ModelUnit;

/** Exercise real parser types, prepared prefixes and retained SUM declarations. */
public final class PrinterDomainsRegressionTest {
    private static final String MODEL = """
            sig A { edge: set A, triples: A -> A }
            sig B {}
            sig C {}
            sig Owner { items: set Item }
            sig Item { price: one Int }
            pred hasBoth[x: A -> C, y: B -> C] { some x and some y }
            pred twoProducts { some x: A -> C, y: B -> C | hasBoth[x,y] }
            pred mixed { some r: (A -> C) + (B -> C) |
                some (r & (A -> C)) and some (r & (B -> C)) }
            pred emptyRelation[r: A -> A] { no r }
            pred arbitrary { some r: A -> A | emptyRelation[r] }
            pred total { some r: A -> one A | emptyRelation[r] }
            pred noEdges { edge = edge - edge }
            pred noTriples { triples = none -> none -> none }
            fun step[s: set A]: A -> A { s <: edge }
            pred closure { ^(step[A]) = edge }
            pred reflexive { *(step[A]) = iden }
            pred converse { ~(step[A]) = edge }
            pred zeroCost { (sum i: Owner.items | i.price) = 0 }
            pred negativeCost { (sum i: Owner.items | i.price) < 0 }
            """;

    private static void check(boolean ok, String message) {
        if (!ok) throw new AssertionError(message);
    }

    private static Expr parse(CompModule module, String text) {
        Expr result = CompUtil.parseOneExpression_fromString(module, text);
        check(result.type().is_bool && !result.ambiguous && result.errors.isEmpty(), text);
        return result;
    }

    private static boolean possible(CompModule module, Expr condition, int width, boolean checked) {
        var options = new A4Options();
        options.noOverflow = checked;
        var command = new Command(false, 3, width, 3, null, module.getAllReachableFacts().and(condition));
        return TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, module.getAllReachableSigs(),
                command, options).satisfiable();
    }

    private static String print(CompModule module, String name) {
        var visitor = new MASGVisitor(new GlobalVariables(), Set.of(name), module);
        visitor.visit(new ModelUnit(null, module), null);
        var prepared = Canonical.prepareIndependent(visitor.getForest().get(visitor.getForestId(name)));
        return CanonicalBacktranslator.formula(prepared.normalizedForms());
    }

    private static Expr roundTrip(CompModule m, String name, String fragment) {
        String printed = print(m, name);
        check(printed.contains(fragment), name + " printed " + printed);
        Expr result = parse(m, printed);
        for (int width : new int[]{4, 6}) {
            check(!possible(m, parse(m, name).iff(result).not(), width, true), name + " changed");
        }
        return result;
    }

    // The existential queries are independently skolemizable in positive polarity.
    private static void relation(CompModule m, String name, String guard, boolean expected) {
        String printed = print(m, name);
        for (String text : new String[]{name, printed}) {
            check(possible(m, parse(m, guard).and(parse(m, text)), 4, true) == expected,
                    guard + " with " + text);
        }
    }

    public static void main(String[] args) {
        var m = CompUtil.parseEverything_fromString(A4Reporter.NOP, MODEL);
        relation(m, "arbitrary", "some A", true);
        relation(m, "total", "some A", false);
        relation(m, "total", "no A", true);
        for (String name : new String[]{"twoProducts", "mixed"}) {
            relation(m, name, "some A and some B and some C", true);
            relation(m, name, "some A and no B and some C", false);
        }
        roundTrip(m, "noEdges", "none -> none");
        roundTrip(m, "noTriples", "none -> none -> none");
        roundTrip(m, "closure", "^(step[");
        roundTrip(m, "reflexive", "*(step[");
        roundTrip(m, "converse", "~(step[");
        Expr zero = roundTrip(m, "zeroCost", "sum ");
        Expr negative = roundTrip(m, "negativeCost", "sum ");
        Expr empty = parse(m, "one Owner and some Item and no Owner.items and Item.price = 1");
        check(possible(m, empty.and(zero), 4, true), "empty domain did not sum to zero");
        Expr over = parse(m, "one Owner and #Item = 2 and Owner.items = Item and Item.price = 5");
        check(possible(m, over.and(negative), 4, false), "wrapping control did not overflow");
        check(!possible(m, over.and(negative), 4, true), "checked sum wrapped");
        check(!possible(m, over.and(negative), 6, false), "wide sum wrapped");
        System.out.println("PrinterDomainsRegressionTest passed");
    }
}
