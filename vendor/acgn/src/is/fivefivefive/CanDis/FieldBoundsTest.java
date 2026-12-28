package is.fivefivefive.CanDis;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.ast.ExprConstant;
import edu.mit.csail.sdg.ast.ExprUnary;
import edu.mit.csail.sdg.ast.Sig;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import is.fivefivefive.ACGN.alloy.FieldConfiner;
import is.fivefivefive.ACGN.alloy.FieldRelation;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.List;
import java.util.Set;
import parser.ast.nodes.ModelUnit;

/** Field registration must retain the declaration even when its bound is opaque. */
public final class FieldBoundsTest {
    private FieldBoundsTest() { }

    private static void check(boolean condition, Object detail) {
        if (!condition) throw new AssertionError(detail);
    }

    private static List<FieldRelation> symbols(MASGVisitor visitor) {
        return visitor.getUniqueNode().keys().stream().filter(FieldRelation.class::isInstance)
                .map(FieldRelation.class::cast).toList();
    }

    private static FieldRelation symbol(MASGVisitor visitor, Sig.Field field) {
        var matches = symbols(visitor).stream().filter(s -> s.resolvesTo(field)).toList();
        check(matches.size() == 1, "Missing or duplicated binding for " + field);
        return matches.get(0);
    }

    private static MASGVisitor visit(CompModule module, MASGVisitor visitor, boolean selected) {
        visitor.visit(new ModelUnit(null, module), null);
        var id = visitor.getForestId("probe");
        check((id != null) == selected, "Selection changed");
        if (selected) {
            var graph = visitor.getForest().get(id);
            check(graph != null && !graph.getVertices().isEmpty(), "Missing predicate graph");
        }
        return visitor;
    }

    private static void opaqueBounds() {
        String text = """
                let GoodCodes = { i: Int | i > 0 }
                sig Reading { label: "ready", code: GoodCodes }
                pred probe { some Reading.label and some Reading.code }
                """;
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, text);
        var other = CompUtil.parseEverything_fromString(A4Reporter.NOP, text);
        var visitors = List.of(
                visit(module, new MASGVisitor(module), true),
                visit(module, new MASGVisitor(new GlobalVariables(), module), true),
                visit(module, new MASGVisitor(new GlobalVariables(), Set.of(), module), false),
                visit(module, new MASGVisitor(new GlobalVariables(), Set.of("probe"), module), true));
        for (var visitor : visitors) {
            int count = 0;
            for (var sig : module.getAllSigs()) for (var field : sig.getFields()) {
                var sym = symbol(visitor, field);
                check(!sym.hasCurrentSignatureBounds(), "Opaque restriction became a signature");
                check(sym.getTarget().getName().equals(sym.getName().equals("label") ? "String" : "Int"),
                        sym.getTarget().getName());
                count++;
            }
            check(count == 2, count);
            for (var sig : other.getAllSigs()) for (var foreign : sig.getFields())
                check(symbols(visitor).stream().noneMatch(s -> s.resolvesTo(foreign)),
                        "Accepted a field from another parse");
        }
    }

    private static void generatedFields() {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP, """
                sig A, B {}
                sig Item { carrier: one A }
                pred probe { some Item.carrier }
                run $1 { some B } for 3
                """);
        var visitor = visit(module, new MASGVisitor(new GlobalVariables(), Set.of("probe"), module), true);
        int emptyBounds = 0;
        for (var sig : module.getAllSigs()) if (sig.isMeta != null) {
            for (var field : sig.getFields()) {
                Expr bound = field.decl().expr;
                while (bound instanceof ExprUnary u) bound = u.sub;
                if (bound instanceof ExprConstant c && c.op == ExprConstant.Op.EMPTYNESS) {
                    check(!symbol(visitor, field).hasCurrentSignatureBounds(), "Empty bound was widened");
                    emptyBounds++;
                }
            }
        }
        check(emptyBounds > 0, "Expected generated empty bounds");
    }

    private static void repeatedNames() {
        String path = Path.of("field-owners.als").toAbsolutePath().toString();
        var sources = new HashMap<String, String>();
        sources.put("leftBook", "module leftBook\nsig First { link: set First }");
        sources.put("rightBook", "module rightBook\nsig Second { link: set Second }");
        sources.put(path, """
                open leftBook
                open rightBook
                sig Local { link: set Local }
                pred probe { some First.link and some Second.link and some Local.link }
                """);
        var m = CompUtil.parseEverything_fromFile(A4Reporter.NOP, sources, path);
        var visitor = visit(m, new MASGVisitor(m), true);
        int declarations = 0;
        for (var owner : m.getAllReachableSigs()) for (var field : owner.getFields()) {
            var s = symbol(visitor, field);
            check(s.getName().equals("link") && s.getSource() == s.getTarget(), owner);
            check(s.getConfiners().contains(FieldConfiner.SET) && s.hasCurrentSignatureBounds(), field);
            declarations++;
        }
        check(declarations == 3, declarations);
        long used = visitor.getForest().get(visitor.getForestId("probe")).getVertices().stream()
                .map(node -> node.getSymbol()).filter(FieldRelation.class::isInstance).distinct().count();
        check(used == declarations, "Overloaded field references aliased");
    }

    public static void main(String[] args) {
        opaqueBounds();
        generatedFields();
        repeatedNames();
        System.out.println("FieldBoundsTest passed");
    }
}
