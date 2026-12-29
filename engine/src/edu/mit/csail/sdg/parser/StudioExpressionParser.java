package edu.mit.csail.sdg.parser;

import edu.mit.csail.sdg.alloy4.Err;
import edu.mit.csail.sdg.alloy4.ErrorFatal;
import edu.mit.csail.sdg.alloy4.ErrorSyntax;
import edu.mit.csail.sdg.ast.Expr;
import java.io.IOException;
import java.util.ArrayList;
import java.util.LinkedHashMap;

/** Adapter for the package-local expression resolver in the bundled Alloy 6.2.
 * CompModule.parseOneExpressionFromString passes a null warnings list. Implicit
 * conjunctions append to that list, killing a worker on valid multi-clause bodies.
 * Keep the same expression grammar and resolve against the original signature world.
 */
public final class StudioExpressionParser {
    private StudioExpressionParser() { }

    public static Expr parse(CompModule world, String expression) throws Err {
        var sources = new LinkedHashMap<String, String>();
        sources.put("", "run {\n" + expression + "}");
        try {
            var module = CompUtil.parse(new ArrayList<>(), null, sources, null, -1, "", "", 1);
            var functions = module.getAllFunc();
            if (functions.size() != 1) throw new ErrorSyntax("Expected one Alloy expression.");
            var context = new CompModule.Context(world, new ArrayList<>());
            Expr checked = context.check(functions.get(0).getBody());
            Expr resolved = checked.resolve(checked.type(), null);
            if (!resolved.errors.isEmpty()) throw resolved.errors.pick();
            return resolved;
        } catch (Err diagnostic) {
            throw diagnostic;
        } catch (IOException | RuntimeException failure) {
            throw new ErrorFatal("Could not resolve Alloy expression.", failure);
        }
    }
}
