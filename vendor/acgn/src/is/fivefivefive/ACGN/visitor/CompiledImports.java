package is.fivefivefive.ACGN.visitor;

import edu.mit.csail.sdg.ast.Func;
import edu.mit.csail.sdg.parser.CompModule;
import is.fivefivefive.ACGN.alloy.AlloyLibraryCallableLedger;
import is.fivefivefive.ACGN.alloy.CallSymbol;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/** Per-visit, identity-based membership in compiled open instances. */
final class CompiledImports {
    private record Catalog(Set<Func> declarations, Map<Func, String> refinements) {
        static Catalog of(CompModule owner) {
            Set<Func> members = Collections.newSetFromMap(new IdentityHashMap<>());
            for (Func f : owner.getAllFunc()) members.add(f);
            return new Catalog(members, CallableSignatures.refinements(owner));
        }
    }

    private final Map<CompModule, Catalog> catalogs = new IdentityHashMap<>();

    private static CompModule.Open edge(CompModule owner, String alias) {
        CompModule.Open found = null;
        for (var open : owner.getOpens()) {
            if (!alias.equals(open.alias)) continue;
            if (found != null) throw wrongOwner();
            found = open;
        }
        if (found == null || found.getRealModule() == null) throw wrongOwner();
        return found;
    }

    private static IllegalStateException wrongOwner() {
        return new IllegalStateException("Imported call disagrees with its resolved module");
    }

    private static void append(StringBuilder path, String component) {
        path.append(component.length()).append(':').append(component);
    }

    /** Windows Alloy uses host separators in module filenames. Never rewrite aliases or labels. */
    static String portableModuleFileName(String fileName) {
        return fileName == null ? null : fileName.replace('\\', '/');
    }

    /** Preserve Studio's full library instance path for unique, pinned public declarations. */
    String resolve(CompModule root, String sourceName, String file, List<String> arguments,
            Func selected, CallSymbol.Kind kind) {
        String[] parts = sourceName.split("/", -1);
        if (parts.length < 2) throw wrongOwner();
        CompModule owner = root;
        StringBuilder path = new StringBuilder("@import/");
        StringBuilder library = new StringBuilder();
        String module = null;
        for (int i = 0; i < parts.length - 1; i++) {
            var open = edge(owner, parts[i]);
            module = portableModuleFileName(open.filename);
            if (i == 0 && (!file.equals(module) || !arguments.equals(open.args))) throw wrongOwner();
            library.append(module);
            if (!open.args.isEmpty()) library.append('<').append(String.join(",", open.args)).append('>');
            library.append('/');
            append(path, module);
            path.append('[');
            for (String argument : open.args) append(path, argument);
            path.append("]/");
            owner = open.getRealModule();
        }
        Catalog catalog = catalogs.computeIfAbsent(owner, Catalog::of);
        if (!catalog.declarations.contains(selected)) throw wrongOwner();
        String member = parts[parts.length - 1];
        AlloyLibraryCallableLedger.require(module, member, kind, selected.count());
        String refinement = catalog.refinements.get(selected);
        if (refinement == null) return library.append(member).toString();
        return path.append(refinement).append(member).toString();
    }
}
