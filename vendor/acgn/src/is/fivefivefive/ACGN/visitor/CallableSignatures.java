package is.fivefivefive.ACGN.visitor;

import edu.mit.csail.sdg.ast.Func;
import edu.mit.csail.sdg.parser.CompModule;
import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;

/** Stable refinements for collisions only. Alloy, never a type heuristic, selects the Func. */
final class CallableSignatures {
    private record Head(String label, boolean predicate, int arity) {}

    static Map<Func, String> refinements(CompModule owner) {
        Map<Head, Func> first = new HashMap<>();
        Map<Head, List<Func>> collisions = new HashMap<>();
        for (Func f : owner.getAllFunc()) {
            Head head = new Head(f.label, f.isPred, f.count());
            Func previous = first.putIfAbsent(head, f);
            if (previous != null) {
                collisions.computeIfAbsent(head, k -> new ArrayList<>(List.of(previous))).add(f);
            }
        }
        Map<Func, String> result = new IdentityHashMap<>();
        for (List<Func> bucket : collisions.values()) {
            Map<String, Integer> slots = new HashMap<>();
            for (Func f : bucket) {
                StringBuilder vector = new StringBuilder();
                for (int i = 0; i < f.count(); i++) {
                    String type = ExactAlloyType.from(f.get(i).type()).stableString();
                    vector.append(type.length()).append(':').append(type);
                }
                String holes = vector.toString();
                int slot = slots.merge(holes, 1, Integer::sum) - 1;
                result.put(f, "@typed[" + holes + "]#" + slot + "/");
            }
        }
        return result;
    }

    private CallableSignatures() {}
}
