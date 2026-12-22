package is.fivefivefive.CanDis.augmentation.rules;

import edu.mit.csail.sdg.ast.*;
import edu.mit.csail.sdg.parser.CompModule;
import java.util.*;

/**
 * Propose other spellings of a single closed formula. This index has no
 * authority to establish equality. After rebuilding the destination AST the
 * caller must check PredicateTheorems.structural on both resolved formulas.
 */
final class IndexedAlternatives {
    private IndexedAlternatives() {}

    // A prefix traversal records every operator, child count, declaration
    // descriptor and de Bruijn index. Only resolved names become slots.
    static final class Slots {
        private final Map<String,String> types = new HashMap<>();
        private final Map<String,String> names = new LinkedHashMap<>();
        private final Map<String,String> values = new HashMap<>();
        private final Map<String,Expr> declarations = new HashMap<>();
        private final Map<Func,List<Func>> orderings = new IdentityHashMap<>();

        Slots(CompModule module) {
            for (Sig s : module.getAllReachableSigs()) {
                if (s.builtin) continue;
                put("sig:" + s.label, s.isVariable == null ? "S" : "V");
                declarations.put("sig:" + s.label, s);
                for (var f : s.getFields()) {
                    String tag = "field:" + s.label + "/" + f.label;
                    put(tag, (f.isVariable == null ? "F" : "M") + f.type().arity());
                    declarations.put(tag, f);
                }
            }
            for (var m : module.getAllReachableModules()) {
                // Connect only the exports of this exact imported instance.
                // An alias, another ordering of a different carrier, or the
                // order of predicates in the calling module cannot select one.
                if (m != module && "util/ordering".equals(m.getModuleName()) && hasOrder(m)) {
                    var siblings = m.getAllFunc().makeCopy();
                    siblings.sort(Comparator.comparing(f -> f.label));
                    for (var f : siblings) orderings.put(f, siblings);
                }
                for (Func f : m.getAllFunc()) {
                    StringBuilder type = new StringBuilder(f.isPred ? "P" : "R" + f.returnDecl.type().arity());
                    for (int i = 0; i < f.count(); i++) type.append('.').append(f.get(i).type().arity());
                    put("call:" + f.label, type.toString());
                    declarations.put("call:" + f.label, f);
                }
            }
        }

        private static boolean hasOrder(CompModule module) {
            for (var sig : module.getAllSigs()) {
                if (sig.isOne == null || sig.isVariable != null) continue;
                for (var fact : sig.getFacts())
                    if (fact.deNOP() instanceof ExprList list && list.op == ExprList.Op.TOTALORDER
                            && list.args.size() == 3) return true;
            }
            return false;
        }

        private void put(String tag, String type) {
            types.merge(tag, type, (old, other) -> ""); // Ambiguous symbol.
        }

        // Complete a substitution only along declaration edges determined by
        // an input slot. Never guess a missing name from the rest of the model.
        private void include(List<String> queue, String path, Expr symbol) {
            String tag;
            if (symbol instanceof Sig.Field f) tag = "field:" + f.sig.label + "/" + f.label;
            else if (symbol instanceof Sig s && !s.builtin) tag = "sig:" + s.label;
            else if (symbol instanceof Func f) tag = "call:" + f.label;
            else return;
            if (names.containsKey(tag) || declarations.get(tag) != symbol || types.get(tag).isEmpty()) return;
            String name = path + ":" + types.get(tag);
            names.put(tag, name);
            values.put(name, tag);
            queue.add(tag);
        }

        private void bodySymbols(List<String> queue, String path, Func function) {
            // A call supplies references from its resolved body. Its formals
            // are lexical variables and never become module-level symbols.
            new VisitQuery<Void>() {
                private int index;
                @Override public Void visit(Sig s) {
                    include(queue, path + ".ref" + index++, s);
                    return null;
                }
                @Override public Void visit(Sig.Field f) {
                    include(queue, path + ".ref" + index++, f);
                    return null;
                }
                @Override public Void visit(ExprCall call) {
                    include(queue, path + ".ref" + index++, call.fun);
                    return super.visit(call);
                }
            }.visitThis(function.getBody());
        }

        void close() {
            List<String> queue = new ArrayList<>(names.keySet());
            var expanded = Collections.newSetFromMap(new IdentityHashMap<List<Func>,Boolean>());
            for (int i = 0; i < queue.size(); i++) {
                String key = queue.get(i), path = names.get(key);
                Expr declaration = declarations.get(key);
                if (declaration instanceof Sig.Field f) {
                    include(queue, path + ".owner", f.sig);
                    if (f.decl().expr.deNOP() instanceof ExprUnary u && u.sub.deNOP() instanceof Sig target
                            && switch (u.op) { case SETOF, ONEOF, LONEOF, SOMEOF -> true; default -> false; })
                        include(queue, path + ".range", target);
                    var products = f.type().fold();
                    if (products.size() == 1) {
                        var columns = products.get(0);
                        for (int j = 1; j < columns.size(); j++)
                            include(queue, path + ".col" + j, columns.get(j));
                    }
                } else if (declaration instanceof Sig.PrimSig s) {
                    include(queue, path + ".parent", s.parent);
                } else if (declaration instanceof Sig.SubsetSig s && s.parents.size() == 1) {
                    include(queue, path + ".parent", s.parents.get(0));
                } else if (declaration instanceof Func f) {
                    bodySymbols(queue, path, f);
                    // A sibling is a proposal only. The rebuilt expression
                    // still needs the entire theorem and its own Line premise.
                    var siblings = orderings.get(f);
                    if (siblings != null && expanded.add(siblings))
                        for (int j = 0; j < siblings.size(); j++)
                            include(queue, path + ".ord" + j, siblings.get(j));
                }
            }
        }

        private boolean encode(FormulaShape shape, boolean bind, StringBuilder out) {
            String tag = shape.tag();
            if (tag.startsWith("field:") || tag.startsWith("call:")
                    || tag.startsWith("sig:") && !tag.equals("sig:univ") && !tag.equals("sig:none")) {
                if (bind && !names.containsKey(tag)) {
                    String type = types.get(tag);
                    if (type == null || type.isEmpty()) return false;
                    String name = "@" + names.size() + ":" + type;
                    names.put(tag, name);
                    values.put(name, tag);
                }
                tag = names.get(tag);
                if (tag == null) return false; // A destination cannot introduce a symbol.
            }
            if (out.length() > 0) out.append(' ');
            out.append(shape.children().size()).append(':').append(tag);
            for (var child : shape.children()) if (!encode(child, bind, out)) return false;
            return true;
        }

        String encode(FormulaShape shape, boolean bind) {
            StringBuilder out = new StringBuilder();
            return encode(shape, bind, out) ? out.toString() : null;
        }

        private FormulaShape instantiate(FormulaShape shape) {
            String tag = shape.tag();
            if (tag.startsWith("@")) tag = values.get(tag);
            if (tag == null) return null;
            if (shape.children().isEmpty()) return new FormulaShape(tag, List.of());
            var children = new ArrayList<FormulaShape>();
            for (var child : shape.children()) {
                var value = instantiate(child);
                if (value == null) return null;
                children.add(value);
            }
            return new FormulaShape(tag, List.copyOf(children));
        }
    }

    private static FormulaShape read(Iterator<String> tokens) {
        String token = tokens.next();
        int split = token.indexOf(':');
        int count = Integer.parseInt(token.substring(0, split));
        var children = new ArrayList<FormulaShape>(count);
        for (int i = 0; i < count; i++) children.add(read(tokens));
        return new FormulaShape(token.substring(split + 1), List.copyOf(children));
    }

    private static Map<String,List<FormulaShape>> index() {
        var index = new HashMap<String,List<FormulaShape>>();
        for (String row : IndexedPatterns.ROWS) {
            int split = row.indexOf('\t');
            String source = row.substring(0, split);
            var tokens = Arrays.asList(row.substring(split + 1).split(" ")).iterator();
            var destination = read(tokens);
            if (tokens.hasNext()) throw new IllegalArgumentException("Trailing template tokens");
            index.computeIfAbsent(source, key -> new ArrayList<>()).add(destination);
        }
        return Map.copyOf(index);
    }

    private static final Map<String,List<FormulaShape>> INDEX = index();

    static List<FormulaShape> candidates(CompModule module, FormulaShape input) {
        Slots slots = new Slots(module);
        String source = slots.encode(input, true);
        if (source == null) return List.of();
        var matches = INDEX.get(source);
        if (matches == null) return List.of();
        slots.close();
        return matches.stream().map(slots::instantiate).filter(Objects::nonNull).distinct().toList();
    }
}
