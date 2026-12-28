package parser.ast.nodes;

import edu.mit.csail.sdg.ast.Decl;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.ast.ExprConstant;
import edu.mit.csail.sdg.ast.ExprUnary;
import edu.mit.csail.sdg.ast.ExprBinary;
import edu.mit.csail.sdg.ast.Sig;
import edu.mit.csail.sdg.parser.CompModule;
import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import edu.mit.csail.sdg.ast.ExprVar;
import java.util.ArrayList;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import parser.util.AlloyUtil;

/** An occurrence belongs to precisely one parser-resolved declaration in this model. */
public final class ResolvedBindingOrigins {
    public static final class Slot {
        private final Decl owner;
        private final int position;
        private final ExprVar source;
        private final ExprUnary.Op multiplicity;
        private final boolean formalParameter;
        private boolean hasSourceTypeBound;
        private Slot(Decl owner, int position, ExprVar source, boolean formalParameter) {
            this.formalParameter = formalParameter;
            this.owner = owner;
            this.position = position;
            this.source = source;
            // Resolved predicate parameters can retain an undecorated domain. Alloy
            // supplies the implicit ONE only for unary domains with no multiplicity.
            this.multiplicity = effectiveMultiplicity(owner.expr);
        }
        public boolean named(String name) { return source.label.equals(name); }
        public boolean implicitOne() { return owner.expr.mult == 0 && owner.expr.type().arity() == 1; }
        public boolean authorizesOne() { return multiplicity == ExprUnary.Op.ONEOF; }
        public boolean isFormalParameter() { return formalParameter; }
        /** The quantified domain supplies a run-time upper bound for this read. */
        public boolean hasSourceTypeBound() { return hasSourceTypeBound; }
        public boolean hasCurrentSignatureDomain() {
            Expr domain = owner.expr.deNOP();
            if (domain instanceof ExprUnary unary && unary.op == domain.mult()) domain = unary.sub.deNOP();
            return !formalParameter && domain instanceof Sig;
        }
        public boolean authorizesLone() { return multiplicity == ExprUnary.Op.LONEOF; }
        public boolean authorizesSome() { return multiplicity == ExprUnary.Op.SOMEOF; }
    }

    static ExprUnary.Op effectiveMultiplicity(Expr domain) {
        return domain.mult == 0 && domain.type().arity() == 1 ? ExprUnary.Op.ONEOF : domain.mult();
    }

    /** The two consumers use both Node.children and the typed operand getters.
        Capture both views since the adapter's setters need not synchronize them. */
    private record View(Node node, Node parent, edu.mit.csail.sdg.ast.Type type,
            Object operation, int flags, List<Node> children, List<Node> operands) {
        private static View at(Node n) {
            var operands = new ArrayList<Node>();
            Object operation = null;
            int flags = 0;
            if (n instanceof RelDecl d) {
                flags = (d.isVariable() ? 1 : 0) | (d.isDisjoint() ? 2 : 0);
                if (!append(operands, d.getVariables())) return null;
                operands.add(d.getExpr());
            } else if (n instanceof BinaryExprOrFormula b) {
                operation = b instanceof BinaryExpr e ? e.getOp() : ((BinaryFormula)b).getOp();
                operands.add(b.getLeft()); operands.add(b.getRight());
            } else if (n instanceof UnaryExprOrFormula u) {
                operation = u instanceof UnaryExpr e ? e.getOp() : ((UnaryFormula)u).getOp();
                operands.add(u.getSub());
            } else if (n instanceof QtExprOrFormula q) {
                operation = q instanceof QtExpr e ? e.getOp() : ((QtFormula)q).getOp();
                if (!append(operands, q.getVarDecls())) return null;
                operands.add(q.getBody());
            } else if (n instanceof ListExprOrFormula l) {
                operation = l instanceof ListExpr e ? e.getOp() : ((ListFormula)l).getOp();
                if (!append(operands, l.getArguments())) return null;
            } else if (n instanceof Call c) {
                operation = c.getName();
                if (!append(operands, c.getArguments())) return null;
            } else if (n instanceof ITEExprOrFormula i) {
                operands.add(i.getCondition()); operands.add(i.getThenClause()); operands.add(i.getElseClause());
            } else if (n instanceof LetExpr l) {
                operands.add(l.getVar()); operands.add(l.getBound()); operands.add(l.getBody());
            } else if (n instanceof Body b) {
                operands.add(b.getBodyExpr());
            } else if (n instanceof ConstExpr c) {
                operation = c.getValue(); flags = c.isBoolean() ? 1 : 0;
            } else if (n instanceof SigExpr s) {
                operation = s.getName(); flags = s.isVariable() ? 1 : 0;
            } else if (n instanceof FieldExpr f) {
                operation = f.getName(); flags = f.isVariable() ? 1 : 0;
            } else if (n instanceof VarExpr v) {
                operation = v.getName();
            } else {
                return null;
            }
            if (n.getChildren() == null) return null;
            // The private lists admit null placeholders used by parser NOOP wrappers.
            return new View(n, n.getParent(), n instanceof ExprOrFormula e ? e.getType() : null,
                    operation, flags, new ArrayList<>(n.getChildren()), operands);
        }

        private static boolean append(List<Node> target, List<? extends Node> list) {
            if (list == null) return false;
            target.addAll(list);
            return true;
        }

        private static boolean sameNodes(List<Node> left, List<Node> right) {
            if (left.size() != right.size()) return false;
            for (int i = 0; i < left.size(); i++) if (left.get(i) != right.get(i)) return false;
            return true;
        }

        boolean intact() {
            View current = at(node);
            return current != null && current.parent == parent && current.type == type
                    && current.flags == flags && java.util.Objects.equals(current.operation, operation)
                    && sameNodes(children, current.children) && sameNodes(operands, current.operands);
        }

        void descend(java.util.ArrayDeque<Node> stack) {
            for (Node child : children) if (child != null) stack.push(child);
            for (Node child : operands) if (child != null) stack.push(child);
        }
    }

    private record Bound(RelDecl declaration, List<Slot> slots) {
    }

    private static boolean intact(Node root, Map<Node, View> originals) {
        var seen = java.util.Collections.newSetFromMap(new IdentityHashMap<Node, Boolean>());
        var stack = new java.util.ArrayDeque<Node>();
        stack.push(root);
        while (!stack.isEmpty()) {
            Node node = stack.pop();
            if (!seen.add(node)) continue;
            View snapshot = originals.get(node);
            if (snapshot == null || !snapshot.intact()) return false;
            // Traverse saved edges; altered back-edges cannot cause an unbounded walk.
            snapshot.descend(stack);
        }
        return true;
    }

    private final Map<Node, View> adapterViews = new IdentityHashMap<>();

    private void captureViews() {
        var stack = new java.util.ArrayDeque<Node>(declarations.keySet());
        stack.addAll(universeMemberships.keySet());
        while (!stack.isEmpty()) {
            Node node = stack.pop();
            if (adapterViews.containsKey(node)) continue;
            View snapshot = View.at(node);
            adapterViews.put(node, snapshot);
            if (snapshot != null) snapshot.descend(stack);
        }
    }

    private final Map<RelDecl, Decl> originals = new IdentityHashMap<>();
    private final Map<VarExpr, ExprVar> reads = new IdentityHashMap<>();
    private final Map<ExprVar, Slot> slots = new IdentityHashMap<>();
    private final Map<RelDecl, Bound> declarations = new IdentityHashMap<>();
    private final Map<Slot, java.util.Set<RelDecl>> typeBoundDeclarations = new IdentityHashMap<>();
    // Only candidates with the actual built-in univ as the right operand enter this table.
    private final Map<BinaryFormula, Expr> universeMemberships = new IdentityHashMap<>();
    private final Map<ConstExpr, ExprConstant> strings = new IdentityHashMap<>();
    private CompModule stringOwner;
    private boolean sealed;

    void capture(Object source, Node adapter) {
        if (sealed) return;
        if (source instanceof ExprConstant c && c.op == ExprConstant.Op.STRING && adapter instanceof ConstExpr leaf) {
            strings.putIfAbsent(leaf, c);
        } else if (source instanceof Decl decl && (adapter instanceof ParamDecl || adapter instanceof VarDecl)) {
            originals.putIfAbsent((RelDecl) adapter, decl);
        } else if (source instanceof ExprVar var && adapter instanceof VarExpr read) {
            reads.putIfAbsent(read, var);
        } else if (source instanceof ExprBinary binary && adapter instanceof BinaryFormula formula
                && (binary.op == ExprBinary.Op.IN || binary.op == ExprBinary.Op.NOT_IN)
                && binary.right.deNOP() == Sig.UNIV && binary.left.type().arity() == 1) {
            universeMemberships.putIfAbsent(formula, binary.left);
        }
    }

    void seal(CompModule module) {
        if (sealed) throw new IllegalStateException("Binding origins already sealed");
        var ambiguous = java.util.Collections.newSetFromMap(new IdentityHashMap<ExprVar, Boolean>());
        for (var entry : originals.entrySet()) {
            RelDecl decl = entry.getKey();
            Decl original = entry.getValue();
            List<ExprOrFormula> variables = List.copyOf(decl.getVariables());
            if (variables.size() != original.names.size()) continue;
            List<Slot> bound = new ArrayList<>();
            for (int i = 0; i < variables.size(); i++) {
                Node leaf = AlloyUtil.getFirstNonNOOPChild(variables.get(i));
                if (!(leaf instanceof VarExpr var) || !(original.names.get(i) instanceof ExprVar source)
                        || reads.get(var) != source || !source.label.equals(var.getName())) break;
                Slot slot = slots.get(source);
                if (slot == null) {
                    slot = new Slot(original, i, source, decl instanceof ParamDecl);
                    slots.put(source, slot);
                } else if (slot.owner != original || slot.position != i || slot.formalParameter != (decl instanceof ParamDecl)) {
                    ambiguous.add(source);
                }
                bound.add(slot);
            }
            if (bound.size() != variables.size()) continue;
            declarations.put(decl, new Bound(decl, List.copyOf(bound)));
        }
        ambiguous.forEach(slots::remove);
        declarations.values().removeIf(bound -> bound.slots.stream().anyMatch(slot -> slots.get(slot.source) != slot));
        for (Bound bound : declarations.values()) for (Slot slot : bound.slots) {
            typeBoundDeclarations.computeIfAbsent(slot, ignored ->
                    java.util.Collections.newSetFromMap(new IdentityHashMap<>())).add(bound.declaration);
        }
        var checkedDomains = new IdentityHashMap<Slot, Boolean>();
        for (Slot slot : slots.values()) checkDomain(slot, checkedDomains);
        if (!universeMemberships.isEmpty()) {
            // In a fixed universe even unary values carried across temporal operators remain inside it.
            boolean fixed = ExactAlloyType.fromParser(Sig.UNIV.type(), module).hasFixedModuleUniverse();
            if (!fixed) universeMemberships.values().removeIf(left -> !supportedUnary(left, module, false));
        }
        captureViews();
        if (!strings.isEmpty()) stringOwner = module;
        sealed = true;
        originals.clear();
    }

    private static boolean supportedUnary(Expr expression, CompModule module, boolean shifted) {
        Expr value = expression.deNOP();
        if (value instanceof Sig sig) {
            return !shifted || sig == Sig.NONE || ExactAlloyType.fromParser(sig.type(), module)
                    .hasStateInvariantUniverseBound();
        }
        if (value instanceof ExprUnary unary && unary.op == ExprUnary.Op.PRIME) {
            return supportedUnary(unary.sub, module, true);
        }
        if (value instanceof ExprBinary binary) {
            return switch (binary.op) {
                case PLUS -> supportedUnary(binary.left, module, shifted)
                        && supportedUnary(binary.right, module, shifted);
                case INTERSECT -> supportedUnary(binary.left, module, shifted)
                        || supportedUnary(binary.right, module, shifted);
                case MINUS -> supportedUnary(binary.left, module, shifted);
                default -> false;
            };
        }
        // A variable may have captured a prior state, and a callable may hide a prime.
        return false;
    }

    private boolean checkDomain(Slot slot, Map<Slot, Boolean> checked) {
        if (slot == null || slot.isFormalParameter() || !typeBoundDeclarations.containsKey(slot)) return false;
        Boolean prior = checked.putIfAbsent(slot, false);
        if (prior != null) return prior;
        slot.hasSourceTypeBound = supportedDomainType(slot.owner.expr, typeBoundDeclarations.get(slot), checked);
        checked.put(slot, slot.hasSourceTypeBound);
        return slot.hasSourceTypeBound;
    }

    private boolean supportedDomainType(Expr expression, java.util.Set<RelDecl> declarations, Map<Slot, Boolean> checked) {
        Expr value = expression.deNOP();
        if (value instanceof Sig || value instanceof Sig.Field
                || value instanceof edu.mit.csail.sdg.ast.ExprConstant) return true;
        if (value instanceof ExprVar var) {
            Slot dependency = slots.get(var);
            if (!checkDomain(dependency, checked)) return false;
            declarations.addAll(typeBoundDeclarations.get(dependency));
            return true;
        }
        if (value instanceof ExprUnary unary) return supportedDomainType(unary.sub, declarations, checked);
        if (value instanceof ExprBinary binary) return supportedDomainType(binary.left, declarations, checked)
                && supportedDomainType(binary.right, declarations, checked);
        if (value instanceof edu.mit.csail.sdg.ast.ExprITE ite) return supportedDomainType(ite.left, declarations, checked)
                && supportedDomainType(ite.right, declarations, checked);
        // An opaque function's declared return type permits overlapping wider results.
        return false;
    }

    /** Original decoded text, with its delimiters, or null for ordinary constants. */
    public static String originalString(ConstExpr leaf, CompModule owner) {
        var model = model(leaf);
        var source = model == null ? null : model.strings.get(leaf);
        if (source == null) {
            if (Sig.STRING.type().equals(leaf.getType())
                    || leaf.getValue() != null && leaf.getValue().contains("\"")) {
                throw new IllegalArgumentException("String literal lacks a sealed parser occurrence");
            }
            return null;
        }
        if (owner == null || owner != model.stringOwner || leaf.isBoolean()
                || !Sig.STRING.type().equals(leaf.getType()) || !source.string.equals(leaf.getValue())) {
            throw new IllegalArgumentException("String literal differs from its parsed occurrence");
        }
        return source.string;
    }

    public static boolean currentUniverseMembership(BinaryFormula formula) {
        var model = model(formula);
        return model != null && model.universeMemberships.containsKey(formula)
                && intact(formula, model.adapterViews);
    }

    private static ResolvedBindingOrigins model(Node node) {
        return node != null && node.getNodeMap() instanceof ResolvedCallOrigins map
                && map.bindings.sealed ? map.bindings : null;
    }

    public static List<Slot> declaration(RelDecl declaration) {
        var model = model(declaration);
        var bound = model == null ? null : model.declarations.get(declaration);
        if (bound == null || !intact(declaration, model.adapterViews)) return List.of();
        if (!bound.slots.isEmpty() && bound.slots.get(0).hasSourceTypeBound()) {
            // Nested domains can refer to earlier quantified declarations. Certify
            // their saved adapter views when issuing the read's upper-bound evidence.
            for (RelDecl source : model.typeBoundDeclarations.get(bound.slots.get(0))) {
                if (source != declaration && !intact(source, model.adapterViews)) return List.of();
            }
        }
        return bound.slots;
    }

    public static Slot read(VarExpr variable) {
        var model = model(variable);
        if (model == null) return null;
        ExprVar source = model.reads.get(variable);
        return source == null || !source.label.equals(variable.getName()) ? null : model.slots.get(source);
    }
}
