package is.fivefivefive.CanDis.adapter;

import parser.ast.nodes.ResolvedBindingOrigins;
import parser.ast.nodes.ResolvedCallOrigins;

import java.util.ArrayList;
import java.util.List;

import is.fivefivefive.CanDis.core.egraph.AlloyTerm;
import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import parser.ast.nodes.BinaryExpr;
import parser.ast.nodes.BinaryFormula;
import parser.ast.nodes.Call;
import parser.ast.nodes.ConstExpr;
import parser.ast.nodes.FieldExpr;
import parser.ast.nodes.ITEExpr;
import parser.ast.nodes.ITEFormula;
import parser.ast.nodes.ListExpr;
import parser.ast.nodes.ListFormula;
import parser.ast.nodes.Node;
import parser.ast.nodes.ParamDecl;
import parser.ast.nodes.Predicate;
import parser.ast.nodes.QtExpr;
import parser.ast.nodes.QtFormula;
import parser.ast.nodes.RelDecl;
import parser.ast.nodes.SigExpr;
import parser.ast.nodes.UnaryExpr;
import parser.ast.nodes.UnaryFormula;
import parser.ast.nodes.VarExpr;
import parser.util.AlloyUtil;

/** Converts parser AST nodes into the parser-independent e-graph term model. */
public final class AlloyAstTermAdapter {
    public static final class ParsedDeclaration {
        private final String head;
        private final List<AlloyTerm> children;
        private final List<ResolvedBindingOrigins.Slot> slots;
        private ParsedDeclaration(RelDecl original, List<AlloyTerm> children) {
            this.head = "DECL/" + original.getClass().getSimpleName()
                    + "/disj=" + original.isDisjoint() + "/var=" + original.isVariable();
            this.children = List.copyOf(children);
            this.slots = ResolvedBindingOrigins.declaration(original);
        }
        public String head() { return head; }
        public List<AlloyTerm> children() { return children; }
        public List<ResolvedBindingOrigins.Slot> slots() { return slots; }
    }

    /** Binds a conversion root or an admitted membership to its source parser session. */
    public static final class ParsedTerm {
        private final AlloyTerm term;
        private final Object session;
        private final boolean currentMembership;

        private ParsedTerm(AlloyTerm term, Node source, boolean currentMembership) {
            this.term = term;
            this.session = ResolvedCallOrigins.sessionIdentity(source);
            this.currentMembership = currentMembership;
        }

        public AlloyTerm term() { return term; }
        public Object session() { return session; }
        public boolean currentMembership() { return currentMembership; }
    }

    private AlloyAstTermAdapter() {
    }

    public static AlloyTerm fromPredicate(Predicate predicate) {
        return fromPredicate(predicate, false);
    }

    public static AlloyTerm fromPredicate(Predicate predicate, boolean typedSlots) {
        List<AlloyTerm> children = new ArrayList<>();
        if (predicate != null) {
            List<ParamDecl> parameters = predicate.getParamList();
            if (parameters != null) {
                for (ParamDecl parameter : parameters) {
                    children.add(convert(parameter, typedSlots));
                }
            }
            if (predicate.getBody() != null) {
                children.add(convert(predicate.getBody(), typedSlots));
            }
        }
        AlloyTerm term = AlloyTerm.node("PREDICATE", children);
        return predicate == null ? term : AlloyTerm.parsed(new ParsedTerm(term, predicate, false));
    }

    public static AlloyTerm fromAst(Node node) {
        return fromAst(node, false);
    }

    public static AlloyTerm fromAst(Node node, boolean typedSlots) {
        AlloyTerm term = convert(node, typedSlots);
        return node == null ? term : AlloyTerm.parsed(new ParsedTerm(term, node, false));
    }

    private static AlloyTerm convert(Node node, boolean typedSlots) {
        node = AlloyUtil.unwrapAst(node);
        if (node == null) {
            return AlloyTerm.atom("NULL", "");
        }
        if (node instanceof RelDecl) {
            RelDecl declaration = (RelDecl) node;
            List<AlloyTerm> children = new ArrayList<>();
            if (declaration.getVariables() != null) {
                for (Node variable : declaration.getVariables()) {
                    children.add(convert(variable, typedSlots));
                }
            }
            if (declaration.getExpr() != null) {
                children.add(convert(declaration.getExpr(), typedSlots));
            }
            return AlloyTerm.parsedDeclaration(new ParsedDeclaration(declaration, children));
        }
        List<AlloyTerm> children = new ArrayList<>();
        List<Node> astChildren = node.getChildren();
        if (astChildren != null) {
            for (Node child : astChildren) {
                if (child != null) {
                    children.add(convert(child, typedSlots));
                }
            }
        }
        if (node instanceof VarExpr) {
            VarExpr variable = (VarExpr) node;
            if (typedSlots) {
                ExactAlloyType type = ExactAlloyType.from(variable.getType());
                if (type.kind() == ExactAlloyType.Kind.UNKNOWN) {
                    throw new IllegalArgumentException("Missing exact slot type: " + variable.getName());
                }
                return AlloyTerm.parsedVariable(variable, type.toString());
            }
            return AlloyTerm.parsedVariable(variable, "");
        }
        if (node instanceof SigExpr) {
            String name = ((SigExpr) node).getName();
            if ("none".equals(name) || "univ".equals(name)) {
                return AlloyTerm.atom("CONST", name);
            }
            return AlloyTerm.atom("SIG", name);
        }
        if (node instanceof FieldExpr) {
            return AlloyTerm.atom("FIELD", ((FieldExpr) node).getName());
        }
        if (node instanceof ConstExpr) {
            return AlloyTerm.atom("CONST", ((ConstExpr) node).getValue());
        }
        if (node instanceof BinaryFormula) {
            BinaryFormula formula = (BinaryFormula) node;
            String head = "BF/" + enumName(formula.getOp());
            if (ResolvedBindingOrigins.currentUniverseMembership(formula)) {
                return AlloyTerm.parsed(new ParsedTerm(AlloyTerm.node(head, children), formula, true));
            }
            return AlloyTerm.node(head, children);
        }
        if (node instanceof BinaryExpr) {
            return AlloyTerm.node("BE/" + enumName(((BinaryExpr) node).getOp()), children);
        }
        if (node instanceof UnaryFormula) {
            return AlloyTerm.node("UF/" + enumName(((UnaryFormula) node).getOp()), children);
        }
        if (node instanceof UnaryExpr) {
            return AlloyTerm.node("UE/" + enumName(((UnaryExpr) node).getOp()), children);
        }
        if (node instanceof QtFormula) {
            return AlloyTerm.node("QF/" + enumName(((QtFormula) node).getOp()), children);
        }
        if (node instanceof QtExpr) {
            return AlloyTerm.node("QE/" + enumName(((QtExpr) node).getOp()), children);
        }
        if (node instanceof ListFormula) {
            return AlloyTerm.node("LF/" + enumName(((ListFormula) node).getOp()), children);
        }
        if (node instanceof ListExpr) {
            return AlloyTerm.node("LE/" + enumName(((ListExpr) node).getOp()), children);
        }
        if (node instanceof Call) {
            return AlloyTerm.of("CALL/" + node.getClass().getSimpleName(),
                    ((Call) node).getName(), children);
        }
        if (node instanceof ITEFormula) {
            return AlloyTerm.node("ITE/FORMULA", children);
        }
        if (node instanceof ITEExpr) {
            return AlloyTerm.node("ITE/EXPR", children);
        }
        return AlloyTerm.node(node.getClass().getSimpleName(), children);
    }

    private static String enumName(Enum<?> value) {
        return value == null ? "NULL" : value.name();
    }
}
