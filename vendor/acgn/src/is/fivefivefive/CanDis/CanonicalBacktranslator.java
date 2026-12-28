package is.fivefivefive.CanDis;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.regex.Pattern;

import is.fivefivefive.ACGN.alloy.CallSymbol;
import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import is.fivefivefive.ACGN.alloy.SigSymbol;
import is.fivefivefive.ACGN.asg.Multigraph;
import is.fivefivefive.CanDis.ir.IRAgent;
import is.fivefivefive.CanDis.core.EGraphNode;
import is.fivefivefive.CanDis.core.CallMetadata;
import is.fivefivefive.CanDis.core.EGraphNode.Opcode;
import is.fivefivefive.CanDis.core.NormalForm;
import is.fivefivefive.CanDis.core.NormalForm.TemporalOp;
import is.fivefivefive.CanDis.core.QuantiVar;
import is.fivefivefive.CanDis.core.QuantiVar.Cardinality;
import is.fivefivefive.CanDis.core.QuantiVar.Quantifier;

/**
 * Backtranslates normalized canonical forms into Alloy source that can be parsed
 * and run. The output is intentionally canonical: bound variables use the
 * alpha-normalized names stored in the normal form rather than original source
 * spellings.
 */
public final class CanonicalBacktranslator {
    private static final String TRUE_FORMULA = "(none = none)";
    private static final String FALSE_FORMULA = "(none != none)";
    private static final String NAME = "[\\p{L}_][\\p{L}\\p{N}_\"]*";
    // RelationEndpointPredicate.canonicalIdentity, after direction normalization.
    private static final Pattern ENDPOINT = Pattern.compile(
            "@endpoint/.+?/alloy/signature/((?:" + NAME + "/)*" + NAME + ")/("
                    + NAME + ")/(incoming|outgoing)");

    private CanonicalBacktranslator() {
    }

    public static List<NormalForm> normalForms(Multigraph graph) {
        IRAgent agent = new IRAgent(graph);
        agent.computeNormalForm();
        return agent.normalForms();
    }

    public static String predicate(String predicateName, Multigraph graph) {
        return predicate(predicateName, normalForms(graph));
    }

    public static String predicate(String predicateName, List<NormalForm> normalForms) {
        StringBuilder source = new StringBuilder();
        source.append("pred ").append(identifier(predicateName)).append("[] {\n");
        source.append("  ").append(formula(normalForms)).append('\n');
        source.append("}\n");
        return source.toString();
    }

    public static String predicate(String predicateName, NormalForm normalForm) {
        StringBuilder source = new StringBuilder();
        source.append("pred ").append(identifier(predicateName)).append("[] {\n");
        source.append("  ").append(formula(normalForm)).append('\n');
        source.append("}\n");
        return source.toString();
    }

    public static String predicates(String baseName, List<NormalForm> normalForms) {
        StringBuilder source = new StringBuilder();
        for (int i = 0; i < normalForms.size(); i++) {
            if (i > 0) {
                source.append('\n');
            }
            source.append(predicate(baseName + "_" + i, normalForms.get(i)));
        }
        return source.toString();
    }

    public static String module(String moduleName, String prelude, String predicateName, Multigraph graph) {
        return module(moduleName, prelude, predicateName, normalForms(graph));
    }

    public static String module(String moduleName, String prelude, String predicateName, List<NormalForm> normalForms) {
        StringBuilder source = new StringBuilder();
        source.append("module ").append(identifier(moduleName)).append("\n\n");
        String bodyPrelude = stripModuleDecl(prelude);
        if (!bodyPrelude.isEmpty()) {
            source.append(bodyPrelude).append("\n\n");
        }
        source.append(predicate(predicateName, normalForms));
        source.append("\nrun ").append(identifier(predicateName)).append(" for 3\n");
        return source.toString();
    }

    public static String formula(List<NormalForm> normalForms) {
        if (normalForms == null || normalForms.isEmpty()) {
            return TRUE_FORMULA;
        }
        return formula(normalForms.get(0), Collections.emptyMap());
    }

    public static String formula(NormalForm normalForm) {
        return formula(normalForm, Collections.emptyMap());
    }

    private static String formula(NormalForm normalForm, Map<String, String> inheritedAliases) {
        if (normalForm == null) {
            return TRUE_FORMULA;
        }
        Map<String, String> aliases = aliasesWithBindings(inheritedAliases, normalForm.getMatrixQuantiVars());
        // The certificate can retain phases that the live matrix no longer uses.
        // Children supply substitutions for REF nodes, never additional conjuncts.
        EGraphNode matrix = normalForm.getMatrixEGraph();
        aliases.putAll(temporalChildrenFormula(
                normalForm.getTemporalChildren(), aliases, temporalReferences(matrix)));
        return applyQuantifiers(normalForm.getMatrixQuantiVars(), matrixFormula(matrix, aliases));
    }

    private static Map<String, String> aliasesWithBindings(Map<String, String> inherited, List<QuantiVar> bindings) {
        Map<String, String> aliases = new HashMap<>(inherited);
        if (bindings != null) {
            for (QuantiVar binding : bindings) {
                if (binding.getName() != null) {
                    for (String alias : binding.getOriginalNames()) {
                        aliases.put(alias, binding.getName());
                    }
                }
            }
        }
        return aliases;
    }

    private static Map<String, String> temporalChildrenFormula(
            List<NormalForm> children,
            Map<String, String> aliases,
            Set<String> references) {
        Map<String, String> parts = new LinkedHashMap<>();
        if (children == null) {
            return parts;
        }
        for (int i = 0; i < children.size(); i++) {
            NormalForm child = children.get(i);
            TemporalOp op = child.getTemporalOp();
            if (i + 1 < children.size() && isLeftBinaryTemporal(op)
                    && matchingRightBinaryTemporal(op) == children.get(i + 1).getTemporalOp()) {
                String key = "temporal[" + i + ":2]";
                if (references.contains(key)) {
                    parts.put(key, "(" + formula(child, aliases) + " " + binaryTemporalName(op) + " "
                            + formula(children.get(i + 1), aliases) + ")");
                }
                i++;
            } else {
                String key = "temporal[" + i + ":1]";
                if (references.contains(key)) parts.put(key, temporalFormula(child, aliases));
            }
        }
        return parts;
    }

    private static String temporalFormula(NormalForm normalForm, Map<String, String> aliases) {
        String body = formula(normalForm, aliases);
        switch (normalForm.getTemporalOp()) {
            case BEFORE:
                return "(before " + body + ")";
            case HISTORICALLY:
                return "(historically " + body + ")";
            case ONCE:
                return "(once " + body + ")";
            case ALWAYS:
                return "(always " + body + ")";
            case EVENTUALLY:
                return "(eventually " + body + ")";
            case AFTER:
                return "(after " + body + ")";
            default:
                return body;
        }
    }

    private static String applyQuantifiers(List<QuantiVar> bindings, String body) {
        if (bindings == null || bindings.isEmpty()) {
            return body;
        }
        String result = body;
        for (int i = bindings.size() - 1; i >= 0;) {
            QuantiVar current = bindings.get(i);
            int start = i;
            while (start > 0 && sameQuantifier(bindings.get(start - 1), current)) {
                start--;
            }
            result = quantify(bindings.subList(start, i + 1), result);
            i = start - 1;
        }
        return result;
    }

    private static boolean sameQuantifier(QuantiVar left, QuantiVar right) {
        if (left.getQuantifier() != right.getQuantifier()) return false;
        return switch (left.getQuantifier()) {
            case ONE, LONE, NOTONE, NOTLONE -> left.sharesParsedQuantifierWith(right)
                    || sameDeclGroup(left, right);
            default -> sameDeclGroup(left, right);
        };
    }

    private static boolean sameDeclGroup(QuantiVar left, QuantiVar right) {
        // Equal carrier types do not make two nested counts a tuple count.
        switch (left.getQuantifier()) {
            case ONE, LONE, NOTONE, NOTLONE:
                if (left.getBindingPath().isEmpty()
                        || !left.getBindingPath().equals(right.getBindingPath())) return false;
                break;
            default:
                break;
        }
        return left.getQuantifier() == right.getQuantifier()
                && left.getCardinality() == right.getCardinality()
                && left.getDisjointnessClass() == right.getDisjointnessClass()
                && safeEquals(typeName(left), typeName(right))
                && safeEquals(carrierTypeName(left), carrierTypeName(right));
    }

    private static String quantify(List<QuantiVar> bindings, String body) {
        QuantiVar first = bindings.get(0);
        List<String> declarations = new ArrayList<>();
        for (int start = 0; start < bindings.size();) {
            int end = start + 1;
            while (end < bindings.size() && sameDeclGroup(bindings.get(start), bindings.get(end))) {
                end++;
            }
            declarations.add(decl(bindings.subList(start, end)));
            start = end;
        }
        String decl = String.join(", ", declarations);
        switch (first.getQuantifier()) {
            case ALL:
                return "(all " + decl + " | " + body + ")";
            case SOME:
                return "(some " + decl + " | " + body + ")";
            case NO:
                return "(no " + decl + " | " + body + ")";
            case ONE:
                return "(one " + decl + " | " + body + ")";
            case LONE:
                return "(lone " + decl + " | " + body + ")";
            case NOTONE:
                return "(not (one " + decl + " | " + body + "))";
            case NOTLONE:
                return "(not (lone " + decl + " | " + body + "))";
            case SUM:
            case COMPREHENSION:
            default:
                return "(some " + decl + " | " + body + ")";
        }
    }

    private static String decl(List<QuantiVar> bindings) {
        QuantiVar first = bindings.get(0);
        List<String> names = new ArrayList<>();
        for (QuantiVar binding : bindings) {
            names.add(identifier(binding.getName()));
        }
        String disj = first.isDisj() && bindings.size() > 1 ? "disj " : "";
        return disj + String.join(", ", names) + ": "
                + cardinalityPrefix(first) + carrierTypeName(first);
    }

    private static String matrixFormula(EGraphNode node) {
        return matrixFormula(node, Collections.emptyMap());
    }

    private static String matrixFormula(EGraphNode node, Map<String, String> aliases) {
        if (node == null || isBareTemporalMarker(node)) {
            return TRUE_FORMULA;
        }
        if (isQuantifierNode(node)) {
            return quantifierNodeFormula(node, aliases);
        }
        switch (node.getOpcode()) {
            case VARIABLE:
                return variableName(node, aliases);
            case GLOBALBINDING:
                String name = alloyName(firstNonEmpty(node.getSourceName(), node.getSourceType()));
                var type = node.getExactAlloyType();
                if ("none".equals(name) && SigSymbol.BUILTIN_NONE_IDENTITY.equals(node.getSemanticIdentity())
                        && relationArity(type) > 1) {
                    return "(" + String.join(" -> ", Collections.nCopies(type.relationArity(), "none")) + ")";
                }
                String owner = type == null ? null : type.overloadedFieldOwner(name);
                // Resolve this leaf before a surrounding intersection can select a different overload.
                return owner == null ? name : "(let _field = (" + owner + " <: " + name + ") | _field)";
            case CONSTANT:
                return constantName(node);
            case REF:
                String temporal = aliases.get(node.getSourceName());
                if (temporal == null) {
                    throw new IllegalStateException(
                            "Unresolved temporal normal-form reference " + node.getSourceName());
                }
                return temporal;
            case TEMPORALROOT:
                return formulaFromChildren(node.getChildren(), "and", aliases);
            case NOT:
                return unaryPrefix(node, "not", aliases);
            case SOME:
                return unaryPrefix(node, "some", aliases);
            case NO:
                return unaryPrefix(node, "no", aliases);
            case LONE:
                return unaryPrefix(node, "lone", aliases);
            case ONE:
            case EXACTLY:
                return unaryPrefix(node, "one", aliases);
            case SETOF:
                return unaryPrefix(node, "set", aliases);
            case TRANSPOSE:
                return unarySymbol(node, "~", aliases);
            case RCLOSURE:
                return unarySymbol(node, "*", aliases);
            case CLOSURE:
                return unarySymbol(node, "^", aliases);
            case CARDINALITY:
                return unarySymbol(node, "#", aliases);
            case PRIME:
                return postfixSymbol(node, "'", aliases);
            case CAST2INT:
                return unaryPrefix(node, "sum", aliases);
            case CAST2SIGINT:
                return "Int[" + matrixFormula(firstChild(node), aliases) + "]";
            case AND:
                return infix(node, "and", aliases);
            case OR:
                return infix(node, "or", aliases);
            case IMPLIES:
                return infix(node, "=>", aliases);
            case IFF:
                return infix(node, "<=>", aliases);
            case EQUALS:
                return infix(node, "=", aliases);
            case NOT_EQUALS:
                return infix(node, "!=", aliases);
            case IN:
                return infix(node, "in", aliases);
            case NOT_IN:
                return negatedInfix(node, "in", aliases);
            case GT:
                return infix(node, ">", aliases);
            case GTE:
                return infix(node, ">=", aliases);
            case LT:
                return infix(node, "<", aliases);
            case LTE:
                return infix(node, "<=", aliases);
            case NOT_GT:
                return negatedInfix(node, ">", aliases);
            case NOT_GTE:
                return negatedInfix(node, ">=", aliases);
            case NOT_LT:
                return negatedInfix(node, "<", aliases);
            case NOT_LTE:
                return negatedInfix(node, "<=", aliases);
            case JOIN:
                return rightAssociativeInfix(node, ".", aliases);
            case ARROW:
            case ANY_ARROW_SOME:
            case ANY_ARROW_ONE:
            case ANY_ARROW_LONE:
            case SOME_ARROW_ANY:
            case SOME_ARROW_SOME:
            case SOME_ARROW_ONE:
            case SOME_ARROW_LONE:
            case ONE_ARROW_ANY:
            case ONE_ARROW_SOME:
            case ONE_ARROW_ONE:
            case ONE_ARROW_LONE:
            case LONE_ARROW_ANY:
            case LONE_ARROW_SOME:
            case LONE_ARROW_ONE:
            case LONE_ARROW_LONE:
            case ISSEQ_ARROW_LONE:
                return arrowFormula(node, aliases);
            case DOMAIN:
                return infix(node, "<:", aliases);
            case RANGE:
                return infix(node, ":>", aliases);
            case INTERSECT:
                return infix(node, "&", aliases);
            case PLUS:
                return infix(node, "+", aliases);
            case IPLUS:
                return infix(node, "fun/add", aliases);
            case PLUSPLUS:
                return infix(node, "++", aliases);
            case MINUS:
                return infix(node, "-", aliases);
            case IMINUS:
                return infix(node, "fun/sub", aliases);
            case MUL:
                return infix(node, "*", aliases);
            case DIV:
                return infix(node, "/", aliases);
            case REM:
                return infix(node, "%", aliases);
            case SHL:
                return infix(node, "<<", aliases);
            case SHA:
                return infix(node, ">>>", aliases);
            case SHR:
                return infix(node, ">>", aliases);
            case PREDICATE:
            case FUNCTION:
                return formulaFromChildren(node.getChildren(), "and", aliases);
            case CALL:
                return callFormula(node, aliases);
            case ITE:
                return iteFormula(node, aliases);
            case DISJOINT:
                return "disj[" + formulaFromChildren(
                        node.getChildren(), ",", aliases) + "]";
            case LIST:
            case DISJOINT_LIST:
            case TOTALORDER_LIST:
                return formulaFromChildren(node.getChildren(), ",", aliases);
            case BEFORE:
            case HISTORICALLY:
            case ONCE:
            case ALWAYS:
            case EVENTUALLY:
            case AFTER:
            case UNTIL:
            case RELEASES:
            case SINCE:
            case TRIGGERED:
                return temporalOpcodeFormula(node, aliases);
            default:
                return callFormula(node, aliases);
        }
    }

    private static String variableName(EGraphNode node, Map<String, String> aliases) {
        String source = firstNonEmpty(node.getSourceName(), node.getAlphaName());
        String alpha = node.getAlphaName();
        if (source != null && aliases.containsKey(source)
                && (alpha == null || alpha.equals(source))) {
            return identifier(aliases.get(source));
        }
        return identifier(firstNonEmpty(alpha, source));
    }

    private static String temporalOpcodeFormula(EGraphNode node, Map<String, String> aliases) {
        if (node.getChildren().isEmpty()) {
            return TRUE_FORMULA;
        }
        switch (node.getOpcode()) {
            case BEFORE:
            case HISTORICALLY:
            case ONCE:
            case ALWAYS:
            case EVENTUALLY:
            case AFTER:
                return "(" + node.getOpcode().name().toLowerCase(Locale.ROOT) + " "
                        + matrixFormula(node.getChildren().get(0), aliases) + ")";
            case UNTIL:
                return infix(node, "until", aliases);
            case RELEASES:
                return infix(node, "releases", aliases);
            case SINCE:
                return infix(node, "since", aliases);
            case TRIGGERED:
                return infix(node, "triggered", aliases);
            default:
                return TRUE_FORMULA;
        }
    }

    private static String infix(EGraphNode node, String operator) {
        return infix(node, operator, Collections.emptyMap());
    }

    private static String infix(EGraphNode node, String operator, Map<String, String> aliases) {
        List<String> parts = childFormulaParts(node, aliases);
        if (parts.isEmpty()) {
            return TRUE_FORMULA;
        }
        if (parts.size() == 1) {
            return parts.get(0);
        }
        return parenthesizedJoin(parts, operator);
    }

    private static String rightAssociativeInfix(EGraphNode node, String operator, Map<String, String> aliases) {
        List<String> parts = childFormulaParts(node, aliases);
        if (parts.isEmpty()) {
            return TRUE_FORMULA;
        }
        String result = parts.get(parts.size() - 1);
        // Alloy reads x.f[y] as f[x,y]. Only the initial right operand is
        // exposed here, since each subsequent join is already grouped.
        if (parts.size() > 1) result = protectApplication(result);
        for (int i = parts.size() - 2; i >= 0; i--) {
            result = "(" + parts.get(i) + " " + operator + " " + result + ")";
        }
        return result;
    }

    private static String negatedInfix(EGraphNode node, String operator, Map<String, String> aliases) {
        return "(not " + infix(node, operator, aliases) + ")";
    }

    private static String unaryPrefix(EGraphNode node, String operator) {
        return unaryPrefix(node, operator, Collections.emptyMap());
    }

    private static String unaryPrefix(EGraphNode node, String operator, Map<String, String> aliases) {
        EGraphNode child = firstChild(node);
        return child == null ? TRUE_FORMULA : "(" + operator + " " + matrixFormula(child, aliases) + ")";
    }

    private static String unarySymbol(EGraphNode node, String operator) {
        return unarySymbol(node, operator, Collections.emptyMap());
    }

    private static String unarySymbol(EGraphNode node, String operator, Map<String, String> aliases) {
        EGraphNode child = firstChild(node);
        return child == null ? "none" : "(" + operator + protectApplication(matrixFormula(child, aliases)) + ")";
    }

    private static String protectApplication(String operand) {
        return operand.stripTrailing().endsWith("]") ? "(" + operand + ")" : operand;
    }

    private static String postfixSymbol(EGraphNode node, String operator) {
        return postfixSymbol(node, operator, Collections.emptyMap());
    }

    private static String postfixSymbol(EGraphNode node, String operator, Map<String, String> aliases) {
        EGraphNode child = firstChild(node);
        return child == null ? "none" : "(" + matrixFormula(child, aliases) + operator + ")";
    }

    private static String iteFormula(EGraphNode node, Map<String, String> aliases) {
        List<EGraphNode> children = node.getChildren();
        if (children.size() != 3) {
            return callFormula(node, aliases);
        }
        return "(" + matrixFormula(children.get(0), aliases) + " => " + matrixFormula(children.get(1), aliases)
                + " else " + matrixFormula(children.get(2), aliases) + ")";
    }

    private static String callFormula(EGraphNode node, Map<String, String> aliases) {
        String name;
        if (node.getOpcode() == Opcode.CALL) {
            var call = CallMetadata.require(node);
            if (call.identity().startsWith("@endpoint/")) {
                return endpointFormula(call, node, aliases);
            }
            name = alloyName(call.sourceName());
            // The implicit sequence module can acquire a compiler path such
            // as outer/seq/elems. Alloy cannot lex seq after a slash.
            if (call.authority() == CallSymbol.ArityAuthority.TYPECHECKED_IMPORT
                    && name.contains("/seq/")) {
                name = name.substring(name.lastIndexOf('/') + 1);
            }
        } else {
            name = alloyName(firstNonEmpty(node.getSourceName(), node.getAlphaName(),
                    node.getOpcode().name().toLowerCase(Locale.ROOT)));
        }
        List<String> parts = childFormulaParts(node, aliases);
        if (parts.isEmpty()) {
            return name;
        }
        return name + "[" + String.join(", ", parts) + "]";
    }

    private static String endpointFormula(CallMetadata.Validated call, EGraphNode node,
            Map<String, String> aliases) {
        var match = ENDPOINT.matcher(call.identity());
        if (call.arity() != 1 || !"call/formula".equals(call.kind())
                || call.authority() != CallSymbol.ArityAuthority.DECLARATION
                || !call.identity().equals(call.sourceName()) || !match.matches()) {
            throw new IllegalStateException("Invalid normalized endpoint call: " + call.identity());
        }
        String carrier = match.group(1);
        if (!carrier.contains("/")) carrier = "this/" + carrier;
        String field = match.group(2);
        String argument = "(" + matrixFormula(firstChild(node), aliases) + ")";
        String witness = "_edge";
        while (argument.contains(witness) || call.identity().contains(witness)) {
            witness += "_";
        }
        // Keep one common witness for the entire argument. @ bypasses a
        // shadowing local name when resolving the original field.
        String tuple = match.group(3).equals("incoming")
                ? witness + " -> " + argument : argument + " -> " + witness;
        return "(some " + witness + ": " + carrier + " | (" + tuple + ") in ("
                + carrier + " <: @" + field + "))";
    }

    private static String arrowFormula(EGraphNode node, Map<String, String> aliases) {
        if (node.getOpcode() == Opcode.ISSEQ_ARROW_LONE) {
            // Alloy supplies the sequence index domain implicitly.
            return "(seq " + matrixFormula(node.getChildren().get(1), aliases) + ")";
        }
        String operator = switch (node.getOpcode()) {
            case ARROW -> "->";
            case ANY_ARROW_SOME -> "-> some";
            case ANY_ARROW_ONE -> "-> one";
            case ANY_ARROW_LONE -> "-> lone";
            case SOME_ARROW_ANY -> "some ->";
            case SOME_ARROW_SOME -> "some -> some";
            case SOME_ARROW_ONE -> "some -> one";
            case SOME_ARROW_LONE -> "some -> lone";
            case ONE_ARROW_ANY -> "one ->";
            case ONE_ARROW_SOME -> "one -> some";
            case ONE_ARROW_ONE -> "one -> one";
            case ONE_ARROW_LONE -> "one -> lone";
            case LONE_ARROW_ANY -> "lone ->";
            case LONE_ARROW_SOME -> "lone -> some";
            case LONE_ARROW_ONE -> "lone -> one";
            case LONE_ARROW_LONE -> "lone -> lone";
            default -> throw new IllegalArgumentException("Expected a product");
        };
        return infix(node, operator, aliases);
    }

    private static String quantifierNodeFormula(EGraphNode node, Map<String, String> inheritedAliases) {
        Map<String, String> aliases = new HashMap<>(inheritedAliases);
        List<String> declarations = new ArrayList<>();
        List<String> bodies = new ArrayList<>();
        for (EGraphNode child : node.getChildren()) {
            if (isRelDecl(child.getOpcode())) {
                String declaration = relDeclFormula(child, aliases);
                if (!declaration.isEmpty()) {
                    declarations.add(declaration);
                }
            } else {
                String body = node.getOpcode() == Opcode.SUM && child.getOpcode() == Opcode.AND
                        ? guardedSummand(node, child, aliases) : matrixFormula(child, aliases);
                if (!isTrue(body)) {
                    bodies.add(body);
                }
            }
        }
        if (declarations.isEmpty()) {
            return formulaFromChildren(node.getChildren(), "and", aliases);
        }
        String body = bodies.isEmpty() ? TRUE_FORMULA : parenthesizedJoin(bodies, "and");
        if (node.getOpcode() == Opcode.COMPREHENSION) {
            return "{" + String.join(", ", declarations) + " | " + body + "}";
        }
        return "(" + quantifierKeyword(node.getOpcode()) + " "
                + String.join(", ", declarations) + " | " + body + ")";
    }

    // Local SUM retains the source domains. Remove only repeated membership tests
    // already enforced by those same singleton declarations, preserving the integer term.
    private static String guardedSummand(EGraphNode sum, EGraphNode body, Map<String, String> aliases) {
        Map<String, String> domains = new HashMap<>();
        for (EGraphNode declaration : sum.getChildren()) {
            if (!isRelDecl(declaration.getOpcode())) continue;
            List<EGraphNode> parts = declaration.getChildren();
            if (parts.isEmpty() || parts.get(0).getOpcode() != Opcode.ONE
                    || parts.get(0).getChildren().size() != 1) continue;
            String domain = matrixFormula(firstChild(parts.get(0)), aliases);
            for (int i = 1; i < parts.size(); i++) {
                domains.put(variableName(parts.get(i), aliases), domain);
            }
        }
        EGraphNode value = null;
        for (EGraphNode part : body.getChildren()) {
            var type = part.getExactAlloyType();
            if (type != null && type.kind() == ExactAlloyType.Kind.INT && value == null) {
                value = part;
                continue;
            }
            List<EGraphNode> args = part.getChildren();
            if (part.getOpcode() != Opcode.IN || args.size() != 2 || args.get(0).getOpcode() != Opcode.VARIABLE
                    || !matrixFormula(args.get(1), aliases).equals(domains.get(variableName(args.get(0), aliases)))) {
                throw new IllegalStateException("Unexpected conjunct in numeric sum");
            }
        }
        if (value == null) throw new IllegalStateException("Missing integer summand");
        return matrixFormula(value, aliases);
    }

    private static String relDeclFormula(EGraphNode relDecl, Map<String, String> aliases) {
        List<EGraphNode> children = relDecl.getChildren();
        if (children.isEmpty()) {
            return "";
        }
        String type = matrixFormula(children.get(0), aliases);
        List<String> variables = new ArrayList<>();
        for (int i = 1; i < children.size(); i++) {
            EGraphNode variable = children.get(i);
            String name = variableName(variable, aliases);
            variables.add(name);
            if (variable.getSourceName() != null) {
                aliases.put(variable.getSourceName(), name);
            }
        }
        if (variables.isEmpty()) {
            return "";
        }
        String disj = isDisjRelDecl(relDecl.getOpcode()) && variables.size() > 1 ? "disj " : "";
        return disj + String.join(", ", variables) + ": " + type;
    }

    private static String quantifierKeyword(Opcode opcode) {
        switch (opcode) {
            case FORALL:
                return "all";
            case NO:
                return "no";
            case ONE:
                return "one";
            case LONE:
                return "lone";
            case SUM:
                return "sum";
            case EXISTS:
            default:
                return "some";
        }
    }

    private static String formulaFromChildren(List<EGraphNode> children, String operator) {
        return formulaFromChildren(children, operator, Collections.emptyMap());
    }

    private static String formulaFromChildren(List<EGraphNode> children, String operator, Map<String, String> aliases) {
        List<String> parts = new ArrayList<>();
        for (EGraphNode child : children) {
            String formula = matrixFormula(child, aliases);
            if (!isTrue(formula)) {
                parts.add(formula);
            }
        }
        if (parts.isEmpty()) {
            return TRUE_FORMULA;
        }
        if (",".equals(operator)) {
            return String.join(", ", parts);
        }
        return parenthesizedJoin(parts, operator);
    }

    private static List<String> childFormulaParts(EGraphNode node) {
        return childFormulaParts(node, Collections.emptyMap());
    }

    private static List<String> childFormulaParts(EGraphNode node, Map<String, String> aliases) {
        List<String> parts = new ArrayList<>();
        for (EGraphNode child : node.getChildren()) {
            if (isBareTemporalMarker(child)) {
                continue;
            }
            String formula = matrixFormula(child, aliases);
            if (node.getOpcode() != Opcode.AND || !isTrue(formula)) {
                parts.add(formula);
            }
        }
        return parts;
    }

    private static EGraphNode firstChild(EGraphNode node) {
        return node.getChildren().isEmpty() ? null : node.getChildren().get(0);
    }

    private static boolean isBareTemporalMarker(EGraphNode node) {
        if (node == null || !node.getChildren().isEmpty()) {
            return false;
        }
        switch (node.getOpcode()) {
            case BEFORE:
            case HISTORICALLY:
            case ONCE:
            case ALWAYS:
            case EVENTUALLY:
            case AFTER:
            case UNTIL:
            case RELEASES:
            case SINCE:
            case TRIGGERED:
                return true;
            default:
                return false;
        }
    }

    private static Set<String> temporalReferences(EGraphNode root) {
        Set<String> references = new LinkedHashSet<>();
        collectTemporalReferences(root, references);
        return references;
    }

    private static void collectTemporalReferences(EGraphNode node, Set<String> references) {
        if (node == null) {
            return;
        }
        if (node.getOpcode() == Opcode.REF && node.getSourceName() != null) {
            references.add(node.getSourceName());
        }
        for (EGraphNode child : node.getChildren()) {
            collectTemporalReferences(child, references);
        }
    }

    private static boolean isQuantifierNode(EGraphNode node) {
        switch (node.getOpcode()) {
            case FORALL:
            case EXISTS:
            case NO:
            case LONE:
            case ONE:
            case SUM:
            case COMPREHENSION:
                for (EGraphNode child : node.getChildren()) {
                    if (isRelDecl(child.getOpcode())) {
                        return true;
                    }
                }
                return false;
            default:
                return false;
        }
    }

    private static boolean isRelDecl(Opcode opcode) {
        return opcode == Opcode.DISJ || opcode == Opcode.VAR || opcode == Opcode.DISJVAR
                || opcode == Opcode.GENERICRELDECL;
    }

    private static boolean isDisjRelDecl(Opcode opcode) {
        return opcode == Opcode.DISJ || opcode == Opcode.DISJVAR;
    }

    private static boolean isLeftBinaryTemporal(TemporalOp op) {
        return op == TemporalOp.UNTILL || op == TemporalOp.RELEASESL
                || op == TemporalOp.SINCEL || op == TemporalOp.TRIGGEREDL;
    }

    private static TemporalOp matchingRightBinaryTemporal(TemporalOp op) {
        switch (op) {
            case UNTILL:
                return TemporalOp.UNTILR;
            case RELEASESL:
                return TemporalOp.RELEASESR;
            case SINCEL:
                return TemporalOp.SINCER;
            case TRIGGEREDL:
                return TemporalOp.TRIGGEREDR;
            default:
                return null;
        }
    }

    private static String binaryTemporalName(TemporalOp op) {
        switch (op) {
            case UNTILL:
                return "until";
            case RELEASESL:
                return "releases";
            case SINCEL:
                return "since";
            case TRIGGEREDL:
                return "triggered";
            default:
                return "until";
        }
    }

    private static String parenthesizedJoin(List<String> parts, String operator) {
        if (parts.size() == 1) {
            return parts.get(0);
        }
        return "(" + String.join(" " + operator + " ", parts) + ")";
    }

    private static String cardinalityPrefix(QuantiVar binding) {
        switch (binding.getCardinality()) {
            case SOME:
                return "some ";
            case ONE:
                return "one ";
            case LONE:
                return "lone ";
            case EXACTLY:
                return "one ";
            case SET:
                // Bare unary declarations imply ONE. Higher arities already range over relations.
                var type = binding.getExactAlloyType();
                return relationArity(type) == 1 || type != null && type.kind() == ExactAlloyType.Kind.INT
                        ? "set " : "";
            default:
                return "";
        }
    }

    private static String typeName(QuantiVar qv) {
        String type = qv.getTypeName();
        return type == null || type.isEmpty() ? "univ" : type;
    }

    private static String carrierTypeName(QuantiVar qv) {
        var exact = qv.getExactAlloyType();
        if (qv.getCardinality() == Cardinality.SET && relationArity(exact) > 1
                && exact.hasParserAuthenticatedAncestry() && !exact.alternatives().isEmpty()) {
            // The primitive display name may be only the last column. Use all the
            // columns both for grouping and printing. The original guard stays in the matrix.
            List<String> products = new ArrayList<>();
            for (List<String> columns : exact.alternatives()) {
                products.add("(" + String.join(" -> ", columns) + ")");
            }
            return parenthesizedJoin(products, "+");
        }
        String type = qv.getCarrierTypeName();
        return alloyName(type == null || type.isEmpty() ? typeName(qv) : type);
    }

    private static int relationArity(ExactAlloyType type) {
        if (type == null) return 0;
        return switch (type.kind()) {
            case RELATION, EMPTY_RELATION -> type.relationArity();
            default -> 0;
        };
    }

    private static String constantName(EGraphNode node) {
        String name = firstNonEmpty(node.getSourceName(), node.getSourceType(), "true");
        if ("True".equalsIgnoreCase(name)) {
            return TRUE_FORMULA;
        }
        if ("False".equalsIgnoreCase(name)) {
            return FALSE_FORMULA;
        }
        return alloyName(name);
    }

    private static String alloyName(String name) {
        if (name == null || name.isEmpty() || "<unknown>".equals(name)) {
            return "univ";
        }
        String trimmed = unwrapParens(name.trim());
        if (trimmed.matches("[A-Za-z_][A-Za-z0-9_]*")) {
            return trimmed;
        }
        return trimmed;
    }

    private static String identifier(String value) {
        if (value == null || value.isEmpty()) {
            return "_canonical";
        }
        String sanitized = value.replaceAll("[^A-Za-z0-9_]", "_");
        if (sanitized.isEmpty() || !Character.isJavaIdentifierStart(sanitized.charAt(0))) {
            sanitized = "_" + sanitized;
        }
        return sanitized;
    }

    private static String unwrapParens(String value) {
        String result = value;
        while (result.length() >= 2 && result.charAt(0) == '(' && result.charAt(result.length() - 1) == ')') {
            result = result.substring(1, result.length() - 1).trim();
        }
        return result;
    }

    private static String stripModuleDecl(String prelude) {
        if (prelude == null) {
            return "";
        }
        String trimmed = prelude.trim();
        if (!trimmed.startsWith("module ")) {
            return trimmed;
        }
        int newline = trimmed.indexOf('\n');
        return newline < 0 ? "" : trimmed.substring(newline + 1).trim();
    }

    private static boolean isTrue(String formula) {
        return formula == null || formula.isEmpty() || "true".equals(formula) || TRUE_FORMULA.equals(formula);
    }

    private static String firstNonEmpty(String... values) {
        for (String value : values) {
            if (value != null && !value.isEmpty()) {
                return value;
            }
        }
        return null;
    }

    private static boolean safeEquals(String left, String right) {
        return left == null ? right == null : left.equals(right);
    }
}
