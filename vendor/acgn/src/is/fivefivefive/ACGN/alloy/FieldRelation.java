package is.fivefivefive.ACGN.alloy;

import java.util.Set;
import edu.mit.csail.sdg.ast.Sig;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.ast.ExprUnary;
import edu.mit.csail.sdg.ast.ExprBinary;

public class FieldRelation extends RelationSet {
    private final Sig.Field parserField;
    private Set<FieldConfiner> confiners; // one, lone, some, ...
    public FieldRelation(String n, SigSymbol s, SetSymbol t, Set<FieldConfiner> conf) {
        this(n, s, t, conf, null);
    }
    private FieldRelation(String name, SigSymbol source, SetSymbol target,
            Set<FieldConfiner> confiners, Sig.Field parserField) {
        super(name, source, target);
        this.confiners = confiners;
        this.parserField = parserField;
    }
    public static FieldRelation fromParser(Sig.Field field, SigSymbol source, SetSymbol target,
            Set<FieldConfiner> confiners) {
        return new FieldRelation(field.label.substring(field.label.lastIndexOf('/') + 1),
                source, target, confiners, field);
    }
    public final boolean resolvesTo(Sig.Field declaration) {
        return parserField != null && parserField == declaration;
    }
    /** The declaration bounds each field tuple with signatures at this state.
     * An opaque expression or a primed bound cannot supply current membership. */
    public final boolean hasCurrentSignatureBounds() {
        return parserField != null && hasCurrentSignatureBounds(parserField.decl().expr);
    }

    private static boolean hasCurrentSignatureBounds(Expr bound) {
        if (bound instanceof Sig) return true;
        if (bound instanceof ExprUnary u) {
            return switch (u.op) {
                case NOOP, SETOF, SOMEOF, LONEOF, ONEOF, EXACTLYOF -> hasCurrentSignatureBounds(u.sub);
                default -> false;
            };
        }
        return bound instanceof ExprBinary b && (b.op.isArrow || b.op == ExprBinary.Op.PLUS
                || b.op == ExprBinary.Op.INTERSECT || b.op == ExprBinary.Op.MINUS)
                && hasCurrentSignatureBounds(b.left) && hasCurrentSignatureBounds(b.right);
    }
    public Set<FieldConfiner> getConfiners() {
        return confiners;
    }
    @Override
    public String getType() {
        return "FieldRelation :" + confiners.toString();
    }
    @Override
    public int getMaxDownlinks() {
        return 0; // FieldRelation has at most one downlink
    }
    public void setMaxDownlinks(int maxDownlinks) {
        // FieldRelation does not have downlinks, so this method does nothing
    }
}
