package parser.ast.nodes;

import edu.mit.csail.sdg.ast.Decl;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.ast.ExprBinary;
import edu.mit.csail.sdg.ast.ExprCall;
import edu.mit.csail.sdg.ast.ExprITE;
import edu.mit.csail.sdg.ast.ExprLet;
import edu.mit.csail.sdg.ast.ExprList;
import edu.mit.csail.sdg.ast.ExprUnary;
import java.util.ArrayList;
import java.util.List;
import java.util.function.Consumer;
import java.util.function.Supplier;

/** Recover sums that the pinned buildExpression strips with implicit casts.
 * Constructors register their source before setting operands. Defer attachment until
 * both operand views exist, but perform it before the binding snapshots are sealed.
 */
final class ResolvedNumericCasts {
  private final List<Runnable> pending = new ArrayList<>();

  void capture(Object source, Node parent) {
    if (source instanceof ExprBinary b && parent instanceof BinaryExprOrFormula p) {
      edge(b.left, p, p::getLeft, p::setLeft);
      edge(b.right, p, p::getRight, p::setRight);
    } else if (source instanceof ExprUnary u && parent instanceof UnaryExprOrFormula p) {
      edge(u.sub, p, p::getSub, p::setSub);
    } else if (source instanceof ExprCall c && parent instanceof Call p) {
      arguments(c.args, p, p::getArguments);
    } else if (source instanceof ExprList l && parent instanceof ListExprOrFormula p) {
      arguments(l.args, p, p::getArguments);
    } else if (source instanceof ExprLet l && parent instanceof LetExpr p) {
      edge(l.expr, p, p::getBound, p::setBound);
    } else if (source instanceof ExprITE i && parent instanceof ITEExprOrFormula p) {
      edge(i.left, p, p::getThenClause, p::setThenClause);
      edge(i.right, p, p::getElseClause, p::setElseClause);
    } else if (source instanceof Decl d && parent instanceof RelDecl p) {
      edge(d.expr, p, p::getExpr, p::setExpr);
    } else if (source instanceof Expr e && parent instanceof Body p) {
      edge(e, p, p::getBodyExpr, p::setBodyExpr);
    }
  }

  private void arguments(List<Expr> args, Node parent, Supplier<List<ExprOrFormula>> operands) {
    for (int i = 0; i < args.size(); ++i) {
      int slot = i;
      edge(args.get(i), parent, () -> operands.get().get(slot), value -> operands.get().set(slot, value));
    }
  }

  private void edge(Expr source, Node parent, Supplier<ExprOrFormula> read, Consumer<ExprOrFormula> write) {
    if (!(source.deNOP() instanceof ExprUnary outer)) return;
    boolean asRelation = outer.op == ExprUnary.Op.CAST2SIGINT;
    Expr scalarSource = asRelation ? outer.sub.deNOP() : outer;
    if (!(scalarSource instanceof ExprUnary sum) || sum.op != ExprUnary.Op.CAST2INT) return;
    // Alloy's typecheck_as_int can reconstruct an implicit sum only on an Int operand.
    if (!asRelation && (sum.sub.type().is_small_int() || sum.sub.type().is_int())) return;
    pending.add(() -> {
      ExprOrFormula operand = read.get();
      int index = parent.getChildren().indexOf(operand);
      if (index < 0 || operand.getParent() != parent)
        throw new IllegalStateException("Inconsistent parser operand for sum");
      UnaryExpr scalar = new UnaryExpr(parent, sum.type(), operand, UnaryExpr.UnaryOp.CAST2INT);
      operand.setParent(scalar);
      UnaryExpr result = scalar;
      if (asRelation) {
        result = new UnaryExpr(parent, outer.type(), scalar, UnaryExpr.UnaryOp.CAST2SIGINT);
        scalar.setParent(result);
      }
      write.accept(result);
      parent.getChildren().set(index, result);
    });
  }

  void restore() {
    pending.forEach(Runnable::run);
    pending.clear();
  }
}
