package parser.ast.nodes;

import edu.mit.csail.sdg.ast.ExprCall;
import edu.mit.csail.sdg.ast.ExprConstant;
import java.util.IdentityHashMap;
import java.util.Map;
import parser.etc.NodeMap;

/**
 * Receives the original Alloy ExprCall from the pinned parser adapter's Call
 * constructor. The private origin table is sealed before the parsed ModelUnit
 * is returned. Public adapter maps are editable and do not supply authority.
 */
public final class ResolvedCallOrigins extends NodeMap {
  private final Map<Call, ExprCall> originals = new IdentityHashMap<>();
  private final Map<Call, ExprOrFormula[]> arguments = new IdentityHashMap<>();
  // ConstExpr.findValue erases both Boolean constants to the same empty string.
  private final Map<ConstExpr, Boolean> booleans = new IdentityHashMap<>();
  private final ResolvedNumericCasts numericCasts = new ResolvedNumericCasts();
  private final NodeMap inherited;
  private boolean sealed;
  private final Object sessionIdentity = new Object();

  /** Retained terms compare this identity without keeping the parser tree and occurrence maps alive. */
  public static Object sessionIdentity(Node node) {
    return node.getNodeMap() instanceof ResolvedCallOrigins origins && origins.sealed
        ? origins.sessionIdentity : null;
  }
  final ResolvedBindingOrigins bindings = new ResolvedBindingOrigins();

  ResolvedCallOrigins(Node parent) {
    inherited = parent == null ? null : parent.getNodeMap();
  }

  @Override
  public void addToMap(Object source, Node adapter) {
    if (!sealed) numericCasts.capture(source, adapter);
    bindings.capture(source, adapter);
    if (!sealed && source instanceof ExprCall resolved && adapter instanceof Call call) {
      originals.putIfAbsent(call, resolved);
    }
    if (!sealed && source instanceof ExprConstant constant && adapter instanceof ConstExpr leaf
        && (constant.op == ExprConstant.Op.TRUE || constant.op == ExprConstant.Op.FALSE)) {
      booleans.putIfAbsent(leaf, constant.op == ExprConstant.Op.TRUE);
    }
    // Non-root callers with existing maps still receive every original mapping.
    // Ordinary null-parent models previously retained no public adapter map.
    if (inherited != null) inherited.addToMap(source, adapter);
    else if (adapter instanceof Call) super.addToMap(source, adapter);
  }

  @Override public Map<Object, Node> getS2D() {
    return inherited != null ? inherited.getS2D() : super.getS2D();
  }

  @Override public Map<Node, Object> getD2S() {
    return inherited != null ? inherited.getD2S() : super.getD2S();
  }

  @Override public Node findDst(Object source) {
    return inherited != null ? inherited.findDst(source) : super.findDst(source);
  }

  @Override public Object findSrc(Node node) {
    return inherited != null ? inherited.findSrc(node) : super.findSrc(node);
  }

  void seal(edu.mit.csail.sdg.parser.CompModule module) {
    numericCasts.restore();
    bindings.seal(module);
    // Call registers itself before constructing its arguments.
    for (Call call : originals.keySet()) {
      arguments.put(call, call.getArguments().toArray(ExprOrFormula[]::new));
    }
    sealed = true;
  }

  public static boolean originalBoolean(ConstExpr leaf) {
    Boolean value = leaf.getNodeMap() instanceof ResolvedCallOrigins origins && origins.sealed
        ? origins.booleans.get(leaf) : null;
    if (value == null) throw new IllegalStateException("Missing resolved Boolean constant");
    return value;
  }

  public static boolean matchesOccurrence(ModelUnit model, Call call) {
    if (!(call.getNodeMap() instanceof ResolvedCallOrigins origins) || !origins.sealed
        || origins != model.getNodeMap()) return false;
    ExprOrFormula[] issued = origins.arguments.get(call);
    var actual = call.getArguments();
    if (issued == null || actual == null || actual.size() != issued.length) return false;
    for (int i = 0; i < issued.length; i++) if (issued[i] != actual.get(i)) return false;
    return true;
  }

  public static ExprCall original(Call call) {
    return call.getNodeMap() instanceof ResolvedCallOrigins origins && origins.sealed
        ? origins.originals.get(call) : null;
  }
}
