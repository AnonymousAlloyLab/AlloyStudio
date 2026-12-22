package is.fivefivefive.CanDis.core;

import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.parser.CompUtil;
import is.fivefivefive.ACGN.alloy.ExactAlloyType;
import is.fivefivefive.ACGN.util.GlobalVariables;
import is.fivefivefive.ACGN.visitor.MASGVisitor;
import is.fivefivefive.CanDis.ir.IRAgent;
import parser.ast.nodes.ModelUnit;

/** A parser-issued read cannot authenticate a renamed or retyped variable. */
public final class RexGenBindingAuthorityTest {
    public static void check() throws Exception {
        var module = CompUtil.parseEverything_fromString(A4Reporter.NOP,
                "sig U { r: set U } sig A in U {} pred p { all x: U | x.r = x or x in A }");
        var visitor = new MASGVisitor(new GlobalVariables(), module);
        visitor.visit(new ModelUnit(null, module), null);
        var agent = new IRAgent(visitor.getForest().get(visitor.getForestId("p")));
        agent.computeNormalForm();
        NormalForm form = agent.normalForms().get(0);
        EGraphNode read = findRead(form.getMatrixEGraph());
        if (read == null) throw new AssertionError("fixture must retain an authenticated variable read");
        var slot = read.parsedBinding();
        var alpha = read.getAlphaName();
        var bindings = form.guardedBindingFacts();
        if (!slot.authorizesOne() || NormalForm.guardedReadSlot(read, bindings) != slot)
            throw new AssertionError("fixture must authenticate its original declaration");
        read.setAlphaName("unissued-coordinate");
        if (NormalForm.guardedReadSlot(read, bindings) != null)
            throw new AssertionError("changed caller coordinate authenticated a stale read");
        if (read.getSourceName().equals(alpha)) throw new AssertionError("fixture needs a renamed coordinate");
        read.setAlphaName(read.getSourceName());
        if (NormalForm.guardedReadSlot(read, bindings) != null)
            throw new AssertionError("a source spelling authenticated a renamed caller coordinate");
        read.setAlphaName(alpha);
        var exact = read.getExactAlloyType();
        read.setExactAlloyType(ExactAlloyType.boolType());
        read.setExactAlloyType(exact);
        if (NormalForm.guardedReadSlot(read, bindings) != null)
            throw new AssertionError("restoring a type resurrected a stale parser receipt");
    }

    private static EGraphNode findRead(EGraphNode root) {
        if (root.getOpcode() == EGraphNode.Opcode.VARIABLE && root.parsedBinding() != null) return root;
        for (var child : root.getChildren()) {
            EGraphNode found = findRead(child);
            if (found != null) return found;
        }
        return null;
    }
}
