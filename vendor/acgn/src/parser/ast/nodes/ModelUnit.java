package parser.ast.nodes;

import edu.mit.csail.sdg.alloy4.ConstList;
import edu.mit.csail.sdg.alloy4.Pair;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.ast.Func;
import edu.mit.csail.sdg.ast.Sig;
import edu.mit.csail.sdg.parser.CompModule;
import java.util.ArrayList;
import java.util.IdentityHashMap;
import is.fivefivefive.CanDis.augmentation.rules.PredicateNormalizer;
import java.util.List;
import java.util.stream.Collectors;
import parser.ast.visitor.GenericVisitor;
import parser.ast.visitor.VoidVisitor;

public class ModelUnit extends Node {

  private static final long serialVersionUID = 5136736882329051449L;
  private final transient CompModule parserModule;
  protected ModuleDecl moduleDecl;
  protected List<OpenDecl> openDeclList;
  protected List<SigDecl> sigDeclList;
  protected List<Predicate> predDeclList;
  protected List<Function> funDeclList;
  protected List<Fact> factDeclList;
  protected List<Assertion> assertDeclList;
  protected List<Run> runCmdList;
  protected List<Check> checkCmdList;

  private final transient IdentityHashMap<Predicate,Func> sources = new IdentityHashMap<>();

  private final transient IdentityHashMap<PredOrFun,Func> declarations = new IdentityHashMap<>();

  /** Parser-selected declaration identity, independent of eligibility for body rewrites. */
  public final Func resolvedDeclaration(PredOrFun declaration) {
    return declarations == null ? null : declarations.get(declaration);
  }

  public final Func original(Predicate declaration) {
    return sources == null ? null : sources.get(declaration);
  }

  public ModelUnit(Node parent, CompModule module) {
    this(parent, module, null);
  }

  /** A separate tree and distinct binding session for a proof-checked body. */
  public static ModelUnit normalized(PredicateNormalizer.Replacement replacement) {
    return new ModelUnit(null, replacement.module, replacement);
  }

  private ModelUnit(Node parent, CompModule module, PredicateNormalizer.Replacement replacement) {
    super(parent, new ResolvedCallOrigins(parent));
    this.parserModule = module;
    addToNodeMap(module, this);
    this.moduleDecl = createModuleDecl(module.getModuleName());
    this.openDeclList = createOpenDeclList(module.getOpens());
    this.sigDeclList = createSigDeclList(module.getAllSigs().makeConstList());
    this.predDeclList = new ArrayList<>();
    this.funDeclList = new ArrayList<>();
    for (Func func : module.getAllFunc()) {
      if (func.isPred) {
        Func selected = func;
        if (replacement != null && func == replacement.source) {
          selected = new Func(func.pos, func.isPrivate, func.labelPos, func.label,
              func.decls, null, replacement.body);
        }
        Predicate predicate = new Predicate(this, selected);
        predDeclList.add(predicate);
        declarations.put(predicate, func);
        if (replacement == null && func.count() == 0) sources.put(predicate,func);
      } else {
        Function function = new Function(this, func);
        funDeclList.add(function);
        declarations.put(function, func);
      }
    }
    this.factDeclList = createFactDeclList(module.getAllFacts().makeConstList());
    this.assertDeclList = createAssertDeclList(ConstList.make(module.getAllAssertions().stream()
        .map(a -> new Pair<String, Expr>(a.label, a.expr)).collect(Collectors.toList())));
    this.runCmdList = new ArrayList<>();
    this.checkCmdList = new ArrayList<>();
    for (Command cmd : module.getAllCommands()) {
      if (cmd.check) {
        checkCmdList.add(new Check(this, cmd));
      } else {
        runCmdList.add(new Run(this, cmd));
      }
    }
    // Add children.
    children.add(moduleDecl);
    children.addAll(openDeclList);
    children.addAll(sigDeclList);
    children.addAll(predDeclList);
    children.addAll(funDeclList);
    children.addAll(factDeclList);
    children.addAll(assertDeclList);
    children.addAll(runCmdList);
    children.addAll(checkCmdList);
    ((ResolvedCallOrigins) getNodeMap()).seal(module);
  }

  public ModelUnit(Node parent) {
    super(parent);
    this.parserModule = null;
  }

  /** A detached or deserialized tree cannot authenticate a local predicate body. */
  public final boolean wasParsedFrom(CompModule module) {
    return module != null && parserModule == module;
  }

  private ModuleDecl createModuleDecl(String moduleName) {
    return new ModuleDecl(this, moduleName);
  }

  private List<OpenDecl> createOpenDeclList(List<CompModule.Open> openDecls) {
    return openDecls.stream().map(openDecl -> new OpenDecl(this, openDecl))
        .collect(Collectors.toList());
  }

  private List<SigDecl> createSigDeclList(List<Sig> sigDecls) {
    return sigDecls.stream().map(sigDecl -> new SigDecl(this, sigDecl))
        .collect(Collectors.toList());
  }

  private List<Fact> createFactDeclList(ConstList<Pair<String, Expr>> factDecls) {
    return factDecls.stream().map(factDecl -> new Fact(this, factDecl))
        .collect(Collectors.toList());
  }

  private List<Assertion> createAssertDeclList(ConstList<Pair<String, Expr>> assertDecls) {
    return assertDecls.stream().map(assertDecl -> new Assertion(this, assertDecl))
        .collect(Collectors.toList());
  }

  public ModuleDecl getModuleDecl() {
    return moduleDecl;
  }

  public void setModuleDecl(ModuleDecl moduleDecl) {
    this.moduleDecl = moduleDecl;
  }

  public List<OpenDecl> getOpenDeclList() {
    return openDeclList;
  }

  public void setOpenDeclList(List<OpenDecl> openDeclList) {
    this.openDeclList = openDeclList;
  }

  public List<SigDecl> getSigDeclList() {
    return sigDeclList;
  }

  public void setSigDeclList(List<SigDecl> sigDeclList) {
    this.sigDeclList = sigDeclList;
  }

  public List<Predicate> getPredDeclList() {
    return predDeclList;
  }

  public void setPredDeclList(List<Predicate> predDeclList) {
    this.predDeclList = predDeclList;
  }

  public List<Function> getFunDeclList() {
    return funDeclList;
  }

  public void setFunDeclList(List<Function> funDeclList) {
    this.funDeclList = funDeclList;
  }

  public List<Fact> getFactDeclList() {
    return factDeclList;
  }

  public void setFactDeclList(List<Fact> factDeclList) {
    this.factDeclList = factDeclList;
  }

  public List<Assertion> getAssertDeclList() {
    return assertDeclList;
  }

  public void setAssertDeclList(List<Assertion> assertDeclList) {
    this.assertDeclList = assertDeclList;
  }

  public List<Run> getRunCmdList() {
    return runCmdList;
  }

  public void setRunCmdList(List<Run> runCmdList) {
    this.runCmdList = runCmdList;
  }

  public List<Check> getCheckCmdList() {
    return checkCmdList;
  }

  public void setCheckCmdList(List<Check> checkCmdList) {
    this.checkCmdList = checkCmdList;
  }

  @Override
  public <R, A> R accept(GenericVisitor<R, A> v, A arg) {
    return v.visit(this, arg);
  }

  @Override
  public <A> void accept(VoidVisitor<A> v, A arg) {
    v.visit(this, arg);
  }
}
