# AlloyStudio documentation

## Practice and feedback

- [Running a local checkout](local-setup.md) covers prerequisites, startup options and troubleshooting. [Saving progress](progress-save.md) describes how to move practice between sessions.
- [Exercise descriptions](exercise-descriptions.md) lists the learner-facing questions. [Exercise difficulty](exercise-difficulty.md) explains historical and AI starting estimates, live updates and storage.
- [Engine guide](../engine/README.md) describes nearest-correct search, edit costs, locators, replay and worker limits. [Alloy library calls](alloy-library-callables.md) lists the built-in declarations supported by the Canonical path.
- [Progressive hints](progressive-hints-spec.md), the [repair grammar](repair-operation-grammar.md) and the [positional edit language](canonical-repair-language.md) describe what an edit conveys. [Structural retrieval](structural-guidance-rag.md) explains how a tutor retrieves the relevant learner-side context.
- [Behavioral scores](reward-boundary-spec.md), [instance diagrams](instance-visualization.md) and [relation labels](instance-labels-spec.md) explain how to interpret model agreement, witnesses and their visual representation.
- [AI provider configuration](ai-providers.md) covers model selection and credentials. [Tutor chat](tutor-chat-spec.md) covers draft changes, model switches and conversation history.

## Hosting and exercise authoring

- [IIS deployment](../deploy/iis/README.md) covers packaging, installation, upgrades and native acceptance. [Administrator setup](admin-setup.md) describes password storage and network admission.
- [Private exercise imports](private-exercises.md) covers SQLite, SQLeanParser, source formats and migration. [Dependent practices](practice-dependencies-progress-spec.md) describes selecting predicates and retaining helper code. [Candidate admission](admin-library-candidates-spec.md) describes review and approval.
- [Exercise data and provenance](../exercises/README.md) documents the catalogue and hidden references. To regenerate the legacy catalogue descriptions and Markdown guide from the source-bound mappings, run `python3 scripts/import_exercises.py --refresh-descriptions --guide docs/exercise-descriptions.md` from the repository root. Use the administrator interface to edit a question in the deployed SQLite catalogue.

## Research and verification

- [Alloy4Fun comparison](alloy4fun-comparison.md) gives the five-arm methodology, hit rates, runtimes and limitations. [Hint quality by invariant](alloy4fun-181-hint-quality.md), [ten worked examples](alloy4fun-hint-quality.md) and a [larger five-arm sample](alloy4fun-five-arm-hint-examples.md) accompany the numerical results. The [evidence index](benchmarks/README.md) locates frozen data and figures.
- [Corpus and engine diagnostics](hint-diagnostics.md) explains classification corrections and display issues. [Instance rendering audit](instance-audit-v003.md) covers the exercise catalogue. [ACGN rebase experiments](acgn-rebase-20261109.md) record the engine changes for that experiment.
- [Lean obligations](lean-closure.md) and [implementation bridges](implementation-bridges.md) distinguish proved statements, finite checks and open obligations. Targeted documents cover [SQL separation](sql-injection-proof.md), [reward and LFU contracts](reward-lfu-contract.md), [service profiles](service-profile-obligation.md), and [strict HTTP ingress](strict-ingress-closure.md).
- [Runtime implementation](performance-implementation.md) and [constrained-host measurements](constrained-runtime-implementation.md) cover persistent JVMs and resource budgets. [Traffic obligations](traffic-obligation-progress.md), the [AP01 implementation report](ap01-implementation.md) and the [closure guide](../closure/README.md) link to the dated evidence.
- [CI and release workflow](ci-cd.md) describes the hosted checks and local dashboard. [Release notes](releases/) preserve changes and verification results by version.
