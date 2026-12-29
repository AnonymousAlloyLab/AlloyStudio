# AlloyStudio feedback engine

Canonical feedback uses [ACGN / CanDis v3.8.2](https://github.com/AlexandervonWu/ACGN/tree/37b8cb94cae5ab5f1c2acfd945713a7780bcb7ab)
and its Fast Rewrite metric `typed-fast-distance-v54-predicate-rules`.
The [vendor manifest](../vendor/acgn/snapshot.json) records the tagged commit,
file hashes and local changes for source locations, rendering, request limits
and bundled library calls.

The adapter calls `Canonical.prepareIndependent` separately for the learner
and each reference. This applies guarded rewrites to the selected predicate
without including another predicate in its equivalence class. For example,
given `sig A { r: set A }`, the predicates `all x,y:A | x->y in r` and
`r = A->A` now have distance zero. Adding `or x=y` to the quantified body
allows diagonal tuples to be absent, so the rewrite no longer applies.

Version 3.8.2 preserves the parser's choice of overloaded declaration,
numeric conversions and the exact contents of string literals. For example,
given `sig Box { nums: set Int }`, `sum b.nums = 0` compares a sum to zero
while `b.nums = 0` tests equality with the singleton set containing zero.
The two predicates now receive a positive Canonical distance. Raw AST
feedback still compares the original syntax trees.

Build with `./engine/build.sh`. Python 3.10+, a JDK 17+ with `javac`, and
`vendor/acgn/{src,lib}` are required. The entry point uses the shared
`scripts/build_engine.py` compiler and defaults to `build/engine/classes` under
the project root. An optional first argument changes the output class directory.
Compilation uses the bundled `vendor/acgn` dependencies. This engine-only
command does not create or update an IIS archive. PowerShell's equivalent is
`powershell -NoProfile -File scripts/build.ps1 -EngineOnly`.

Use `./scripts/build.sh` or
`powershell -NoProfile -File scripts/build.ps1 -RequireNode` for the portal build,
which also refreshes the IIS ZIP and checksum. The standalone packaging command
`python3 scripts/package_iis.py` compiles Java afresh before packaging as well;
it requires a JDK and accepts `--javac`, `--classes-output`, `--source`, and
`--output`. Build tools remain in the source checkout; the precompiled IIS
distribution needs a Java runtime, not a compiler. Run one request per process:

```sh
java -Xmx256m -cp 'build/engine/classes:vendor/acgn/lib/*' live.LiveFeedback
```

The process reads one UTF-8 JSON object from stdin, then exits after writing one
JSON object to stdout. Input is `{studentSource, oracleSource, predicate}` where
both sources are complete independent Alloy modules. This is a private server
contract: a browser must never supply or receive `oracleSource`.

The private request also accepts `metric: "canonical"` (default) or `metric:
"ast"`; other values are rejected. HTTP `/api/feedback` and `/api/explain` accept
the same selector and echo `requestedMetric`. Both modes compare the complete
oracle-inclusive correct pool. Feedback caches and browser request identities
include the selected metric; behavioral examples still compare to the oracle.

Each full-module parse gets a fresh in-memory Alloy source map. Persistent
workers give each input a distinct path in the job directory for source
locations and relative imports, without writing learner or reference files.
The 64 MiB cumulative limit per job counts raw UTF-8 input before line ending
normalization. Other JVM and solver scratch files still use owned directories.

AST mode uses the vendored `OrderedTreeEditDistance` Zhang–Shasha routine with
`DatasetConventions.rawAstLabel/rawAstChildren`, rooted at `Predicate.getBody()`.
It removes `Body` and synthetic `NOOP` wrappers before counting, indexing and
matching, retaining variable names and meaningful ordered children. It does not
canonicalize first. Responses identify this view as
`acgn-semantic-ast-noop-body-erasure-v1`. This differs
from the historical augmenter's raw-AST subtree recurrence; the portal uses
unit node deletion with child promotion and insertion with consecutive-child
adoption. A private independent backtrace and actual replay must agree with the
framework's distance before any operations are returned.

AST success uses `metric: "acgn-raw-ast-zhang-shasha-distance"`, `breakdown:
{"ast": distance}`, `astSize`, and unit operations with `component: "ast"` and
original learner postorder paths `ast[n]`. Insertions point to an existing learner
anchor. `canonicalForm` is empty and canonical locations are unavailable in this
mode. Raw source locations remain learner-only. `trace.astReplayVerified` records
the runtime replay check, not a Lean certificate. Limits are 1,024 nodes per tree,
depth 256 and 8,000,000 forest cells per pair, plus the outer worker time limit.
Any failing candidate invalidates the entire pool result.

Canonical success returns `status: "ok"`, `metric`, `distance`, `breakdown` (temporal,
quantifier, matrix), learner-only `canonicalForm` (array of IR strings),
`canonicalSize`, `operations`, `operationSummary`, `trace`, and `diagnostics`.
Each operation has `kind`, `component`, `path`, `cost`, `aggregate`, and
`description`. Matrix operations additionally identify the affected learner
canonical fragment (`sourceTerm`), its `sourceOperator`, `sourceNodeKind`, and
`sourceRole`, plus concrete `action`, `reason`, and `nextStep` text. Insertions
point to their nearest existing learner expression as an `insertion-anchor`;
a new temporal phase uses an explicit no-existing-matrix placeholder.

When an operator changes, `replacementOperator` exposes only an approved operator
token, such as `no` changing to `some`. Reference names, constants, variable
identities, domains, subtrees, canonical forms, and source remain private. An
identity change instead identifies the learner's current reference, constant,
variable, or call and says which kind of item needs revision. Inserted reference
operators and operands remain hidden. Paths use original learner child indices,
including when an unordered assignment reorders the matched children. These
paths select canonical structure; retained parser origins separately identify
source occurrences. A subtree deletion can contain several unit operations and must be
translated into a syntactically valid learner edit.

Operations also carry `sourceLocation` and `canonicalLocation`. Each has a
`status` (`located`, `ambiguous`, or `unavailable`), a `precision`, UTF-16
end-exclusive `ranges`, and an explicit coordinate system. Source ranges refer
to the learner module and are taken from parsed expressions inside the selected
predicate; helper bodies and declaration positions are excluded. Canonical
ranges include `formIndex` and refer to the corresponding `canonicalForm`
string. Recorded structural paths select the corresponding rendered occurrence,
including when equal text appears elsewhere. `precision: "node"` requires
`status: "located"` and exactly one range. Source locations use the selected
node's parser origin when retained. Normalization can merge or remove that
identity; source lookup then reports related or ambiguous context, or an
unavailable location. Canonical whole-form context is reserved for temporal or
grouped edits and quantifier insertions without an existing binding. Invalid
paths, missing learner phases, and renderer mismatches report unavailable
canonical locations. Node identity is not proof of a defect or an executable
source patch. Neither locator accepts reference source or target expressions.

The HTTP layer validates and rebases source ranges to the editable body, derives
snippets and body/model coordinates itself, and rejects invalid or incomplete
mapping sets. It compacts whitespace outside quoted literals in canonical display
strings and remaps canonical ranges before returning them. These presentation
transformations do not change the canonical metric. The browser binds locations
to the checked exercise, revision, and exact draft, and clears them on edits.
The educational Luna prompt can include learner-only source and canonical locator
data after validating spans against the exact learner text. Private target data
remains excluded.

`live.BehaviorFeedback` is a separate JSON worker for `POST /api/behavior`.
Its private input contains `studentSource`, `studentBody`, `oracleSource`, and
`predicate`. Both modules are checked independently; their environments must
match after removing the selected body. Recursive predicates and facts/shared
helpers depending on that predicate are rejected. The learner expression is
then evaluated in the oracle module with shared signature identities.

`StudioExpressionParser` uses the bundled Alloy 6.2 package-local expression
resolver with a writable warning list. Valid multi-clause bodies can generate
implicit conjunction warnings. A missing list in the upstream expression
helper can turn those warnings into fatal worker errors. When upgrading Alloy,
check both behavioral evaluation and upload equivalence on parameterized and
plain predicates before removing or changing this adapter.

The worker uses ACGN's scope/pool constants and Rewarder product formula, with
all reachable model facts conjoined to every sampling and category query.
This is an explicit correction to upstream fact omission. Up to 100 instances
per oracle polarity determine the score; perfect sampled classification triggers
the original one-per-satisfiable-direction denominator correction. Each of the
four oracle/learner truth combinations is separately solved for up to three
examples. The output contains rounded score, sample counts, bounds, category
statuses, and atom/relation tuples for each temporal state, with enumeration and
truncation flags. No original commands, source, XML, or skolems are serialized;
String atoms use consistent opaque identifiers within each instance.

The HTTP boundary revalidates counts, rounded score arithmetic, category
identities and statuses, witness shapes, and limits, then projects an explicit
allowlist. A missing oracle polarity leaves the score unavailable; it does not
invent a perfect score. The browser treats these results independently from
canonical feedback and discards stale draft responses.

For the nearest reference, `LiveTrace` calls `Canonical.evaluateWithTrace`
and checks that the replayed temporal, quantifier and matrix costs match
the scores used to select the winner. Only checked operations with matching
costs are projected into learner hints. Native payloads stay private.
The adapter maps declaration ordinals and matrix paths back to the learner's
displayed form. An unresolved native occurrence or a cost mismatch makes
the comparison unavailable. A paid change to a predicate parameter also
makes feedback unavailable because the editor fixes the predicate header.

`trace.matrixReplayVerified` reports the in-process metric replay.
`trace.certifiedOptimalScript` remains false. The hints do not constitute an
executable source patch or an independent proof of semantic equivalence.
A zero distance yields no edits. Use the separate behavioral check to test
exercise satisfaction within the configured Alloy bounds.

The replacement token allowlist is:
`and or not implies iff = != > >= in < <= !> !>= !in !< !<= some no one lone all
-> . <: :> & ++ + - * / % << >> >>> set exactly ~ ^ # int Int ' before historically
once always eventually after until releases since triggered if-then-else disj sum`.
Any internal or unlisted opcode produces no replacement token.

Errors use `invalid`, `unsupported`, `invalid_request`, or `engine_error` status.
Learner parse errors contain a stable diagnostic code and, when available,
module-relative `line` and `column`. Raw parser text, paths, stack traces, and
reference diagnostics never leave the adapter. Historical framework console
output is suppressed. The caller is responsible for enforcing process timeout,
body-only editing, module/import policy, input size, and concurrency limits.

Run `java -Xmx256m -cp 'build/engine/classes:vendor/acgn/lib/*' live.EngineSelfTest`
after building for the focused adapter regression suite.
With the bundled catalogue, `python3 scripts/check_catalogue_feedback.py`
checks every full reference pool using the oracle and a selected learner
draft in both feedback modes (724 requests across 181 exercises).
It also checks the 181 draft minima and all three cost components against
a digest generated with an independent build of the unmodified v3.8.2 tag.
The baseline uses the [selected drafts](../benchmarks/alloy4fun/protocol/quality-selection-181.json)
and all 7,731 catalogue references. The digest covers the exercise ID, pool
size, distance, temporal cost, quantifier cost and matrix cost in that order. Compared
with v3.8, 171 selected drafts kept the same minimum, eight increased and
two decreased. The catalogue check pins the v3.8.2 digest separately
because both versions use the same Fast Rewrite metric name.

## Behavioral rewards and retained instances

`BehaviorFeedback` enforces model facts and uses the primary oracle for its four
behavioral categories. A score of 1.000 requires nonempty, completely matching
samples and complete UNSAT results for both undercoverage and overcoverage.
Integer round-half-up is capped at 0.999 for all other available results.

The behavior worker retains one exact oracle-source/predicate context and at most
100 private solutions per polarity. New enumerated instances and category
witnesses refresh the LFU pools before scoring. Mismatches increase usefulness
frequencies; minimum-frequency eviction uses the oldest admission to break ties.
The context and pools are cleared on replacement or evaluation failure. Their
identities and source never enter public responses. The heap limit and worker
deadline remain runtime guards; bounded entry counts alone do not prove an RSS
bound. See the [reward contract](../docs/reward-lfu-contract.md) for the proved
mathematical surface and the separately tested production boundary.
