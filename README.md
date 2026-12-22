# AlloyStudio

AlloyStudio is a live programming workbench for Alloy predicates. Choose one of 181 Alloy4Fun exercises, edit the predicate in its model environment, and inspect the next edit hint or a concrete counterexample. The browser shows the learner's code and hints while the backend keeps the reference implementations out of the interface.

[**v0.0.11-alpha**](docs/releases/v0.0.11-alpha.md) updates Canonical feedback to [ACGN / CanDis v3.8](engine/README.md). It recognizes more equivalent ways to write a predicate, so an existing draft may receive a different score or hint. Rebuild the engine and restart the backend after upgrading.

Starting difficulty ratings use 66,080 classified submissions. The first decisive manual **Check** per browser and exercise version adjusts the rating on that deployment. [How difficulty is calculated](docs/exercise-difficulty.md) · [Documentation index](docs/README.md)

## Run locally

On Linux or macOS, install Git, Python 3.10+ and a JDK 17+ with `javac`. From the checkout, run the launcher and open [the local workbench](http://127.0.0.1:8080/).

```bash
./scripts/run.sh
```

The checkout includes the SQLite catalogue, correct-predicate pools, Java sources and dependencies. Local practice works offline. Use `./scripts/setup.sh` to prepare the engine separately or `./scripts/run.sh --port 8081` to use another port. [Local setup and troubleshooting](docs/local-setup.md)

## Working on a predicate

1. Read the question and inspect its model environment. Edit the predicate body, then pause for live feedback or press **Ctrl+Enter** (**Cmd+Enter** on macOS) to check immediately. [Exercise descriptions](docs/exercise-descriptions.md)
2. Start with **Canonical form** or select **Raw syntax tree (AST)**. Each mode searches the full compatible correct pool, including the oracle, for its nearest reference. Click the first edit to locate it in your draft and reveal further steps as needed. Canonical uses Fast Rewrite IR distance. Raw AST uses ordered Zhang–Shasha edits after removing decorative `Body` and `NOOP` nodes. [Distance and locator details](engine/README.md)
3. Inspect the **behavioral similarity score** and examples. The solver enforces the model facts and compares your predicate with the primary oracle. Each of the four groups shows up to three instances. The groups distinguish agreement (both accept or both reject) from undercoverage (only the oracle accepts) and overcoverage (only the learner accepts). A score of **1.000** requires complete bounded checks in both disagreement directions and agreement on nonempty samples of both polarities. [Score calculation](docs/reward-boundary-spec.md) · [Reading instance diagrams](docs/instance-visualization.md)
4. Save your progress to continue later, or download the model with your current predicate. For exercises with prerequisites, completing the earlier practices unlocks their dependents. [Saving and restoring practice](docs/progress-save.md)

With a private provider configured, the tutor can explain an individual edit, relate it to the question, or discuss an instance. The side panel keeps the conversation as you edit or switch models. [Provider configuration and tutor models](docs/ai-providers.md)

## Administer an installation

Enable the private administrator account and configure an allowed administrator network before opening `/admin/`. An administrator can upload models, select practice predicates, edit questions, and review candidate solutions. Uploaded alternatives undergo bounded Alloy equivalence checks. [Administrator setup](docs/admin-setup.md) · [Exercise import format and SQLite storage](docs/private-exercises.md) · [Candidate review](docs/admin-library-candidates-spec.md)

The deployed backend keeps credentials, learner rating records and private candidate data outside the public web root. The bundled research catalogue, including its reference bodies, is available to readers of this repository. [Dataset and provenance](exercises/README.md) · [SQLeanParser query checker](https://github.com/University-of-Wild-Chicken/SQLeanParser)

## IIS 10.0 deployment

Build a timestamped IIS package from the checkout in Windows PowerShell.

```powershell
.\scripts\build.ps1
```

The archive and checksum appear under `build/iis/`. Publish only its `wwwroot` directory. IIS serves the assets and proxies API requests to the private Python/Java backend. The deployment guide covers site bindings, the scheduled task, data migration, and acceptance checks on the installed site. [IIS installation](deploy/iis/README.md) · [Upgrading an existing site](deploy/iis/README.md#updating-an-existing-installation)

## Research and evaluation

The five-arm comparison covers 61,598 Alloy4Fun models across 181 invariants. It compares Canonical and raw AST hints with TAR and both HiGenA configurations under a 60-second request budget. The reports identify their engine revisions and preserve their original measurements. [Quantitative results](docs/alloy4fun-comparison.md) · [Quality by invariant](docs/alloy4fun-181-hint-quality.md) · [Five-arm hint examples](docs/alloy4fun-five-arm-hint-examples.md) · [Benchmark evidence](docs/benchmarks/README.md)

## Checks and closure

From a source checkout with Node.js installed, run the build and regressions with the following commands.

```bash
./scripts/build.sh
python3 scripts/ci_check.py python
npm ci
npx playwright install chromium
npm run test:browser
```

The CI dashboard is served at `/dashboard/`. Verification reports identify their source revision, input set and trust assumptions. The table below compares historical closure records with the current sources. [CI and dashboard](docs/ci-cd.md) · [Obligations and implementation bridges](docs/implementation-bridges.md) · [Mechanical closure](closure/README.md)

<!-- BEGIN CURRENT-SOURCE FRESHNESS (scripts/source_freshness.py --readme-block) -->
| Closure | Historical record | Current source |
| --- | --- | --- |
| TRF-00 | VERIFIED at its recorded root | STALE |
| TRF-01 | VERIFIED at its recorded root | STALE |
| AP01 | VERIFIED at its recorded root | STALE |
<!-- END CURRENT-SOURCE FRESHNESS -->

The [vendor manifest](vendor/acgn/snapshot.json) identifies the upstream ACGN revision, delivered files, and local integration changes. [Project license](LICENSE) · [ACGN license](vendor/acgn/LICENSE)
