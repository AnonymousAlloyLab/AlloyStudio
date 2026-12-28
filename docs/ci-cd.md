# CI and release checks

Open `/dashboard/` in AlloyStudio to see the installed version, recorded checks, and historical closure results. **Refresh GitHub status** reads public workflow and release metadata from GitHub. The bundled dashboard starts with an empty check history. Each generated result identifies the revision it tested.

## What GitHub runs

| Workflow | When | Checks |
| --- | --- | --- |
| [CI](../.github/workflows/ci.yml) | Push to `master`, release tag, pull request, or manual run | Linux runs the full Python suite, engine tests, offline proof checks, portal browser scenarios, and dashboard scenarios. Windows and macOS build the package, run the engine, and exercise selected regressions, including difficulty storage and seeds. |
| [Native IIS acceptance](../.github/workflows/iis.yml) | Same triggers as CI | Windows Server 2022 installs the private distribution on IIS 10, runs the backend as Local Service, and tests through the real proxy. |
| [Release readiness](../.github/workflows/release.yml) | Release tag or manual run | Checks the tag against the package and lockfile versions, rebuilds the release inputs, and runs the engine tests. |

For a release, verify the commit SHA and conclusion of each run. A maintainer publishes the GitHub prerelease and its notes. Deployments build their own private IIS package. [GitHub Actions](https://github.com/AnonymousAlloyLab/AlloyStudio/actions) · [Releases](https://github.com/AnonymousAlloyLab/AlloyStudio/releases)

Linux CI downloads the pinned Lean distribution during setup, verifies its SHA-256, and runs the proof checks offline. The Python suite treats a missing Lean toolchain as a failed check. Historical mechanical closure applies to the inputs recorded with each proof. [Closure and source freshness](../closure/README.md)

For a local replay of the historical charged-work proof, run `python3 scripts/replay_work_budget.py`. It verifies the frozen inputs and runs a private copy under `build/work-budget-replay-*/`. Running the verifier directly inside the historical snapshot would write new reports into that snapshot. The reward and LFU replay already uses `build/reward-replay/`.

Linux CI requires all five dashboard results to be current for the workflow commit. A tracked edit or an untracked file outside the ignored paths still makes the dashboard stale. A successful proof replay does not renew historical verification for the current source.

Workflows disable live OpenAI calls, pin actions by commit, and use read-only repository permissions. CI publishes dashboard summaries with check names, counts, revision, and validated failure locations. The native IIS artifact contains its sanitized deployment summary. The artifact upload lists exclude private packages, credentials, and raw test output.

## Linux regression timing

The Canonical nearest-reference and Raw AST catalogue fixtures each use a single serial feedback worker. They still check 181 exercises and 362 responses per fixture. The worker allows 12 seconds per request, reserving one third for transport and at most eight seconds for engine work. Focused CLI tests still start fresh JVMs. One compares the cold and persistent metric results and edit traces for the 338-candidate `socialMedia-inv4` pool.

While the Python suite runs, `scripts/ci_check.py` reports the number of tests started and the last source-registered test name to stderr each minute. A class fixture may be running between tests. The last name alone cannot identify the cause of a stall. Private test output stays out of the log.

The wrapper stops the Linux test process group at 45 minutes and reports `CI_CHECK_TIMEOUT`. GitHub Actions also limits that step to 48 minutes within the 60-minute job, leaving time to publish the dashboard on failure. A timeout fails CI.

## Reproduce the dashboard locally

Install Python 3.10+, a JDK 17+, Node, and the browser dependencies. Run these commands from the repository root.

```sh
npm ci --ignore-scripts
npx playwright install chromium
python3 scripts/ci_check.py build
python3 scripts/ci_check.py runtime
python3 scripts/ci_check.py python
python3 scripts/ci_check.py browser
python3 scripts/ci_check.py dashboard
python3 scripts/ci_dashboard.py
python3 -m http.server 8090 --bind 127.0.0.1 --directory build/ci-dashboard
```

Open [the local dashboard](http://127.0.0.1:8090/). To include a specific snapshot in an IIS distribution, copy its `data.json` to `web/dashboard/data.json` before building. Relative asset paths support an IIS application prefix. The dashboard needs access to `https://api.github.com` only for its GitHub refresh. [Local setup](local-setup.md) · [IIS deployment](../deploy/iis/README.md)
