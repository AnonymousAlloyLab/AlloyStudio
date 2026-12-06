# Exercise difficulty

The exercise list and the open question show an Elo-style difficulty rating. A learner and an exercise with equal ratings have a predicted success probability of 50%. A 400-point advantage corresponds to 10-to-1 odds in this model. The scale is local to each deployment.

## Starting ratings

The bundled estimates cover all 181 exercises. Each classified Alloy4Fun submission contributes one observation. After the two reviewed label corrections, 23,692 of 66,080 submissions were correct. The remaining 42,388 exhibited undercoverage, overcoverage or both. These totals include 4,482 student submissions whose AST matched the teacher's. The hint benchmark excluded those submissions, giving its cohort of 61,598. Each count refers to a submitted model. One learner can contribute several submissions.

For `c` correct submissions out of `n`, the smoothed success rate is `p = (c + 5) / (n + 10)`. The starting rating is `1500 + 400 × log10((1 − p) / p)`, rounded and limited to 600–2400. Smoothing keeps small samples closer to the prior of 1500. The packaged counts and content versions are sufficient to use these ratings offline. [Bundled seeds](../exercises/difficulty-seeds.json)

For example, `classroom_fol.inv2` starts at **998** with 157 correct submissions out of 161. `graphs.inv7` starts at **1532** with 103 out of 228. `coursesOld.inv7` starts at **2253** with 5 out of 763.

To reproduce these values from an ACGN checkout, run the following command in the AlloyStudio source tree. It verifies the input inventory, label corrections and generated file.

```sh
python scripts/build_difficulty_seeds.py --corpus /path/to/ACGN/classified-data --check
```

For a new exercise with no matching history, the default is 1500. An operator with a private AI provider configured can request a starting estimate using the exercise ID.

```sh
python scripts/seed_exercise_difficulty.py ai EXERCISE_ID
```

The judge receives the public title, question and predicate header. Run the command before the first rated check to use the estimate as the starting value. The UI identifies historical, AI and default starting estimates. [Private provider setup](ai-providers.md)

## Online updates

The first **Check** that yields a decisive result for a browser and exercise version contributes one observation. A solve requires the same evidence as the completion checkmark, including zero edit distance and a verified behavioral score of 1.000. A failure requires a solver witness of undercoverage or overcoverage. A nonzero edit distance with no counterexample is inconclusive. Live typing, browsing, syntax errors, timeouts and subsequent checks on that exercise version make no rating change.

Anonymous learners start at 1500. If the learner rating is `L` and exercise rating is `D`, the expected learner score is `E = 1 / (1 + 10^((D − L) / 400))`. For a solve set `S = 1`, and for a witnessed failure set `S = 0`. The learner gains `32 × (S − E)` points and the exercise gains `32 × (E − S)`, subject to the scale limits. For example, a 1500-rated learner solving a 1500-rated exercise moves them to 1516 and 1484 respectively. An unexpected solve moves the exercise farther than an expected solve.

Ratings below 1300 are **Introductory**, 1300–1499 **Developing**, 1500–1699 **Intermediate**, 1700–1899 **Advanced**, and 1900 or above **Expert**. The count of live attempts describes the evidence collected on this installation. Scores reflect the participating population, who can choose their exercises and use hints.

## Deployment and privacy

The browser keeps a random local identifier. Clearing site data or changing browsers creates a different learner identity. The backend keeps pseudonymous rating records in the private `exercises/difficulty.local.sqlite3` database. No learner code, prompt text or chat history is stored in this ledger. Keep it with the exercise data when upgrading or backing up a deployment. Private AI estimates live under `exercises/difficulty-ai.local/`. Neither belongs in the public web root.

Opening the catalogue reads the available estimates. A rated check reuses the evidence already computed for that submission. The ledger uses the existing 128 MiB SQLite size limit. If a write fails, the portal still returns the feedback and keeps previously recorded ratings. When the public content version of an exercise changes, its revised version starts a fresh rating history.
