# Run 1 (the registered run)

- Trial commit: `52eec87`, started with `git status --porcelain` empty, 13:36Z to 13:40Z on
  2026-12-21. Log: [`52eec87.log`](52eec87.log).
- Summary line of the log: `PASS: 57  FAIL: 95  INCOMPLETE: 1`.

## Verdict

**Run 1 refutes trial 6 as registered.** The counting rule is applied as written; nothing is
re-read.

- Part (b) is falsified. Two P50 instances, `P50_T3m_P3a` and `P50_T8_P8c`, do not elaborate;
  this alone falsifies part (b). In addition, every other row of the trial package fails: P2(a),
  P3(b), P7, P8, P40, B1, D0 to D8-P8, N6-P3, the rest of P50, and the negation, selectivity,
  StmtEq, soundness, COR and NCOR theorems (log lines 350 to 379 and after). For all of these but
  `P50_T3m_P3a` and `P50_T8_P8c` (and the held-out `NK1_T4a`, which is in no row of part (b)), what failed is the check of their axioms, which needs
  `OfferTrial/T6.olean`: the log does not show whether each would have elaborated.
- The six critical pairs (L6, P3), (L6, P4), (L6, P8), (L7, P4), (L8, P3(c)), (L8, P8) are
  **NOT CAUGHT**: their negation and selectivity theorems are in the failed module (conditions 3
  and 5), and the negative control of selectivity fails.
- IS, SC and DP are **INCOMPLETE**: `mains/T6Meta.lean` imports the failed module.
- The log's line `Correspondence COR at E′: DOES NOT HOLD` (line 1261) means COR was not shown
  (its module was not built), not that COR is false.

## What failed, as observed (not a verdict)

One build failure explains every FAIL row of the log of the trial package. Three declarations of
`OfferTrial/T6.lean` stop with `maximum recursion depth has been reached`:

| declaration | line | step |
|---|---|---|
| `P50_T3m_P3a` | 222 | `decide` on `Requirement.Satisfied` of one claim |
| `P50_T8_P8c` | 297 | `decide` on `exclusions … = []` |
| `NK1_T4a` | 351 | `decide` on the premise of `Stmt4a` (K1, held out) |

So `OfferTrial/T6.olean` is not written, and every later step that imports it fails: the twins
`B2.K1` and `B2.T4aL8`, the axiom check of the trial's theorems (which lists trial 5's
unchanged theorems as well), and `mains/T6Meta.lean`. This is a defect of the trial code (the
elaborator's recursion limit, `maxRecDepth`, reached under `decide`), not evidence about the five
theorems.

A second defect was not reached: `OfferTrial/T6Scratch.lean`, which imports `OfferTrial.T6`, did
not parse (the indentation of one structure field). Had `OfferTrial/T6.lean` built, IS, SC and
DP would still have been INCOMPLETE. Both are described in [`RUN2.md`](RUN2.md).

What still ran and is recorded: E′ builds, `tests/library/check.sh` passes at E′, the five are on
the three standard axioms, the specification `T6Spec` elaborates, the integrity and self-test
steps pass, and under each of L6, L7, L8 the mutated `Candidate.profile` elaborates while the
library at E′ no longer builds (the five and other theorems of `Select` fail). Whether a
mutation makes a statement **false**, rather than only breaking its proof, is what the negation
theorems were to show, and they did not run.

## Changes to the log

One line (339) was cut by the tool before the run's path rewriting could match it, so it showed
the absolute path of the scratch directory. That prefix was replaced with `<scratch>` before
commit; nothing else was changed. SHA-256 of the log as written by `run.sh`:
`abbfd184e8067adf9462c686e7083716bd2b0bbba8df83dc7eee2d29149a0b2e`.

## What follows

A later run is supplementary, and a post hoc fix changes no verdict (PREREGISTRATION.md,
"Resources"). A supplementary run with the three proofs and one indentation fixed is recorded separately, and its
results are descriptive.
