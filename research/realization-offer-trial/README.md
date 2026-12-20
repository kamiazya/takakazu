# Trial: realization offers

The preregistration is [PREREGISTRATION.md](PREREGISTRATION.md). It was committed in
`5511130e6a4169244aadc24919516f8c227b21dd`, together with exactly the files of `oracle/`, before
any other file of this directory existed. Amendment 1 was appended before any run.

This README describes the trial code. The results, the deviations and the findings are added
after the run (see "Run" below); nothing here is a result.

## Layout

| Path | What it is |
| --- | --- |
| `oracle/` | Oracle A (`select_oracle.py`) and tool E (`stmtdiff/`), fixed first; pinned in `oracle/SHA256SUMS` |
| `lakefile.toml.in`, `lake-manifest.json.in`, `lean-toolchain` | The templates of the Lake package `realization-offer-trial`, which requires the library by path (`../..`); `tools/modules.py` copies them, as `lakefile.toml` and `lake-manifest.json`, into the directory of each combination |
| `OfferTrial/Base.lean` | Literals, claims K1 to K8, claim subsets, metrics, quality requirements, JSON helpers |
| `OfferTrial/Twins.lean` | P2(c): candidates without own requirements, and their records under `selectWith` |
| `OfferTrial/Fixture.lean` | The offers, lists L1 to L5, unfit offers, requests, profiles, and trial 2's candidates |
| `OfferTrial/Harness.lean` | Printing of refusals, checks and decisions |
| `OfferTrial/S.lean` | P2(a), P2(b), P3 to P9: guards and theorem instances on `Select` (C1) |
| `OfferTrial/O.lean` | P11 to P15, P18-O: guards and theorem instances on `Offer` (C1 and later) |
| `OfferTrial/Path.lean` | The use path (P23): the only glue, listed below |
| `OfferTrial/OSelect.lean` | P12 (check), P16, P17: `Offer.select` and `Offer.check` (C2 and later) |
| `OfferTrial/F.lean` | P20(a), P22: `Offer.selectFeasible` (C6a and later) |
| `OfferTrial/Cells.lean`, `Grid.lean` | The grid of cells in oracle A's order, and its lines |
| `OfferTrial/AllowingGrid.lean`, `I27.lean`, `I28.lean` | P27, P28 (C3-min, C3-fix) |
| `OfferTrial/ChecksGrid.lean`, `I30.lean` | P30, P31 (C4-min, C4-fix) |
| `mains/` | The executables: twins' records, the grids, the texts |
| `compare.py` | Compares a grid with oracle A's output, cell by cell; `--selftest` |
| `tools/modules.py` | The trial's modules and executables for each combination |
| `tools/twins.py` | Writes the guard twins, and counts guards and twins per prediction |
| `tools/grid_checks.py` | The exhaustive properties on the trial's own grid output |
| `tools/errset.py`, `shards.py`, `imports.py`, `scan_path.py`, `stmtdiff_classify.py` | Build error sets, axiom shards, imports, the P23 scan, tool E's output by prediction |
| `tools/mutate.py` | The mutations M1 to M8, as exact text replacements |
| `tools/driver.rs` | Trial 3's Rust driver, unchanged, for P25 |
| `expected/` | Expected declaration sets (P1, P26, P29, P32) and tool E's self-test difference |
| `check.sh` | One step of the reproduction plan at a time |
| `run.sh` | All steps in the registered order, logged to `results/<commit>.log` |

## Glue of the use path (P23-O, P23-F)

Every declaration of `OfferTrial/Path.lean`:

| Declaration | Lines | What it does |
| --- | --- | --- |
| `plainUse` | 5 (26 to 30) | `Offer.select` under the empty profile, then `Offer.check` of the offer it gives |
| `feasibleUse` | 5 (35 to 39) | `Offer.selectFeasible` under the empty profile, then `Offer.check` of the offer it returns |

`feasibleUse` sits between the markers `-- BEGIN feasible` and `-- END feasible`;
`tools/modules.py` removes it, with its import, where the module `Feasible` is absent.

## Combinations

The pinned commits are those of the preregistration. The combinations the trial creates by
merging (C3-raw, C3-min, C4-raw, C4-min, C5-raw, C5-fix, C6b-raw, C6c) are tagged
`trial/realization-offer/<combination>`; `check.sh` reads the tag, and reports every row of a
combination without a tag as incomplete. The merges follow the merge rule of the
preregistration and of Amendment 1; each resolved conflict is listed in the run log.

## Running

```bash
export RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1
./check.sh integrity      # oracle hashes and self-tests, compare.py's self-test, blobs, R1
./check.sh comb C1        # one combination
./run.sh                  # everything, in order; the log goes to results/
```

`check.sh` uses worktrees under `.work/` and writes outputs under `out/` (both ignored). It
needs no Mathlib. `TRIAL_CACHE_HOME` names a directory whose `.lake` and `std/.lake` hold a
build cache; the cache moves into each worktree as it is built, and `./check.sh cache-return`
moves it back.

## Run

The run is `3c92aab91aacaa7c5588ee7308b4cb34a3349289`: the trial code of `c82823c` with deviations D1 to D9, and its log
`results/c82823c.log`, whose DEVIATIONS section lists D1 to D11 with their reasons. The
edits of C3-min and C4-min are `results/C3-min.patch` and `results/C4-min.patch`. The
verdicts are in `docs/incubation/realization-offer.md`.

## Findings

The verdicts per unit, the negative results and the integration findings are in
`docs/incubation/realization-offer.md` (Results), after the independent review.
