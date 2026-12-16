# Shadow study: dependency-graph selection of CI jobs (report-only)

Research record for issue #660 ("Evaluate conservative dependency-graph CI selection against full
validation"). Nothing here changes CI, `scripts/experiments-matrix.py`, the workflows or any
required check. The selector only prints what it would select.

## 1. Pre-registration (written before the replay and the controls were run)

### Question

On pull requests, `scripts/experiments-matrix.py` selects every experiment whenever a change
touches `Evidentc/`, `std/`, `scripts/`, `.github/`, the root Lake files, or anything outside its
classified areas, and the seven suite jobs of `experiments.yml` (library, governance, ir-fuzz,
graph-generators, reference-realization, conformance-harness, generation) run on every event.
Can a selector built from the actual dependencies (Lean imports, Lake requires, the files each
check reads) select fewer jobs without missing a job whose result the change can alter?

### Hypothesis H

`select.py` (a) has **zero false negatives** on the replay set and on the injected changes, and
(b) saves a **meaningful share** of runner job-time on pull requests relative to both the full
run and `experiments-matrix.py`.

### Two semantics, both measured

- **strict** — a job counts as affected if any step of it can change result. Every `check.sh`
  except contract-vacuity's runs `lake build` at the repository root (and in `std/`), which
  builds every module of evidentc and evident; so in strict mode every such job reads every
  shared module.
- **precise** — the same, except that the whole-library build step inside each job is taken to
  be covered by the `library` job (assumption **A1**: the library job runs the same `lake build`
  on the same tree, under a tighter memory bound, and is always selected for a shared-module
  change; so a failure of that step in any job is also a failure of `library`). A job is then
  affected by a shared module only if its own Lean files import it transitively.

### Criteria and refutation conditions

1. **False negatives (primary).** For every replayed PR run: a job that failed in CI and whose
   selector id is not selected is a false negative. For a failed `check (a, b, …)` group, the
   failing member is read from the job log; if the log is unavailable every unselected member
   counts. For every injected change: a job that the independent oracle (§3) says a full run
   would exercise, and that is not selected, is a false negative. **H(a) is refuted by any
   false negative**, in either source. "None observed" is reported as *tested*, not *proven*.
2. **Savings (secondary).** Estimated runner job-seconds of the jobs a run would execute, for:
   full run, `experiments-matrix.py` (as recorded in CI), select.py strict and precise.
   **H(b) is refuted if the median saving of precise mode relative to experiments-matrix.py over
   completed PR runs is below 10%, and the total saving over all replayed runs is below 10%.**
   (10% of the ~83 job-minutes median per PR run in the #658 baseline is about 8 minutes.)
3. **Over-selection** relative to the oracle on the controls, and the selector's own run time.
4. **Liveness of the controls.** A deliberately broken selector (import edges from shared
   modules dropped; unclassified paths selecting nothing; no merge-base graph) must produce at
   least one false negative on the controls; otherwise the controls are not live.

### Known limits fixed in advance

- CI failures in the window are few (the #658 baseline counted 18 failed PR runs, 16 of them
  on one Lean-upgrade PR), so the replay can refute H(a) but has little power to support it;
  the injected changes carry most of the weight.
- The scope is `experiments.yml` (the required check). `acceptance.yml`, `gpu-conformance.yml`,
  `commit-messages.yml` and `lean-upstream.yml` keep their own path filters and are not
  modelled.
- No Lean or cargo build is run. Whether an injected change actually fails a job is not
  observed; the oracle states which jobs *read* the change.

> **Post-registration notes (added after review; the text above is unchanged).**
> Criterion 2's refutation condition can be read conjunctively or disjunctively; §3.2 and §6
> report the result under both. The "independent oracle" of criterion 1 is only partly
> independent of select.py (§4).

## 2. What was built

| File | Role |
|---|---|
| `select.py` | The selector. `python3 -P select.py [--mode precise\|strict] BASE HEAD` prints one JSON object (selected jobs, the rule that classified each changed path, the jobs taken to read everything, run time). Edges E1–E5, wide marks and path rules G/R/D/O/U are in its docstring. It reads commits through `git archive`, never the working tree, and builds the graph on the merge-base tree **and** the head tree, so a deleted or renamed path keeps its readers. |
| `check_imports.py` | Compares the selector's Lean header parser with Lean's own (`lean --deps-json`; parses headers only, builds nothing). |
| `controls.py` | Injected changes on scratch commits (`git commit-tree` with a temporary index; no branch or working tree touched) against an oracle written separately (§4). |
| `replay.py`, `summarize.py` | Replay over recorded CI runs, and the tables. |
| `fetch.sh`, `run.sh` | Fetch the CI records (REST, read-only); rerun everything: `bash research/selector-shadow/run.sh`. |

The selector reuses, read-only, the `UNRESOLVED`/`ANY_SIBLING` patterns of
`scripts/experiments-matrix.py` (text that reaches outside its directory without naming where),
so that it is never less cautious than the current script about such text (but see §7 for
symbolic links, where it is). Two shared scripts
whose reach-anywhere text was read and bounded by hand are recorded in `BOUNDED_SCRIPTS`
(`scripts/tested-claims.py` climbs only to the workflow file; `tests/library/axioms_shards.py`
only to `scripts/check-axioms.py`).

## 3. Results: replay over recorded pull-request runs

**Data.** Every `experiments` run created from 2026-12-12 to 2026-12-16 16:00 UTC (436 runs) and
its jobs; for the 314 pull-request runs whose `discover` job succeeded, the discover log (BASE,
HEAD, the recorded selection). This covers the #658 baseline window (123 completed runs here,
120 in the baseline; the baseline's pinned PRs are inside it), one day before it, and the runs
after its pin up to the base of this branch. 93 branches, 314 distinct heads, 209 completed
(success/failure) runs; 105 were cancelled by a newer push. Every head was fetched; nothing was
unavailable for these runs. Raw data: `data/raw.tar.gz` (jobs reduced to the fields read, discover
logs reduced to the lines read), `data/replay.*.jsonl.gz`, `data/per_run.csv`, `data/summary.json`.

**(a) vs re-run.** Re-running the head commit's own `experiments-matrix.py` on the head tree
reproduced the recorded CI selection in 312 of 314 runs. The 2 differences are both "select
everything" runs in which the head tree holds one experiment more than the merge tree that CI
read (main had archived it meanwhile): expected, since CI checks out the merge commit.

### 3.1 False negatives (primary criterion)

| | Runs | Result |
|---|---|---|
| Runs with a failed job other than the `experiments` aggregate | 34 | 1191 failed jobs |
| … in which select.py selected everything (toolchain survey, workflow, unclassified paths) | 28 | no miss possible |
| … `placement report` (always selected) | 2 | selected |
| … `check (assumed-ops)` on place-assumed-core, `check (wgsl-let-barrier)` | 2 | selected |
| … **`generation` on float-model-bridge** (runs 49513645948, 49520527503) | 2 | **not selected, in both modes** |

So, under the pre-registered literal criterion, **there are 2 false negatives, and H(a) is
refuted as stated.**

Adjudication, which I report next to the literal result and do not substitute for it:

- float-model-bridge changed 17 paths, all under the new `experiments/float32-model-bridge/` and
  its `governance/units/` record. No file of `tests/generation` reads or imports any of them.
- All five `generation` failures in the data, on four unrelated PRs (binary32-to-evident,
  ci-archive-selection, retire-evident-kernels, float-model-bridge ×2), fail in
  `FAIL: 8. cargo test of expected/ …` in **the same step-8 grep family** of
  `tests/generation/check.sh`, but not with the same message (`data/raw.tar.gz`:
  `raw/failed/*.log`, 80-line tails):
  - job 152458529323 (float-model-bridge, run 49520527503): `out/cargo-hack-all.log: no line of
    the GPU test` (the xorshift32 grep, check.sh line 506);
  - jobs 152434588245 (float-model-bridge, run 49513645948) and 152460178971: `… no line of the
    GPU test of fixture::guarded_div::guarded_div_rem`; 152436321891: `… of
    fixture::array_state::array_state_next`; 152516066150: `… of
    fixture::array_state::array_state_advance` (the per-function grep, line 511).
- Cause: stderr GPU-skip lines interleaved into the test lines that step 8 greps for is
  **observed in 1 log (152458529323) and inferred in the other 4**, whose tails do not show it.
  12 other heads of float-model-bridge passed `generation` with the same change (2 more were
  cancelled).
- Classification, as far as this evidence goes: the two misses are **probably** a
  nondeterministic check failing on a change it does not read, not a regression the selector
  failed to route. That the step is order-dependent is shown for one failure only. **The 2
  literal false negatives stand as the pre-registered result.** If the classification is right,
  a selector that skips such a job makes the PR green where the full run would have been red by
  chance: it hides the flake from the PR, while main, where every job runs, still shows it.

Excluding these two, no failed job was outside the selection. That is *tested* on 34 failing
runs, most of which selected everything, so the replay has little power to show safety; the
controls carry that weight.

### 3.2 Job-minutes (secondary criterion)

Estimated runner job-minutes over the 209 completed runs (cost model in `summarize.py`: a
group's time split evenly over its members; a job a variant would add is costed at its median
in the same era).

| Variant | Job-minutes | vs full | vs experiments-matrix.py |
|---|---|---|---|
| full run (every job of the head tree) | 34,236 | — | — |
| experiments-matrix.py, as recorded in CI | 27,173 | −20.6% | — |
| select.py strict | 23,173 | −32.3% | −14.7% (median per run 0.1%) |
| select.py precise | 22,610 | −34.0% | **−16.8%** (median per run 0.2%, mean 26.5%) |

Current era only (runs after check groups, #631; 109 runs): precise vs the matrix −20.0% total,
**median −15.4%** per run; vs full −42.4%. After the #658 pin (60 runs): −15.3% total, median
−14.4%.

Pre-registered rule (§1, criterion 2): "refuted if the median … is below 10%, and the total …
is below 10%". The sentence has two readings, and the result differs between them:

- **Conjunctive** (refuted only when both are below 10%): the total is 16.8%, so H(b) is **not
  refuted**.
- **Disjunctive** (refuted when either is below 10%): the median over all runs is 0.2%, so
  H(b) is **refuted**.

The text does not settle which was meant, so both are reported. The current-era split above
(109 runs, median 15.4%) and the window split are **post-hoc analysis**, chosen after seeing
the data, and do not count towards the pre-registered criterion.

Where the saving comes from (precise vs matrix, 4,563 job-minutes), by the reason the matrix
gave for its own selection (disjoint rows; `summary.json`, key `precise_vs_matrix_by_matrix_reason`):

| The matrix selected … because of | Runs | Matrix job-min | Saved by precise |
|---|---|---|---|
| everything: a deleted experiment directory (archive/move PRs; the script of that time) | 13 | 2,741 | 1,851 |
| everything: a path under `tests/` | 17 | 1,659 | 774 |
| some or none | 58 | 946 | 556 (suite jobs) |
| everything: `Evidentc.lean` (module moves) | 33 | 4,133 | 459 |
| everything: `scripts/` | 11 | 1,835 | 346 |
| everything: `acceptance/`, `crates/` | 2 | 499 | 445 |
| everything: `Evidentc/` | 32 | 8,842 | 132 |
| everything: `.github/`, toolchain, Lake files, `.agents/`, `.gitignore`, other | 43 | 6,518 | 0 |

Across all rows, suite jobs that would not run (library, ir-fuzz, graph-generators, …, which
today run on every event) account for 925 job-minutes, and **import precision alone (strict −
precise) for 563, 2.1% of the matrix's minutes.** Note the deleted-directory row: the matrix at
those commits selected everything for a removal; the current script selects only what still
names the removed directory, so part of that row is already recovered on main. That row is
41% of the saving. If the current script recovers all of it, the matrix's cost falls to
27,173 − 1,851 = 25,322 job-minutes and the saving of precise to 4,563 − 1,851 = 2,712, which is
**10.7%**, at the 10% threshold. How much the current script actually recovers was not
measured (the replay runs each head's own script).

Selections that select everything: 82 of 209 runs, first cause `.github/workflows` 22,
`lean-toolchain` 16 (the Lean upgrade survey), `.agents/` 10, `tests/` 10, `scripts/` 7,
`.gitignore` 6. Selector run time: median 7.9 s, max 15.6 s per head (two `git archive`s and
two graphs), against the 5-minute limit of the discover job.

**Why import precision buys little.** 24 of the 28 experiments, and 4 of the 5 suites other
than `library` that build against evidentc, import the root module `Evidentc`, which imports
every module. In precise mode, at HEAD, 114 of the 117 shared modules are read by 30 to 34 of
the 35 jobs (77 of them by exactly 30); only the 3 deprecated-alias modules of `EvidentStd`
are read by fewer (2). Module-level selection pays only once experiments import the modules they
use instead of the root.

## 4. Results: injected changes (negative controls)

Base `aea8c83` (= `298993e` plus this directory); commits are scratch and on no branch
(`data/controls.json` holds their SHAs). The oracle is **only partly independent** of
select.py. Its import edges come from Lean's own header parser, its script readers from `grep`
(documents excluded), and the fixed rules "toolchain / root Lake file / unknown path:
everything". But it was written by the same author with the same model: it extracts the jobs
from the workflow and resolves module → file along the lakefile requires in the same way as
select.py. A mistake shared by both (for example, a job the workflow runs that neither
extracts, or a resolution rule Lake does not follow) would not show here. "Sel/miss" counts jobs selected / oracle jobs missed (universe 38 jobs).

| Control | Oracle precise/strict | precise sel/miss | strict sel/miss | broken: drop transitive | broken: U selects nothing | broken: no merge-base graph |
|---|---|---|---|---|---|---|
| axiom + theorem injected in `Evidentc/Ir/Rename.lean` (reached transitively) | 28/33 | 36/0 | 37/0 | **27 missed** | 0 | 0 |
| axiom + theorem injected in `std/Evident/Verification/Assurance.lean` | 31/35 | 35/0 | 38/0 | **28 missed** | 0 | 0 |
| stale root `lake-manifest.json` | 38/38 | 38/0 | 38/0 | 0 | 0 | 0 |
| stale `experiments/two-sum/lake-manifest.json` | 4/4 | 9/0 | 9/0 | 0 | 0 | 0 |
| root `lean-toolchain` bump | 38/38 | 38/0 | 38/0 | 0 | 0 | 0 |
| `experiments/fixed-point/lean-toolchain` bump | 3/3 | 11/0 | 11/0 | 0 | 0 | 0 |
| new file `weird/place/odd.cfg` | 38/38 | 38/0 | 38/0 | 0 | **34 missed** | 0 |
| new file `.agents/notes.txt` | 38/38 | 38/0 | 38/0 | 0 | **34 missed** | 0 |
| new file `experiments/stray.txt` | 38/38 | 38/0 | 38/0 | 0 | **34 missed** | 0 |
| new file `Evidentc/notes.txt` | 38/38 | 38/0 | 38/0 | 0 | **34 missed** | 0 |
| `scripts/cost-check.py` changed | 11/11 | 22/0 | 22/0 | 0 | 0 | 0 |
| `scripts/f32_results.rs` changed | 12/12 | 22/0 | 22/0 | 0 | 0 | 0 |
| `scripts/check-generated.sh` changed | 20/20 | 26/**1** | 26/**1** | 1 | 1 | 1 |
| `scripts/check-axioms.py` changed (run by the workflow: everything) | 34/34 | 38/0 | 38/0 | 0 | 0 | 0 |
| module renamed `Ir/Rename.lean` → `Ir/Rename2.lean`, importers not updated | 28/33 | 36/0 | 37/0 | **27 missed** | 0 | 0 |
| module deleted `std/Evident/Verification/Contract.lean` | 28/34 | 34/0 | 38/0 | **25 missed** | 0 | 0 |
| library axiom shard edited | 1/1 | 5/0 | 5/0 | 0 | 0 | 0 |
| `experiments/two-sum/check_vectors.py` changed | 5/5 | 9/0 | 9/0 | 0 | 0 | 0 |

- **One miss, adjudicated as an oracle false alarm:** for `scripts/check-generated.sh` the oracle
  names `ir-fuzz`, because the docstring of `tests/ir-fuzz/compile.py` (line 12) mentions the
  script in prose ("a full build, as scripts/check-generated.sh does"). compile.py runs rustc
  and naga itself and never opens the script; select.py deliberately drops Python docstrings.
  A first oracle version also flagged two README mentions; documents were then excluded from
  the oracle's grep, and both of those flags disappeared.
- **The controls are live.** Dropping import edges out of shared modules misses 25–28 jobs on
  four controls; making unclassified paths select nothing misses 34 jobs on four controls.
- **Not live: the "no merge-base graph" fault.** It missed nothing, because an importer of a
  deleted or renamed module still holds an import that resolves to no file in the head tree,
  which marks it as reading everything. The base graph is therefore redundant for Lean modules
  today; its contribution is not demonstrated by these controls.
- Over-selection relative to the oracle comes from E2 (a required experiment package is read
  whole), from path mentions inside Lean string literals (prose such as "experiments/fixed-point"
  in a manifest string), and in precise mode from 4 jobs that require a package importing the
  module.

## 5. Verification of the instrument

- Import parser: identical import lists to `lean --deps-json` on all 424 `.lean` files of HEAD
  and all 841 of `2f6d532` (2026-12-12, 97 experiments); a mutant parser keeping only the first
  import differs on 212 files (`data/check_imports.txt`).
- Recorded vs re-run matrix selection: 312/314 equal, 2 explained (§3).
- Order: the selector, the replay driver and §1 were committed (`aea8c83`) before the replay
  and the controls were run. Before that commit only a 3-run smoke test of the driver was run;
  its output was discarded. Changes after it: the replay driver's parsing of pre-#631 matrix
  output, the summary script, and the oracle's grep (documents excluded, §4). select.py is
  unchanged since `aea8c83`.
- Reproducibility, stated exactly:
  - **Offline, from the committed data:** `python3 -P summarize.py` regenerates
    `summary.json` (including the reason breakdown of §3.2, key `precise_vs_matrix_by_matrix_reason`)
    and `per_run.csv` from `data/replay.*.jsonl.gz`.
  - **Needs the git objects of the replayed heads (network, once, via `fetch.sh`):** the replay
    itself (`replay.py`), which reads the commits with `git archive`.
  - **Needs `lean` of `lean-toolchain` on PATH (header parsing only):** `check_imports.py`
    (both trees, HEAD and `2f6d532`) and `controls.py`.
  - `bash run.sh` runs all of these in order. `fetch.sh` fetches the runs, jobs, discover logs,
    the tails of the failed `generation` job logs, and the head commits; its output is not
    byte-identical to `data/raw.tar.gz`, whose job and log files were reduced afterwards to the
    fields and lines that are read.
  - Branch names that started with `claude/` are replaced by `branch-<hash8>` in the committed
    data.

Environment: Linux x86_64, Python 3.13.18, git 2.43.0, Lean 4.36.0 (header parsing only), gh
2.89.0. Repository base `298993e`; research commit `aea8c83` and later on branch
`research/selector-shadow`.

## 6. Classification (assurance vocabulary)

| Claim | Status |
|---|---|
| select.py's import parser equals Lean's header parser on two trees | tested |
| No change-attributable false negative on 34 failing replayed runs | tested (weak: 28 of them selected everything) |
| Literal FN criterion on the replay | **refuted** (2 misses, both in `generation` step 8; flaky observed in 1 log, inferred in the others) |
| No false negative on 18 injected changes, against the oracle | tested (one oracle false alarm, adjudicated by reading) |
| Controls detect broken selectors (drop transitive edges, unclassified → nothing) | tested |
| Merge-base graph needed for deleted/renamed modules | unknown (its fault control is not live) |
| Savings: 16.8% of the matrix's job-minutes in total (median per run 0.2%) | tested, under the cost model (an estimate) |
| H(b) | not refuted under the conjunctive reading of §1, refuted under the disjunctive one |
| Savings in the current era: median 15.4% per run (109 runs) | post-hoc analysis, not pre-registered |
| Savings without the deleted-directory row: 10.7% | estimate; how much the current script recovers was not measured |
| A1: a failure of the whole-library build in any job is also a failure of `library` | assumed (same command and tree; not tested here) |
| Selection is complete for every unseen kind of change | unknown; "no miss observed" is not a proof |

## 7. Limitations

- **Symbolic links are a known gap (latent).** select.py reads a link's target content through
  the extracted tree but adds no edge to the target path, and it does not mark the link as
  reading everything. Reproduced on scratch commits: with
  `experiments/two-sum/linked-cost.json -> ../fixed-point/cost.json` added, a change to
  `experiments/fixed-point/cost.json` does not select two-sum, while `experiments-matrix.py`
  marks any experiment with a link as depending on every experiment. So README §2's "never less
  cautious" holds for text patterns, not for links. No tracked link exists today. Fix
  (not applied, because select.py is pre-registered): treat a tree entry of mode 120000 as wide.

- **A1 is an assumption.** The precise mode's extra 2.1% rests on it. The library job runs the
  build under `scripts/lean-mem.py`'s bound and the experiments do not, which only makes the
  library job stricter; timeouts and runner differences are not covered.
- **Cost model.** Group time is split evenly; deselecting `library` also removes the shared
  build cache the check jobs restore, which the model ignores (they would build or restore from
  main); queue time and wall-clock are not modelled.
- **Evidence consumers.** `placement-report` reads the evidence that every job uploads. A
  narrower selection changes what it can assess (already true for experiments the matrix skips);
  how to reuse earlier evidence is #661, out of scope here.
- **Tree.** CI reads the merge commit; the selector and the re-run read the head commit. Their
  universes differ when main has moved (2 runs).
- **Scope.** Only `experiments.yml`. The other workflows keep their own path filters.
- **Text edges are heuristics.** Paths built at run time beyond the `UNRESOLVED` patterns would
  be missed; the mitigation is that any such pattern makes the job read everything, as in the
  current script.
- **History.** Runs before 2026-12-12 were not replayed; no log needed for these runs was
  missing. Failures in the window are few and concentrated (the Lean survey).

## 8. Recommendation

1. Do not adopt module-level (precise) selection now: it adds 2.1% of the saving and rests on
   A1. Its value depends on experiments importing specific modules instead of `Evidentc`.
2. The parts with real saving are rules the current script could take without the graph:
   selecting suite jobs by what they read (instead of on every event), routing `tests/<suite>`
   changes to that suite and its readers, and removal handling (already improved in the current
   script). Each is a change to a protected file and needs separate approval.
3. Fix or quarantine the order-dependent grep of `tests/generation` step 8 first: under any
   selection it turns a flake into a hidden flake on PRs.
4. If adopted at all, keep a full run on main and on a schedule, and run the selector in shadow
   beside the full PR run for a further period, counting misses against that full run.
