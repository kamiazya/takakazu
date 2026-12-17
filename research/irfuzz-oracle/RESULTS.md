# An execution oracle for tests/ir-fuzz: results

Research record of issue #706 and its revised pre-registration (the revision comment governs
where the two differ). Not for merging as is; whether the oracle becomes part of ir-fuzz is a
separate decision.

**Against the issue's "Done when" (read this first):**

- **The unmutated tree does not pass.** Five per-construct minima (at least 200 executed programs
  each) are not met at seeds 1–3: `/`, `<<`, `>>`, `-` and `rotl` (see Baseline). The thresholds
  were not lowered, so the oracle run fails on the baseline.
- **CI time was not measured.** The oracle runs only with `--oracle`, which no CI job passes. The
  wall time below is from this machine.
- **The mutant comparison covers only the mutants that were run.** The WGSL mutants (w01–w08) were not run.

Everything else in "Done when" is recorded below: per-outcome counts, mutant results against the
predictions, and what was not verified.

## Pins

- Base: `c47bd75` (origin/main), with the uncommitted changes of `tests/ir-fuzz/` described
  below (`Main.lean`, `compile.py`, `check.sh`, `README.md`).
- Mutant patches: branch `research/irfuzz-power` (PR #697) at `f8bf873`,
  `research/irfuzz-power/mutants/*.patch`; every patch used here applied cleanly on `c47bd75`
  (`results/build.tsv`, column `apply`).
- Environment: Linux 6.18, 4 cores, shared with another Lean build that ran during the whole
  measurement; Lean 4.36.0, rustc 1.97.0 (CI pins 1.97.1), naga-cli 30.0.2, Python 3.13.18.

## What was built

- `fuzz --oracle OUT COUNT SEED` (`Main.lean`) writes the same programs as `fuzz OUT COUNT SEED`
  and, for every `u32` program in scope (`prog_*`, `arr_*`, `inpl_*`, `hp_*` and their rewrites
  `rw_*`), `OUT/oracle/NAME.vec`: the words of `Program.eval` / `ArrayProgram.eval` of the
  program as generated (before rewriting and printing; a rewrite gets the vectors of the program
  it rewrites), in decimal by `Nat` printing, with the arguments in the order of the IR's
  parameter list. `OUT/oracle/manifest.tsv` lists every program in scope with its status
  (`run`, `checker-refusal`, `evaluator-refusal`) and the constructs it runs.
- Tuples: the 7 rotations of `0, 1, 31, 32, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF` (tag `b`: each
  position takes each word, `0` and `0x80000000` included, and the positions differ), the 7
  tuples with one of those words in every position (tag `e`, kept, not counted as boundary
  tuples), and 8 tuples from a stream of its own (tag `r`), seeded from the generator's state
  XOR a constant, as `genPoly`'s stream is. A tuple already listed is dropped (so a one-parameter
  program has 7 + 8 tuples).
- `compile.py run DIR`: batches of 50 with a generated `main`, rustc `--cap-lints warn
  -C overflow-checks=on -C opt-level=0`, each program's calls under `catch_unwind`, a 10 s
  timeout per process; on a timeout or crash the running program fails and the batch restarts
  at the next program. A batch that rustc rejects is type-checked program by program
  (`--emit=metadata`), each program failing alone is a compile failure, the rest is built and run
  again (one program at a time if that fails too). Outcomes per program in
  `DIR/oracle/outcomes.tsv`; enumeration: every manifest entry and every in-scope `.rs` file has
  one outcome, and every round has its four base names in the manifest.
- `compile.py controls DIR`: 50 programs that the run passed, the 25th changed.
- `check.sh --oracle`: every default step, with `fuzz --oracle` instead of `fuzz`, then
  `compile.py run` (minimums 6000 programs, 60000 vectors, 200 per construct) and
  `compile.py controls` (run even if `run` failed, so that the report is complete; the script
  still exits nonzero). The default and `--exhaustive` paths run the same commands as before.

## Default path unchanged (tested)

`fuzz out 8000 1` (default) and `fuzz --oracle out 8000 1` from the same binary: identical
standard output and identical `.rs`/`.wgsl` files (41192 files, `diff -rq` excluding the oracle
directories). A test on one seed, not a proof. An independent review repeated the comparison, and it was run again for the record, at
400 rounds, seed 7 (`fuzz x 400 7` against `fuzz --oracle x 400 7`, `diff -rq -x oracle`): identical stdout, no
difference in 2070 files; the command and output are in `results/default-path-400-7.txt`. The code reads the
generator state without advancing it: the oracle's inputs come from a separate state, derived only when
`--oracle` is set. Generation time: 309 s default, 314 s with
`--oracle` (different load; not a controlled comparison).

## Baseline (unmutated tree, `bash tests/ir-fuzz/check.sh --oracle`, 8000 rounds, seed 1)

`results/baseline-check.log` (timestamps in seconds). **check.sh --oracle fails: the
pre-registered per-construct minimum is not met for five of seven constructs.** Not lowered.

| quantity | value | minimum | met |
|---|---|---|---|
| passed | 15985 | | |
| mismatch / exec-failure / compile-failure / evaluator-refusal / missing | 0 / 0 / 0 / 0 / 0 | 0 | yes |
| checker-refusal | 23650 | | |
| skipped (f32, indexed) | 4611 | | |
| executed programs | 15985 | 6000 | yes |
| executed vectors | 349122 (boundary 111895, all equal 110502, random 126725) | 60000 | yes |
| programs with `/` | 90 | 200 | **no** |
| with `<<` by an expression | 62 (any `<<`: 164) | 200 | **no** |
| with `>>` by an expression | 78 (any `>>`: 172) | 200 | **no** |
| with `-` | 82 | 200 | **no** |
| with `rotl` | 124 | 200 | **no** |
| with `select` | 318 | 200 | yes |
| with a loop of count ≥ 1 | 3558 | 200 | yes |

Per kind (passed): `prog` 171, `rw_prog` 43, `arr` 134, `rw_arr` 74, `inpl` 45, `rw_inpl` 20,
`hp` 8000, `rw_hp` 7498. The executed population is 97% polynomial programs (`hp`, `rw_hp`),
which contain no `/`, shift, `-`, `rotl` or `select`; the general `u32` programs are accepted by
the checks in about 2% of rounds (`prog` 171, `arr` 134 of 8000). The constructs are counted
only where they run (outside loops of count 0); the existing step's own count, which counts
every occurrence in accepted `prog`/`arr`, gives `/` 52, `<<` by an expression 36, `>>` 49,
`-` 57 (`results/baseline-accepted.txt`), so the shortfall does not come from that choice.

Negative controls (50 passed programs, `arr_2536` changed), all as expected:

| control | outcome of the changed program | other 49 |
|---|---|---|
| flipped expected word | mismatch (1 of 22 vectors) | passed |
| `panic!` mid-batch | exec-failure (panic: negative control) | passed |
| deleted call | missing | passed |
| infinite loop | exec-failure (timeout, 10 s) | passed |

Seeds 2 and 3 of the base, through `eval-one.sh` (whose seed-1 counts equal those of
`check.sh`): 16009 and 15974 programs passed, no failure, and the same five constructs below
200 (`results/base.s2.log`, `base.s3.log`).

### Wall time (this machine, not CI)

`check.sh --oracle` end to end: 607 s. Steps: root `lake build` 205 s (from an empty `.lake`),
memory-bound steps 34 s, generator build 2 s, teeth 1 s, generation with `--oracle` 314 s,
`compile.py check` 7 s, `compile.py run` 31 s, controls 13 s (10 s of it the timeout control).
The oracle adds about 44 s plus whatever `--oracle` adds to the generation (5 s here, within the
noise of the shared machine). The CI time was **not** measured (no workflow change and no push
were in scope).

## Mutants (8000 rounds; `eval-one.sh`)

Kill criterion (revision, item 1): killed if at least one mismatch, execution failure or
compile failure on an accepted program; "by a wrong value" if at least one mismatch. The
minimum counts fail on every run, the base included, so they are not counted as kills.
"Existing steps" is the verdict of the steps that check.sh runs without the oracle (teeth,
generator, `compile.py check`, minimum counts 10), measured in the same run. Builds: the
`#guard`s that fail are turned into `#eval`, file by file, as #697's `run.sh` did
(`results/build.tsv`); the build results agree with #697's `build.tsv` for every mutant run here.

Per seed (s1; s2; s3). Oracle columns: mismatch / exec-failure / compile-failure /
evaluator-refusal; "missing" was 0 in every run. Full counts (passed, checker refusals,
skipped) in `results/summary.md`; seconds per step in `results/ID.sSEED`.

| id | existing steps (s1; s2; s3) | oracle (s1; s2; s3) | oracle verdict |
|---|---|---|---|
| base | survived; survived; survived | 0/0/0/0; 0/0/0/0; 0/0/0/0 | - |
| r01-add-token | survived ×3 | 0/0/0/0 ×3 | survived ×3 |
| r02-wrapping-sub-as-add | survived ×3 | 64/0/0/0; 90/0/0/0; 93/0/0/0 | killed by a wrong value ×3 |
| r03-rotate-right | survived ×3 | 84/0/0/0; 93/0/0/0; 59/0/0/0 | killed by a wrong value ×3 |
| r04-lit-u64 | killed (compile); not run; not run | 0/0/15915/0 | killed (compile failures) at s1 |
| r05-no-bin-parens | killed (compile) ×3 | 80/47/0/0; 78/40/0/0; 98/31/0/0 | killed, execution failures and wrong values ×3 |
| r06-no-semicolon | killed (compile); not run; not run | 0/0/5490/0 | killed (compile failures) at s1 |
| r07-if-branches-swapped | survived ×3 | 232/48/0/0; 188/53/0/0; 218/43/0/0 | killed, execution failures and wrong values ×3 |
| r08-method-args-swapped | killed (compile) ×3 | 144/19/0/0; 179/32/0/0; 129/20/0/0 | killed by a wrong value ×3 (and execution failures) |
| r09-as-f64 | killed (compile) ×3 | 0/0/0/0 ×3 | survived ×3 (f32 only) |
| r10-for-inclusive | survived ×3 | 5377/0/0/0; 5195/0/0/0; 5349/0/0/0 | killed by a wrong value ×3 |
| r11-param-separator | survived ×3 | 0/0/0/0 ×3 | survived ×3 |
| c01-self-assign | killed (compile, `prog_4194`); killed (compile, `rw_prog_7296`); survived | 0/0/0/0 ×3 | survived ×3 |
| c02-live-end | killed (compile) ×3 | 0/0/0/0 ×3 | survived ×3 |
| c03-assign-immutable | killed (teeth generator) ×3 | 0/0/0/185; 0/0/0/159; 0/0/8/146 | not killed at s1, s2 (the run fails on evaluator refusals); killed (8 compile failures) at s3 |
| c04-counter-mutable | survived ×3 (builds with guards on) | 0/0/0/0 ×3 | survived ×3 |
| c05-cmp-lint | killed (compile) ×3 | 0/0/0/0 ×3 | survived ×3 |
| c06-rem-zero | not reached: 12 proof errors with guards off | - | not reached |
| c07-keyword-dyn | survived ×3 | 0/0/0/0 ×3 | survived ×3 |
| l01-sub-as-add | not reached: build fails (3 errors, 1 a proof) | - | not reached |
| l02-f32-sub-as-add | not reached: build fails (4 errors, 1 a proof) | - | not reached |

r05's execution failures are `attempt to shift left/right with overflow`; r07's are
`attempt to divide by zero` / `calculate the remainder with a divisor of zero` (the swapped
divisor guard). r10's wrong values are almost all in `hp_*`/`rw_hp_*` (loops of count 1 or 2 that
run one more time). c03's evaluator refusals: the mutated check accepts assignments to
immutable names, which `eval` refuses; at s3, 8 such programs also reach rustc, which rejects
them.

### Against the prediction (revision, item 6)

| mutants | prediction | result | agrees |
|---|---|---|---|
| r02, r03, r08 | killed by a wrong value | killed by a wrong value at s1–s3 (r08 also has execution failures) | yes |
| r05, r07 | killed (execution failure expected) | killed at s1–s3 with execution failures (overflowing shift; division by zero), and also more mismatches than execution failures | yes (the mismatches were not predicted) |
| r10 | recorded either way | killed by a wrong value at s1–s3 | not a prediction |
| r04, r06, r09 | still killed (as in #697) | existing steps kill (r04, r06 at s1 only; r09 at s1–s3); the oracle kills r04 and r06 by compile failures, not r09 (f32) | yes |
| w03, w05 | still killed (as in #697) | **not run** | not checked |
| c02, c05 | still killed (as in #697) | existing steps kill at s1–s3; the oracle does not (lint matters, outside `--cap-lints warn`) | yes |
| c03 | still killed (as in #697) | existing steps kill (the teeth generator) at s1–s3; the oracle run fails on evaluator refusals at s1–s3, and kills by the criterion only at s3 | yes |
| l01, l02, c06 | killed by the proofs before the fuzz | the build fails with proof errors, as in #697 | yes |
| r01 | survives (f32) | survives existing steps and oracle, s1–s3 | yes |
| w01, w02, w04, w07 | unchanged from #697 | **not run** | not checked |
| w06, c07 | survive (generator gaps) | c07 survives s1–s3; w06 **not run** | c07 yes; w06 not checked |
| r11, w08 | survive (equivalent controls) | r11 survives s1–s3; w08 **not run** | r11 yes; w08 not checked |
| c04 | unchanged (probably equivalent) | builds with guards on; survives existing steps and oracle s1–s3, as in #697 | yes |
| c01 | unchanged (lint matter) | existing steps kill at s1 (`prog_4194`) and s2 (`rw_prog_7296`), not s3, the same programs and pattern as #697; the oracle does not kill | yes |

Among the mutants that were run, no prediction disagrees with its result (w01–w08 were not run). Of the four semantic printer
survivors of #697 named in the issue (r02, r03, r07, r10), the oracle kills all four at seeds
1–3, and kills r05 and r08 through execution failures or wrong values rather than only through a
lint or diagnostic. This is a test on three seeds of 8000 rounds and 20 hand-written mutants,
not a measure of the defects it would find in general.

## Deviations from the plan, with reasons

- **Compile-failure rebuild**: the plan says a failing batch is rebuilt one program at a time.
  Here each program of a failing batch is type-checked alone (`rustc --emit=metadata`, no
  linking); those that fail are compile failures, and the others are built and run again as one
  batch, or one at a time if that batch still fails. Reason: a full per-program build of the
  ~16000 programs of r04 would take tens of minutes more. Every program still gets its own
  outcome. Errors that only appear in code generation would fall to the one-at-a-time step.
- **`<<` and `>>` minimums** were applied to shifts by an expression (the stricter reading,
  matching the existing counters); the counts of any shift (164, 172) are below 200 too, so the
  verdict does not depend on the reading.
- **Constructs counted where they run** (outside loops of count 0), and "a loop with a count of
  at least 1" is a top-level loop of count ≥ 1. A choice made in the implementation, not
  pre-registered.
- **No per-kind minimum of vectors** (the issue body mentions one; the revision fixed only the
  totals and the per-construct minimum). Per-kind counts are reported, not enforced.
- **Timeout 10 s** per process run of a batch; not pre-registered. The programs run in
  milliseconds.
- **Duplicate tuples dropped**, so one-parameter programs have 15 tuples, not 22.
- **Mutants were not run through `check.sh` end to end**: `eval-one.sh` runs the fuzz steps of
  `check.sh --oracle` after its builds, and runs the oracle even when an existing step failed
  (when the generator ran), to record both verdicts. The root `lake build` and the memory-bound
  steps were not run per mutant.
- **Seeds 2 and 3 were not run for r04 and r06** (time: their seed-1 runs took 18 and 15
  minutes, killed by 15915 and 5490 compile failures). c06, l01, l02 do not build (proof
  errors), so no seed applies. The WGSL mutants w01–w08 were not run: the oracle runs only Rust
  on CPU, and the task covered the Rust-side and checker/lowering patches; their "unchanged
  from #697" prediction is therefore **not checked**.
- `run-mutants.sh` was edited (it now also replaces the repository path in the logs) while its
  build phase ran; that phase finished every build (every row of `build.tsv`, matching #697's).
  No committed log contains a scratch or repository path (checked with grep).
- The base was measured at seeds 2 and 3 too: 16009 and 15974 programs passed, 0 failures;
  per-construct counts again below 200 for `/`, `<<`/`>>` by an expression, `-` and `rotl`
  (s2: 95, 49, 67, 111, 118; s3: 92, 75, 56, 111, 80).

## Not verified

- CI time, and the behaviour on CI's rustc 1.97.1.
- That accepted programs always have a value under `eval` (no theorem found; the oracle counts
  `none` as an evaluator refusal). On the base, 0 refusals at seeds 1–3; c03 shows that a
  checker that accepts more makes `eval` refuse.
- `toRust_eval` covers the target AST, not the printed text; the oracle tests the text on
  finitely many programs and tuples, three seeds. Survival of a mutant here is not equivalence.
- Independence: the expected words depend on the IR's `eval`; a fault in `eval` shared with the
  lowering's intent would not be seen.
- The generator's acceptance rate limits the constructs that the oracle exercises; the
  per-construct minimum is not met at 8000 rounds. Whether more rounds, or a generator change,
  would meet it was not tried.
- WGSL mutants; `tests/gpu-conformance`; `tests/generation`.

## Files

- `eval-one.sh`, `run-mutants.sh`, `summarize.py`: the commands (below).
- `results/build.tsv`, `results/build-*.log`: builds of the mutants.
- `results/ID.sSEED`: verdict line; `.log`: output; `.outcomes`: the oracle's non-passing
  outcomes (gzipped when large).
- `results/baseline-check.log`, `results/baseline-accepted.txt`: the baseline `check.sh --oracle`.
- `results/summary.md`: `summarize.py`'s table.

## Commands

```sh
export PATH=$HOME/.elan/bin:$PATH
bash tests/ir-fuzz/check.sh --oracle                         # baseline
S=$SCRATCH
bash research/irfuzz-oracle/run-mutants.sh $S prepare
bash research/irfuzz-oracle/run-mutants.sh $S build base r01-add-token ... l02-f32-sub-as-add
bash research/irfuzz-oracle/run-mutants.sh $S eval 1 r01-add-token+noguard ...   # likewise 2, 3
python3 -I research/irfuzz-oracle/summarize.py > research/irfuzz-oracle/results/summary.md
```
