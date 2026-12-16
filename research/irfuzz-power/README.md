# Detection power of tests/ir-fuzz (mutation study)

Research record, not for merging. Question: how many plausible bugs in the code that
`tests/ir-fuzz` guards does it actually detect?

## Hypothesis, criteria, refutation (written before measuring)

`tests/ir-fuzz` checks *acceptance*: every program that the IR checks accept must compile
with `rustc -D warnings` and validate with naga, and a set of minimum counts must be reached.
It does not run the printed code and compare its values with the IR.

**Hypothesis H.** At 8000 rounds from the fixed seed 1 (the pull-request mode of
`check.sh`), ir-fuzz kills printer mutants that break syntax or types, but misses a
substantial share of *semantic* mutants (wrong operator, swapped arguments, off-by-one
loops) because those still compile and validate.

**Criteria.**

- A mutant is *killed by ir-fuzz* if one of the fuzz steps of `check.sh` fails on it: the teeth,
  the generator (it throws, e.g. when a rewrite is not checked), `compile.py check`, or a
  minimum count.
- A mutant is *killed by the build* if `lake build` of `tests/ir-fuzz` (the generator and every
  module it imports, with their `#guard` tests and proofs) fails. That is a step of `check.sh`
  too, but it is not the fuzz; it is reported apart. If only `#guard` tests fail, the mutant
  is built again with the `#guard`s of the mutated file turned into `#eval`s, to measure the
  fuzz alone (variant `+noguard`).
  *Deviation from this plan (decided during the build phase, before any fuzz run):* turning
  off the guards of the mutated file alone was not enough for most printer mutants, since
  guards in downstream files compare the printed text too. `run.sh` therefore turns off the
  failing guards of every file whose guards fail, rebuilding up to six times, as long as
  every build error is a failing guard (`results/build.tsv` gives the number of file edits).
- Semantic mutant classes: `printer-semantic`, `lowering-semantic`. Syntax/type classes:
  `printer-syntax`, `printer-type`, `printer-precedence` is reported apart (it can be either).
- H is **refuted** if the fuzz-alone kill rate of the semantic printer mutants that reach the
  fuzz is at least that of the syntax/type mutants minus 20 percentage points.
- H is **supported** if at least half of the semantic printer mutants that reach the fuzz
  survive 8000 rounds from seed 1 *and* seeds 2, 3 and 24000 rounds from seed 1, while the
  syntax/type mutants are killed.

**Controls.**

- Baseline: the unmutated tree, through the same commands, must pass (observed, not assumed).
- Blatant control: `r06-no-semicolon` (a `let mut` without its `;`) must be killed by the fuzz.
- Equivalent controls: `w08-f32-suffix` (a suffix the WGSL printer never uses) and
  `r11-param-separator` (`,` without a space between Rust parameters) do not change what the
  code means; they must survive the fuzz (they may still be killed by a `#guard`, which
  compares text).

## Method

- Base revision: `298993e` (origin/main at the time). Each mutant is one exact text
  substitution in product code, written as a patch under `mutants/` by `make-mutants.py`
  (`mutants/index.tsv` lists class, file and intent). Product code was changed only in a
  scratch copy (`git archive 298993e`), never in this branch.
- `run.sh SCRATCH` reproduces everything (phases `prepare build fuzz extra fragile summary`;
  `LONG=...` limits the 24000-round run; this study used
  `LONG="base w06-neg-no-parens+noguard c04-counter-mutable"` to stay within the time budget).
  `eval-one.sh` runs, for one fuzz binary, the fuzz steps of `tests/ir-fuzz/check.sh` in its
  order: teeth, `fuzz OUT ROUNDS SEED`, `compile.py check` (the suite's own, unmodified), and
  the minimum counts (10, the pull-request value).
- Not replicated per mutant: `check.sh`'s root `lake build` of the whole library and its
  memory-bound steps (`mixHiRewritten` under 3 GiB, and the `decide +kernel` control). The build
  column below is `lake build` of `tests/ir-fuzz` (every module the generator imports).
- Seeds: `fuzz` takes the seed on the command line; no code was changed to vary it.
- Environment: Linux 6.18, 4 cores (all commands pinned to 3 with `taskset -c 0-2`), Lean
  4.36.0, rustc **1.97.0** (CI pins 1.97.1), naga-cli 30.0.2, Python 3.13.18. 8000 rounds take
  about 5.5 minutes per binary here (generation dominates; rustc and naga about 10 s).
- Raw data: `results/` (`build.tsv`, `build-*.log`, one `ID.sSEEDrROUNDS` verdict file and
  its `.log` per run; three large logs gzipped), `results/summary.tsv`. In the logs the scratch
  directory is written `$SCRATCH` and the Lean toolchain directory `$LEAN_HOME` (`run.sh`
  normalises them).

## Results

Fuzz verdicts are those of the `+noguard` binary when the build with the guards failed
(`#guard`s of the failing files turned into `#eval`). "killed@k (n)": first rejected program in
round k, n programs rejected. s1/s2/s3: seed, 8000 rounds; s1x3: seed 1, 24000 rounds.

| id | class | build of tests/ir-fuzz (guards on) | fuzz s1 | s2 | s3 | s1x3 | why / note |
|---|---|---|---|---|---|---|---|
| base | control | ok | pass | pass | pass | pass | baseline observed passing |
| r01-add-token | printer-semantic | 3 #guard fail | survived | survived | survived | - | f32 `a - b` compiles |
| r02-wrapping-sub-as-add | printer-semantic | 1 #guard fail | survived | survived | survived | - | |
| r03-rotate-right | printer-semantic | 1 #guard fail | survived | survived | survived | - | |
| r04-lit-u64 | printer-type | 10 #guard fail | killed@0 (19659) | | | | E0308 |
| r05-no-bin-parens | printer-precedence | 3 #guard fail | killed@586 (19) | | | | only via rustc `arithmetic_overflow` on a constant operand that the new precedence creates |
| r06-no-semicolon | printer-syntax (blatant control) | 6 #guard fail | killed@0 (5500) | | | | |
| r07-if-branches-swapped | printer-semantic | 3 #guard fail | survived | survived | survived | - | |
| r08-method-args-swapped | printer-semantic | 3 #guard fail | killed@208 (124) | | | | only via `unused_parens` (a parenthesized receiver lands in argument position) |
| r09-as-f64 | printer-type | 3 #guard fail | killed@7 (1078) | | | | E0308 |
| r10-for-inclusive | printer-semantic | 2 #guard fail | survived | survived | survived | - | `0..=n` |
| r11-param-separator | equivalent | 5 #guard fail | survived | survived | survived | - | text-only change; the guards compare text |
| w01-shr-as-shl | printer-semantic | 3 #guard fail | survived | survived | survived | - | |
| w02-select-swapped | printer-semantic | 2 #guard fail | killed@795 (2) | killed@4859 (1) | **survived** | - | naga reported only `Function [0] ... is invalid`; the cause, a constant division by zero (the swapped guard `select(1u, 0u, 0u == 0u)` is `0u`), is inferred, with the mechanism reproduced on a hand-written input in `results/w02-hand-repro.txt` |
| w03-lit-i | printer-type | 14 #guard fail | killed@0 (17933) | | | | |
| w04-for-le | printer-semantic | 2 #guard fail | survived | survived | survived | - | `<=` |
| w05-no-bin-parens | printer-precedence | 5 #guard fail | killed@586 (38) | | | | naga `<<` overflow on a constant and invalid functions |
| w06-neg-no-parens | printer-syntax | 1 #guard fail | survived | survived | survived | survived | the generator never builds `FExpr.neg`, and the rewrites only map it (reading of Main.lean, F32Rewrite) |
| w07-inverse-sqrt | printer-semantic | 3 #guard fail | survived | survived | survived | - | |
| w08-f32-suffix | equivalent | ok | survived | survived | survived | - | dead code |
| c01-self-assign | checker-accept | 1 #guard fail | killed@4194 (1) | killed@7296 (1) | **survived** | - | one `rw_prog_*`/program per run; fragile |
| c02-live-end | checker-accept | 3 #guard fail | killed@15 (243) | | | | `unused_variables` |
| c03-assign-immutable | checker-accept | 2 #guard fail | killed (teeth generator: "teeth_assign_param is checked") | | | | |
| c04-counter-mutable | checker-accept (judged likely equivalent after the results) | ok | survived | survived | survived | survived | `Program.checked` also requires distinct declared names (counters included), so the filter is a no-op wherever the conjunction can be true (reasoning, not proven); `Backend/Split.lean` and `Backend/Array.lean` call `Ir.inScope` on its own, where it is not equivalent |
| c05-cmp-lint | checker-accept | 2 #guard fail | killed@197 (17) | | | | `unused_comparisons` |
| c06-rem-zero | checker-accept | 4 #guard fail; with guards off, 12 proof errors (RustLower, WgslLower) | not reached | | | | killed by the lowering proofs |
| c07-keyword-dyn | checker-accept | 1 #guard fail | survived | survived | survived | - | the generator's name pool has no keyword; undetectable by construction |
| l01-sub-as-add | lowering-semantic | proof error (RustLower 231) and 2 #guard fail | not reached | | | | killed by the lowering proof |
| l02-f32-sub-as-add | lowering-semantic | proof error and 3 #guard fail | not reached | | | | killed by the lowering proof |

The "other suite" for every mutant above is the library build: 26 of 28 mutants are
killed by `#guard` tests or proofs before the fuzz runs (all but `c04` and `w08`). Whether
`tests/generation` (golden files, `printer-check`, Rust test vectors) would also catch the
semantic printer survivors was **not run**: unknown. Its golden files contain
`wrapping_sub`, `rotate_left`, `if ... else` and `>>`, so a text diff would very probably
show r02, r03, r07 and w01; that is reasoning, not an observation.

## Summary (tested, 8000 rounds unless stated)

Denominator: the 25 mutants that reach the fuzz (c06, l01, l02 do not build), minus the 2
equivalent controls labelled before measuring (w08, r11) = 23. c04 was labelled
`checker-accept` before measuring; it is judged likely equivalent only after the results
(and it is not equivalent for the callers in `Backend/`), so both figures are given.

- Fuzz alone, seed 1: **12 / 23 killed** (52%); 12 / 22 (55%) if c04 is excluded after the
  fact. Two of these kills (c01, w02) do not happen at seed 3; the other ten were run at
  seed 1 only.
- Semantic printer mutants: **2 / 10** killed at seed 1 (r08, w02), each only through a side
  effect (a lint, a constant division by zero), and w02 survives seed 3. 8 / 10 survive
  seeds 1, 2 and 3.
- Syntax/type printer mutants: **4 / 5** killed, all from round 0 to 7 with hundreds to
  thousands of programs; the survivor (w06) uses a construct that the generator never emits.
- Precedence mutants: 2 / 2 killed, but only via constant-overflow diagnostics, 19 and 38
  programs.
- Checker mutants that reach the fuzz (c01, c02, c03, c05, c07; c04 apart): 4 / 5 killed
  (4 / 6 with c04); c07 is
  undetectable by construction; c01's kill rests on one program per run and fails at seed 3.
- Lowering mutants: 0 / 2 reach the fuzz; the proofs kill them (proven layer, not tested).
- Library build with guards on: 26 / 28 killed; it kills every printer mutant, the
  equivalent r11 included (the guards compare text).

**Verdict on H: not refuted; the pre-registered support criterion is only partly met** (no
24000-round runs for the semantic survivors; w06 survived). Refutation arithmetic: the
semantic printer kill rate (2 / 10 = 20%) is 60 points below the syntax/type rate
(4 / 5 = 80%), beyond the 20-point refutation margin. Support criterion: 8 / 10 semantic
mutants survive seeds 1, 2 and 3 at 8000 rounds, but none of them was run at 24000 rounds,
and only 4 / 5 syntax/type mutants were killed (w06's construct is never generated).

## What ir-fuzz cannot detect, by construction

- A printed program that compiles and validates but computes something else (r01, r02,
  r03, r07, r10, w01, w04, w07): no step runs the printed code. The lowering theorems cover
  the target ASTs, not the text; the bridge from AST to text is held by the `#guard` text
  examples of the printers (and, for the reference crate, by tests/generation, not measured
  here).
- Constructs the generator never emits (w06's double negation) and names outside its pool
  (c07's keywords).
- Mutants killed only through an incidental diagnostic (r05, r08, w02, w05) are detected
  through that diagnostic, not through the mutated meaning; c01 and w02 show such kills can
  disappear with another seed.

## Limitations

- 28 mutants, hand-written, in five files; not a sample of real defects. The class labels
  are judgements.
- One machine, rustc 1.97.0 instead of CI's 1.97.1 (lints may differ).
- Survivors got seeds 2 and 3 at 8000 rounds; the 24000-round run was limited to the base, w06
  and c04 for time. Kills were not re-run at other seeds except the two fragile ones (at most 5
  rejected programs).
- The `+noguard` variants turn `#guard`s into `#eval`s in the files with failing guards; the
  generator does not read them, but this was not otherwise checked.
- The root `lake build` and the memory-bound steps of `check.sh` were not run per mutant, nor
  `check.sh` itself end to end (the baseline was observed passing through `eval-one.sh`).
- `tests/generation` was not run against the mutants.
- `c04`'s equivalence and the construct gaps (w06, c07) are reasoning from the source, not
  proofs.
- `run.sh` was edited while its `extra` phase ran; that phase had finished all its runs
  (its log ends with a bash syntax error from re-reading the edited file); `fragile` was run
  separately with the final script.
