# An execution oracle for tests/ir-fuzz: phase 2 results

Research record of phase 2 of issue #706. The revised phase-2 pre-registration (the comment
that replaces the first phase-2 comment where they differ) governs. Phase 1 is in
`RESULTS.md`. Not for merging as is; adoption is decided separately.

**Summary (read this first):**

- The new `orc_*` population meets its thresholds at seeds 1–3. On the unmutated tree it has 0
  failures of any kind, and the checks accepted every generated `orc_*` program (12000 of 12000
  at each seed).
- The phase-1 population still fails five per-construct minima at seeds 1–3, as predicted. It
  is reported apart and is not pooled with `orc_*`.
- Two things are evaluated separately (section "Generator detection power and oracle
  effectiveness"):
  - **Generator detection power**, measured in Lean `eval` only: per construct, the executed
    `orc_*` programs in which the construct's counterpart mutant changes a word (effective).
    The lowest count is 2620 (`<<` by an expression), against the minimum of 200.
  - **Oracle effectiveness**, the share of effective programs that the Rust run detects. It is
    100% for r02 (`-`), r03 (`rotl`) and r10 (loop) at seeds 1–3: the mismatch count equals the
    effective count exactly. No such paired comparison exists for r05, r08, `/` or `<<`.
- Of the predictions that were checked, every one matched its result (E1–E6 table below). c07
  (predicted to survive) and c01, c02, c05, r09 (predicted not to be killed by the oracle) are
  **predicted, not run — not verified**: they are not in the registered run list.
- **Time limit:** the run step stays under 10 minutes on the unmutated tree (74–120 s). As
  worded, the limit is **not met** under r04 (1037 s) and r06 (818 s). This is consistent with
  the registered estimate of about 15–18 min for each of those mutant runs.
- **Deviation:** loop counts are 2–4 or the boundary counts 1, 31 and 32, not the 1–3 of the
  first phase-2 comment, which the revision did not override (Deviations).
- CI time was not measured.

## Pins

- Base: `7fe9c2f` (branch `research/irfuzz-oracle`, phase 1), with the uncommitted changes of
  `tests/ir-fuzz/` (`Main.lean`, `compile.py`, `check.sh`, `README.md`) and
  `research/irfuzz-oracle/` described below.
- Mutant patches: branch `research/irfuzz-power` (PR #697) at `f8bf873`. Every patch used here
  applied cleanly (`results-phase2/build.tsv`). The build outcomes (which `#guard`s fail, and in
  how many files they were turned into `#eval`) equal phase 1's `results/build.tsv` row by row.
- Environment: Linux 6.18, 4 cores, no other load except these runs (three evaluations at a
  time). Lean 4.36.0, rustc 1.97.0 (CI pins 1.97.1), naga-cli 30.0.2, Python 3.13.18.

## What was built

- **`orc_*` generator** (`Main.lean`: `genOE`, `genOrcBody`, `genOrc`, `orcRound`). It runs
  only with `--oracle`, from the stream `s ^^^ 0x9E3779B97F4A7C15`, where `s` is the round's
  state after the phase-1 programs. It does not advance the generator's state. Each round has
  one program: an `Ir.Program` when `k` is even, and an `Ir.ArrayProgram` when `k` is odd. The
  array has as many results as parameters, so it is also written in place. The target cycles as
  `orcTargets[k % 7]`: `/`, `<<` by an expression, `>>` by an expression, `-`, `rotl`,
  `select`, then a loop of count ≥ 1.
  - The targeted construct is the top node of one declaration. For `loop1`, a loop is always
    added.
  - Left operands: every binary operation's left operand is `genOE`, which reads a variable.
  - Divisors (`/` and `%`), one of three forms, a third of the time each:
    - the guard `select .eq g 0 t g`;
    - a non-zero literal;
    - a `select` of two non-zero literals.
  - Shift amounts: `b & k` (k from 1 to 31), `b % m` (m from 1 to 32), or a literal below 32.
  - Rotation amounts: 1–31 except 16.
  - Literal slots: a boundary word in 40% of draws, below the 50% cap. Words that a slot
    excludes are never drawn: `- 0`, `- 0x80000000`, `& 0`, `* 0`, `| 0xFFFFFFFF`, a right `0`
    of `<`. The left operand of `<` is never a literal.
  - Names: parameters `a`, `b`, `c`; declarations `v0`–`v2`; counter `i0`. All are fresh, and
    `Target.validName` holds for them through the check.
  - Loops: count 2–4, or a boundary count 1, 31 or 32 (40% of draws). The body has one or two
    `x = x ^ e`, where `e` reads the counter or `x`.
  - Results: every variable, combined as `((v0 rotl k) + v1) rotl k' + v2 …`. Array result
    `j` starts its list at variable `j`.
  - Output goes to `OUT/orc/`: the Rust (no WGSL), the `.vec` vectors (the same tuple scheme as
    phase 1, random tuples from the same `orc` stream), and `manifest.tsv`. The manifest columns
    are: name, status, the constructs that run, the effective constructs, the constructs with a
    boundary literal, and the target. `literals.tsv` counts the literal slots per construct and
    the guarded divisions. Rewrites (`orc_rw_prog`, `orc_rw_arr`, `orc_rw_inpl`) are written as
    in phase 1.
  - A program that the checks refuse becomes a `checker-refusal` manifest line. The generator
    does not stop.
  - Standard output gets one line, `orc_* (oracle): generated N, accepted N (program a/b,
    array c/d, in place e/f); rewritten: …`.
- **Effectiveness** (`mutE`, `mutS`, `orcEffective`). For each executed `orc_*` program and
  each construct that it runs, the generator replaces that operator everywhere in the program by
  its counterpart. It then evaluates the program with `eval` on the program's tuples. The
  construct is effective if at least one tuple's words differ from those of the program as
  generated. Counterparts:

  | construct | counterpart | #697 mutant |
  |---|---|---|
  | `-` | `+` | r02 |
  | `rotl k` | rotation right by `k` (`rotl (32 - k)`) | r03 |
  | `select` | values swapped | r07 |
  | loop | count + 1 | r10 |
  | `>>` by an expression | `<<` | w01 |
  | `<<` by an expression | `>>` | reverse of w01 |
  | `a / b` | `b / a` | operand swap, as in r08 |

- **Boundary in construct** (`nodeSlots`, `orcBoundary`). A program has a boundary literal in a
  construct if a slot of a running occurrence holds one of `0, 1, 31, 32, 0x7FFFFFFF,
  0x80000000, 0xFFFFFFFF`. The slots of each construct:
  - `/`: a literal divisor, or the comparison and values of a divisor `select` (not the `0` of
    a guard).
  - Shift by an expression: the literal amount, the `k` of `b & k`, or the `m` of `b % m`.
  - `-`: a literal right operand.
  - `rotl`: the amount.
  - `select`: the comparison's right operand (not a guard's `0`) and the two values.
  - Loop: the count.
- **`compile.py`**:
  - `run` handles two populations. The phase-1 lines are printed as before. The phase-1 minimum
    counts become lines marked "reported, not a condition".
  - `run` then runs `orc_*` (`orc_run`, its own work directory, outcomes in
    `orc/outcomes.tsv`). Its enumeration requires `orc_prog_k` (k even) or `orc_arr_k` and
    `orc_inpl_k` (k odd) for every round.
  - `orc_*` output lines: outcomes per kind, executed programs and vectors, and executed
    programs per construct, by run, effective and boundary. It also counts the generated
    programs per target.
  - The run fails on any mismatch, execution failure, compile failure, evaluator refusal or
    missing outcome in either population, and on any `orc_*` checker refusal. It also fails
    when an `orc_*` minimum is not met: 6000 programs, 60000 vectors, and per construct 200
    executed, 200 effective and 100 with a boundary literal (`--min-construct // 2`).
  - New mode `check-rust DIR`: rustc `-D warnings` with the same allowances, for a directory
    without WGSL.
- **`check.sh --oracle`**: one more step, `compile.py check-rust out/fuzz/orc`, before the run.
  The default and `--exhaustive` paths are unchanged.
- **`eval-one.sh`**: records the `orc_*` lint check (`orclint`, not one of the existing steps),
  the `orc_*` outcomes (`orc_*` fields), and `RESULT.orc-outcomes`.
- **`run-mutants.sh`**: writes to `$RES` when set (here `results-phase2/`), so that phase 1's
  `results/` stays as it was.
- **`summarize-phase2.py`**: the mutant table against E5.

## E1–E6: predicted against observed

| # | prediction | observed | agrees |
|---|---|---|---|
| E1 | Without `--oracle`: the same stdout and emitted files as before. | 8000 rounds, seed 1: the stdout and all 41192 files of the phase-1 binary and the phase-2 binary are byte-identical (`results-phase2/e1-seed1.txt`). | yes |
| E1 | With `--oracle`: every non-`orc_*` file, manifest and count equals phase 1 (passed 15985; constructs 90/62/78/82/124/318/3558); the only stdout addition is one `orc_*` line. | Seed 1: the 57178 files that the generator writes outside `orc/` (`.rs`, `.wgsl`, `oracle/*.vec`, `oracle/manifest.tsv`) are identical to the phase-1 binary's. `oracle/outcomes.tsv` is identical to phase-1 `compile.py run` on the phase-1 output. The stdout without the `orc_*` line is identical. The phase-1 lines of `run` give passed 15985 and constructs 90/62/78/82/124/318/3558. The `orc_*` line is printed **first**, before `accepted:` (see Deviations). | yes |
| E2 | `orc_*` generated = accepted, two numbers; a refusal on the unmutated tree fails the run. | Generated 12000, accepted 12000 (program 4000/4000, array 4000/4000, in place 4000/4000) at seeds 1, 2 and 3. No refusal occurred, so the failure path was not exercised on the unmutated tree. | yes |
| E3 | `orc_*` thresholds met at seeds 1–3; per-construct, effective and boundary counts reported; the phase-1 population fails its minima. | Met at seeds 1–3 (table below). The phase-1 population is below 200 for `/`, `<<`, `>>`, `-` and `rotl` at every seed. | yes |
| E4 | Baseline `orc_*`: 0 mismatch, 0 execution failure, 0 missing, 0 compile failure (`compile.py check`, rustc `-Dwarnings`). | Seeds 1–3: 0 / 0 / 0 / 0 in the run. `check-rust`: 0 rejections (12963, 12907 and 12937 programs). The allowed unread loop counters were 1981, 1969 and 1929. No compile failure needed classification. | yes |
| E5 | `orc_*` alone, seeds 1–3: r02, r03, r07, r08, r10 killed by a wrong value; r05 by a wrong value or an execution failure; r01, r11, c04 survive. c07 survives; c01, c02, c05, r09 not killed by the oracle and still killed by the existing steps. Under c03 and any mutant that changes the checks, a refused `orc_*` is a checker-refusal outcome, not a kill. | Mutant table below: every run mutant as predicted at every seed. Under c03 and c04, no `orc_*` was refused, so the checker-refusal outcome did not occur. **c07, c01, c02, c05 and r09 were not run** (they are not in the run list); their part of E5 is predicted, not run — not verified. | yes for the mutants run; c07, c01, c02, c05, r09: predicted, not run — not verified |
| E6 | The teeth and the four phase-1 negative controls are unchanged and behave as before. | `check.sh --oracle`, seed 1: the teeth reject 5 Rust programs (6 rejections) and 4 WGSL programs. The controls change `arr_2536`: flipped word → mismatch; `panic!` → exec-failure (panic); deleted call → missing; infinite loop → exec-failure (timeout 10 s); the other 49 pass each time. Same program and outcomes as phase 1. The teeth also passed in every base and mutant run except c03 (the teeth generator refuses, as in phase 1). | yes |

### Baseline counts per population (`eval-one.sh` at seeds 1–3; seed 1 also by `check.sh --oracle`, same counts)

| | s1 | s2 | s3 | threshold |
|---|---|---|---|---|
| **orc_*** generated / accepted | 12000 / 12000 | 12000 / 12000 | 12000 / 12000 | equal |
| orc_* rewritten (program, array, in place) | 321, 321, 321 | 321, 293, 293 | 311, 313, 313 | |
| orc_* passed (all executed) | 12963 | 12907 | 12937 | ≥ 6000 |
| orc_* mismatch / exec-failure / compile-failure / evaluator-refusal / checker-refusal / missing | 0/0/0/0/0/0 | 0/0/0/0/0/0 | 0/0/0/0/0/0 | 0 |
| orc_* vectors (boundary, all equal, random) | 249565 (90741, 60725, 98099) | 247457 (90349, 59864, 97244) | 248252 (90559, 60249, 97444) | ≥ 60000 |
| orc_* executed with `/`, `<<`e, `>>`e, `-`, `rotl`, `select`, loop | 3872, 3562, 3613, 3563, 12963, 7080, 4978 | 3794, 3577, 3546, 3445, 12907, 6945, 5052 | 3790, 3507, 3629, 3487, 12937, 7039, 4839 | ≥ 200 |
| orc_* effective (same order) | 3255, 2720, 2750, 3186, 12935, 6076, 4059 | 3209, 2675, 2653, 3068, 12884, 6041, 4111 | 3221, 2620, 2707, 3139, 12917, 6091, 3974 | ≥ 200 |
| orc_* with a boundary literal (same order) | 2088, 1701, 1762, 805, 11113, 4008, 1995 | 1990, 1737, 1679, 744, 11091, 3911, 1979 | 2036, 1685, 1749, 721, 11078, 3968, 1954 | ≥ 100 |
| orc_* generated programs per target | 1143 each, loop 1142 | same | same | |
| boundary share of literal slots (`/`, `<<`e, `>>`e, `-`, `rotl`, `select`, loop) | 40.8, 44.7, 46.3, 41.2, 43.9, 40.4, 40.0 % | 39.8, 45.8, 44.4, 39.8, 44.0, 39.8, 38.8 % | 41.5, 45.2, 44.5, 38.0, 44.0, 39.8, 40.0 % | ≤ 50 % |
| guarded divisions | 840 / 2511 (33.5 %) | 798 / 2484 (32.1 %) | 804 / 2497 (32.2 %) | ≥ 25 % |
| **phase-1 population** passed | 15985 | 16009 | 15974 | |
| phase-1 executed with `/`, `<<`e, `>>`e, `-`, `rotl`, `select`, loop | 90, 62, 78, 82, 124, 318, 3558 | 95, 49, 67, 111, 118, 276, 3484 | 92, 75, 56, 111, 80, 285, 3699 | 200 (reported) |

`rotl` runs in every `orc_*` program, because the results combine the variables with rotations.
Its counts (for example 12935 effective at s1) therefore come mostly from that combination
(`orcCombine`), not from the programs that target `rotl`.
The boundary shares and the guard share come from `orc/literals.tsv`, which counts the
generated base programs (not rewrites). For seeds 2 and 3 they come from separate generator
runs with the same base binary (`results-phase2/baseline-literals.s*.tsv`).

## Generator detection power and oracle effectiveness

The two are evaluated separately.

**(a) Generator detection power** (Lean `eval` only, no Rust). Per construct, the executed
`orc_*` programs in which replacing the operator by its counterpart (What was built) changes
at least one word on the program's tuples:

| | `/` | `<<`e | `>>`e | `-` | `rotl` | `select` | loop |
|---|---|---|---|---|---|---|---|
| s1 effective / executed | 3255 / 3872 | 2720 / 3562 | 2750 / 3613 | 3186 / 3563 | 12935 / 12963 | 6076 / 7080 | 4059 / 4978 |
| s2 | 3209 / 3794 | 2675 / 3577 | 2653 / 3546 | 3068 / 3445 | 12884 / 12907 | 6041 / 6945 | 4111 / 5052 |
| s3 | 3221 / 3790 | 2620 / 3507 | 2707 / 3629 | 3139 / 3487 | 12917 / 12937 | 6091 / 7039 | 3974 / 4839 |

These counts say what the generated programs and tuples could expose. They say nothing about
the Rust run.

**(b) Oracle effectiveness**: the share of effective programs that the Rust run detects, where
a #697 mutant changes exactly the one operator of a counterpart:

| mutant | construct | orc_* mismatches (s1; s2; s3) | effective (s1; s2; s3) | share |
|---|---|---|---|---|
| r02 | `-` | 3186; 3068; 3139 | 3186; 3068; 3139 | 100% at each seed |
| r03 | `rotl` | 12935; 12884; 12917 | 12935; 12884; 12917 | 100% at each seed |
| r10 | loop | 4059; 4111; 3974 | 4059; 4111; 3974 | 100% at each seed |

Only the counts were compared, not the program names. Equal counts do not prove that the
detected programs are exactly the effective ones.

**(c) No paired comparison** for:
- r05 and r08: they do not change one operator into its counterpart, so no effective count
  corresponds to them.
- `/` and `<<` by an expression: no #697 mutant changes them, so their effective counts have no
  Rust run to compare with.
- r07: it is the `select` counterpart, but it also swaps the guards of divisors. Its mismatches
  plus execution failures (6379 at s1) exceed the `select` effective count (6076): Lean gives
  `x / 0 = 0`, which can equal the expected word, while Rust panics. The share is not 100% by
  construction and was not computed.

## Mutants (8000 rounds; `eval-one.sh`; E5 judged on `orc_*` alone)

Kill criterion: at least one mismatch, execution failure or compile failure among the `orc_*`
outcomes; "by a wrong value" means at least one mismatch. "Existing steps" are the phase-1 steps
(teeth, generator, `compile.py check`, minimum counts 10). The orc lint check is recorded apart.
Full counts per run are in `results-phase2/summary.md`, and seconds per step in
`results-phase2/ID.sSEED`.

| id | seeds | existing steps | orc lint | orc_* mismatch / exec-failure / compile-failure (s1; s2; s3) | orc_* verdict | E5 prediction | agrees |
|---|---|---|---|---|---|---|---|
| base | 1–3 | survived | passed | 0/0/0 ×3 | – | – | – |
| r01-add-token | 1–3 | survived | passed | 0/0/0 ×3 | survived | survives (f32) | yes |
| r02-wrapping-sub-as-add | 1–3 | survived | passed | 3186/0/0; 3068/0/0; 3139/0/0 | killed by a wrong value | killed by a wrong value | yes |
| r03-rotate-right | 1–3 | survived | passed | 12935/0/0; 12884/0/0; 12917/0/0 | killed by a wrong value | killed by a wrong value | yes |
| r04-lit-u64 | 1 | killed (compile) | failed | 0/0/12963 | killed (compile failures) | not in E5 | – |
| r05-no-bin-parens | 1–3 | killed (compile) | passed | 2238/2874/0; 2050/2871/0; 2093/2892/0 | killed by a wrong value (and execution failures) | wrong value or execution failure | yes |
| r06-no-semicolon | 1 | killed (compile) | failed | 0/0/4978 | killed (compile failures) | not in E5 | – |
| r07-if-branches-swapped | 1–3 | survived | passed | 3748/2631/0; 3750/2529/0; 3765/2595/0 | killed by a wrong value (and execution failures) | killed by a wrong value | yes |
| r08-method-args-swapped | 1–3 | killed (compile) | failed | 12264/699/0; 12219/688/0; 12254/683/0 | killed by a wrong value (and execution failures) | killed by a wrong value | yes |
| r10-for-inclusive | 1–3 | survived | passed | 4059/0/0; 4111/0/0; 3974/0/0 | killed by a wrong value | killed by a wrong value | yes |
| r11-param-separator | 1–3 | survived | passed | 0/0/0 ×3 | survived | survives (equivalent) | yes |
| c03-assign-immutable | 1–3 | killed (teeth generator) | passed | 0/0/0 ×3, 0 checker refusals | survived; no checker-refusal outcome | a refused `orc_*` is a checker refusal, not a kill | yes (the case did not arise) |
| c04-counter-mutable | 1–3 | survived | passed | 0/0/0 ×3, 0 checker refusals | survived | survives (probably equivalent) | yes |
| c07 | – | not in the run list | – | – | – | survives the oracle | **predicted, not run — not verified** |
| c01, c02, c05, r09 | – | not in the run list | – | – | – | not killed by the oracle; still killed by the existing steps | **predicted, not run — not verified** |
| w01–w08 | – | not run (as pre-registered) | – | – | – | – | – |

Execution failures:
- r05: `attempt to shift left/right with overflow`, `attempt to divide by zero`, `attempt to
  calculate the remainder with a divisor of zero`.
- r07: division and remainder by zero (the swapped guard).
- r08: the same four kinds (`results-phase2/*.orc-outcomes.summary`).

Under c03, the phase-1 population gives 185, 159 and 146 evaluator refusals. At s3 the
phase-1 kill criterion also gives a kill (`summary.md` column "phase-1 population verdict"), as
in phase 1. The c03 build accepts more, not less, so every `orc_*` was still accepted.

## Wall times (this machine, not CI)

- `check.sh --oracle`, seed 1, unmutated tree, with the mutant builds running at the same
  time: 795 s end to end.
  - root `lake build` (already built): 4 s
  - memory-bound steps: 27 s
  - generator build: 1 s
  - teeth: 1 s
  - generation with `--oracle`: 634 s (phase 1: 314 s; the `orc_*` population about doubles it)
  - `compile.py check`: 12 s
  - `check-rust` (orc): 8 s
  - `compile.py run`: 95 s (phase-1 population 51 s, `orc_*` 44 s)
  - controls: 13 s
- **Run step**, against the registered limit ("the oracle's run step stays under 10 minutes on
  the measuring machine"):
  - unmutated tree: 74–120 s at seeds 1–3, so the limit is met;
  - other mutants: 62–91 s;
  - r04: 1037 s and r06: 818 s. As worded, the limit is **not met** under these two mutants:
    every program goes through the per-program compile path (phase 1: 587 and 533 s). This is
    consistent with the registration's estimate of about 15–18 min for each of those runs.
- Mutant builds (13, sequential): 880 s.
- The 35 evaluations, three at a time: 10909 s (about 3 h 2 min). A single evaluation took
  763–1136 s, 1507 s for r06 and 1912 s for r04 (`results-phase2/eval-times.txt`).
- Seeds 2 and 3 were also generated once more for `literals.tsv`: about 12 min, two at a time.

## Deviations and choices not fixed by the pre-registration, with reasons

- **Counterparts for `/` and `<<`.** No #697 mutant changes `/` or `<<` by an expression. `>>`
  uses w01 (`>>` as `<<`), `<<` uses its reverse, and `/` uses the operand swap of r08
  (`a / b` as `b / a`). Each counterpart replaces every occurrence of the operator in the
  program, as a printer mutant does. A different counterpart for `/` would give different
  effective counts.
- **Effective counted on each executed program's own IR**, rewrites included, against the
  words of the program as generated (equal for a rewrite, by `rewrite_eval`).
- **Loop counts (deviation).** The first phase-2 comment fixed loop counts at 1–3, and the
  revision did not override that. The implementation draws 2–4, or in 40% of draws a boundary
  count 1, 31 or 32. So counts 4, 31 and 32 lie outside 1–3. The reviewer's smoke run saw the
  counts 1:22, 2:40, 3:37, 4:28, 31:26, 32:17 (not recounted here).
- **Boundary slots** are as defined under "What was built". A loop's slot is its count, and the
  boundary counts are 1, 31 and 32 only (larger boundary words would not end in time). A
  rotation amount is a slot. A guard's fixed `0` is not a slot. The 100 minimum is
  `--min-construct // 2`.
- **The phase-1 population's minimum counts no longer fail the run.** They are printed as
  "reported, not a condition", following "Thresholds, on `orc_*` alone" and "reported … separately".
  In phase 1 they failed the run. With this reading, `check.sh --oracle` passes on the
  unmutated tree. If the minima were meant to stay a condition, the run fails at seeds 1–3
  because of the phase-1 population.
- **`orc_*` files are in `OUT/orc/`**, with their own manifest and outcomes, so that every file
  outside it equals phase 1.
- **The `orc_*` stdout line comes first**, before `accepted:`. It was not moved, because moving
  it would have meant rebuilding the mutants and running every evaluation again. The parsers
  read lines by prefix.
- **Lint of `orc_*`** is a new step (`compile.py check-rust`, `-D warnings`). In `eval-one.sh`
  it is the field `orclint`, kept apart from the existing steps, so that "existing steps" means
  the same as in phase 1. It failed under r04, r06 and r08.
- **One loop per program at most**, at top level, in every program that targets the loop and in
  30% of the others. Every `orc_*` loop has a count of at least 1, so `orc_*` programs have no
  code that does not run.
- **Limitation of the loop body.** The `e` of `x = x ^ e` may be `x` itself, for example
  `v2 = v2 ^ (if v2 < K { i0 } else { v2 })`, which gives `0`. This is within the registered
  wording ("`e` reads the loop counter or `x`"), but it weakens the intent that two iterations do
  not cancel, and it lowers the loop's effective rate (4059 of 4978 at s1, about 82%). It makes
  the effective count lower, not higher.
- **Arrays have as many results as parameters**, so every `orc_*` array is also an in-place
  program. "Generated" counts the in-place form as a third kind (12000 = 4000 + 4000 + 4000).
- **Guard share**: drawn with probability 1/3; 32.1–33.5% measured.
- **Results files reduced**:
  - Outcome files over 50 KB are replaced by `.summary` files: counts by kind, outcome and
    detail, plus the first lines.
  - Logs over 200 KB keep their first 80 and last 60 lines (r04 and r06).
  - The mutant build logs are not kept; `build.tsv` has their outcome.
  - The full files were in the scratch directory and are deleted.
- **Not run**: the mutants outside the pre-registered list (c01, c02, c05, c06, c07, r09, l01,
  l02, w01–w08), seeds 2–3 of r04 and r06, and the negative controls under mutants (as in
  phase 1).

## Not verified

- CI time, and the behaviour on CI's rustc 1.97.1.
- The E5 predictions for c07 (survives) and c01, c02, c05, r09 (not killed by the oracle):
  predicted, not run — not verified.
- The checker-refusal path for `orc_*`. Neither the unmutated tree nor any run mutant refused
  an `orc_*` program, so the failure on a refusal was not exercised. It was read in the code,
  not tested.
- That the checks accept every program the `orc_*` generator can draw. This was tested on
  3 × 8000 rounds and not proven. That is 24000 distinct IR programs (8000 per seed). The
  36000 accepted forms count each array's in-place form separately.
- That every accepted program has a value under `eval` (as in phase 1: no theorem was found;
  0 evaluator refusals for `orc_*` here).
- That the effective measure equals what the mutants do in Rust. They agree exactly for r02,
  r03 and r10 at three seeds. For `/` and `<<` there is no corresponding #697 mutant to compare
  with.
- Independence: the expected words and the effective measure both come from the IR's `eval`.
- This is a test on three seeds, 8000 rounds each, and on hand-written mutants. It is not a
  measure of the defects the oracle would find in general.

## Files

- `results-phase2/build.tsv`: the mutant builds.
- `results-phase2/ID.sSEED`: verdict line. `.log`: output (reduced when large). `.outcomes` and
  `.orc-outcomes`: non-passing outcomes, or `.summary` when large.
- `results-phase2/summary.md`: `summarize-phase2.py`'s table.
- `results-phase2/baseline-check.log`: `check.sh --oracle` at seed 1, with Lean's warnings
  removed, seconds in brackets.
- `results-phase2/baseline-accepted.txt`: its generator stdout.
- `results-phase2/baseline-literals.s{1,2,3}.tsv`: literal slots per construct.
- `results-phase2/e1-seed1.txt`: the E1 comparison.
- `results-phase2/eval-times.txt`: seconds per evaluation.

## Commands

```sh
export PATH=$HOME/.elan/bin:$PATH
bash tests/ir-fuzz/check.sh --oracle                          # baseline, seed 1 (E1 with --oracle, E2-E4, E6)
# E1 without --oracle: phase-1 binary (7fe9c2f) and phase-2 binary, `fuzz OUT 8000 1`, stdout and
# (cd OUT && find . -type f | LC_ALL=C sort | xargs sha256sum) compared; likewise --oracle, excluding orc/.
S=$SCRATCH R=$PWD/research/irfuzz-oracle/results-phase2
RES=$R bash research/irfuzz-oracle/run-mutants.sh $S prepare
RES=$R bash research/irfuzz-oracle/run-mutants.sh $S build base r01-add-token r02-wrapping-sub-as-add \
  r03-rotate-right r04-lit-u64 r05-no-bin-parens r06-no-semicolon r07-if-branches-swapped \
  r08-method-args-swapped r10-for-inclusive r11-param-separator c03-assign-immutable c04-counter-mutable
RES=$R bash research/irfuzz-oracle/run-mutants.sh $S eval SEED ID     # each (seed, id), three at a time:
#   seeds 1-3: base, r01, r02, r03, r05, r07, r08, r10, r11, c03 (+noguard), c04; seed 1: r04, r06 (+noguard)
$S/bins/base --oracle OUT 8000 SEED                                 # seeds 2, 3: orc/literals.tsv
python3 -I research/irfuzz-oracle/summarize-phase2.py > research/irfuzz-oracle/results-phase2/summary.md
```
