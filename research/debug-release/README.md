# Debug versus release for emitted Rust: wrapping and shift-mask defects on rustc

Research record for kamiazya/takakazu#705 ("Experiments' emitted Rust is checked only in
release, where wrapping and shift-mask defects are invisible"). Base revision: `c47bd75`. This
branch is a research record, not for merging. It changes no product code, no test suite, no
`check.sh` and no policy file; everything is under `research/debug-release/`.

The safety-oracles record (`research/safety-oracles/` on the branch of PR #696, commit
`0142728`) MODELLED in Python that two planted defects are invisible to a release build and
detected by a debug build: `wrapping_add` printed as `+` (its section 4, G: debug detected on
186 of 326 rows, release BLIND) and a dropped shift mask `& 31` (section S: debug detected on 12
of 42 inputs, release BLIND). Its section 7 says these semantics "were not observed on rustc".
This record observes them on rustc, limited to a few kernels and to inputs that already exist.

## 1. Scope: experiments whose emitted Rust uses wrapping arithmetic or masked shifts

Every `Ir.Expr.add`, `.sub` and `.mul` is printed as `wrapping_add`, `wrapping_sub` and
`wrapping_mul` (`Evidentc/Target/Rust.lean:13-14`, `:706-708`), and a shift by an expression is
printed with its mask, `a >> (k & 31u32)` (`Evidentc/Target/Rust.lean:911`). With overflow
checks off, `wrapping_*` on `u32` are `a + b` etc. (`Evidentc/Target/Rust.lean:67`).

**Committed generated sources** (`tests/generation/expected/src/**`):

| File | Construct | Vectors |
|---|---|---|
| `tests/generation/expected/src/fixture/guarded_div.rs:11` | `wrapping_add`, `wrapping_sub`, `wrapping_mul` | committed, `fixture/guarded_div/vectors.txt` (326 rows) |
| `random/xorshift32.rs:7-9`, `fixture/array_state.rs:21,42` | constant shifts only (`<< 13u32`, ...) | out of scope: no wrapping, no run-time amount |

`tests/generation/check.sh` step 8 already runs `cargo test` (debug profile) on
`guarded_div`; its mutants (`tests/generation/mutants.py:10-11,73-74`) swap `wrapping_*`
methods but never print one as `+`.

**Experiments.** No experiment commits its emitted Rust or its vectors: `check.sh` generates
both into `out/` with `lake exe generate` and builds the harness with `rustc -O`
(for example `experiments/overflow-policy/check.sh:175`, `experiments/scalar-params/check.sh:166`).
The emitted text exists in this repository only where a README prints it:

| Experiment | Emitted text printed in its README | Construct |
|---|---|---|
| overflow-policy | `README.md:61-67` (`u32_checked_add`, `i32_saturating_add`, 2 of 13 functions) | `wrapping_add` |
| splitmix64 | `README.md:42-60` | `wrapping_add`, `wrapping_mul`; constant shifts |
| fixed-point | `README.md:27-30` | `wrapping_add`, `wrapping_mul`; constant shifts |
| bounded-u32 | `README.md:56` | `wrapping_add` |
| contract-shrinking | `README.md:23` | `wrapping_add` |
| wave-grid | `README.md:39-45` | `wrapping_add`, `wrapping_mul` in index arithmetic |
| scalar-params (`heat_advance`) | signature only (`README.md:35-37`); the formula with `>> (s & 31)` at `README.md:33`, the IR at `ScalarParams/U32Heat.lean:39-48` | `wrapping_add`, `wrapping_mul`, and the only run-time masked shift (`.shrBy ... (.and s 31)`) |

Other experiments that run `lake exe generate rust` (assumed-ops, dimensioned-quantities,
exp-f32, metamorphic-relations, posterize-f32, prefix-xor, refined-values, storage-lowering,
two-sum) have IR programs with `.add`/`.mul` and so, by the printer, `wrapping_*` in their emitted
Rust; their text is neither committed nor printed, so they are listed as unknown here. The only
run-time shift in any experiment's IR is scalar-params' (`grep shrBy|shlBy` over
`experiments/**/*.lean`: `U32Heat.lean` and a proof case in `OverflowPolicy/Lower.lean:159`).

## 2. Pre-registration (committed before any rustc run)

### Kernels and inputs (copies under `kernels/`; defects are planted only in scratch copies)

| Kernel | Source of the copy | Inputs | Oracle |
|---|---|---|---|
| `guarded_div` | verbatim copy of `tests/generation/expected/src/fixture/guarded_div.rs` (sha256 `b4b2564f...`) | the committed 326 rows of its `vectors.txt` | the committed expected words |
| `overflow_policy` | verbatim copy of the Rust block of `experiments/overflow-policy/README.md:61-67` | overflow-policy's `argLists 2` (`Main.lean:77-109`): 196 edge pairs + 4096 SplitMix64 pairs, reproduced in Python, for each of the 2 functions (8584) | `experiments/overflow-policy/check_vectors.py` `POLICIES` |
| `heat_advance` | a TRANSLITERATION of the IR program (`U32Heat.lean:39-48`) in the printer's forms; not the generated text | scalar-params' `u32Vectors` (`Main.lean:236-271`): 7 parameter sets x 33 states = 231, reproduced in Python | `experiments/scalar-params/check_u32_heat.py` `step` |
| `shift_scalar` | `x >> (s & 31u32)` alone, as the safety-oracles record's section S models it | that section's 42 inputs (6 values of `x` chosen by the record x the 7 `s` of `u32Sets`) | the IR shift contract on `s & 31` (NOT independent of the program) |

The experiment inputs are not committed anywhere; they are reproduced from the Lean definitions
in `run.py`. For overflow-policy the count, 4292 per function, equals
`overflow_policy.vectors.inputs` in `tests/gpu-conformance/records/overflow-policy.json`; that
is a count check, not a check of the values. The scalar-params states are not cross-checked.

### Variants

- `plus_for_wrapping_add`: `a0.wrapping_add(a1)` -> `(a0 + a1)` (guarded_div, 1 site);
  every `a.wrapping_add(b)` -> `(a + b)` (overflow_policy, 6 sites); the outer
  `.wrapping_add(r.wrapping_mul(p))` -> `+` (heat_advance, 1 site).
- `mask_dropped`: `>> (s & 31u32)` -> `>> s` (heat_advance, shift_scalar).
- Controls that change values (to show the release comparison can detect something):
  `control_wrapping_sub` (`wrapping_add` -> `wrapping_sub` at the same sites) and
  `control_mask_30` (`& 31u32` -> `& 30u32`).

### Modes

- release: `rustc --edition=2021 -O` (as every experiment's `check.sh` builds);
- debug: `rustc --edition=2021 -C opt-level=0 -C debug-assertions=on -C overflow-checks=on`;
- plain: `rustc --edition=2021` with no flags (predicted to behave as debug).

### Predictions (from the Python model in `run.py predict`, the safety-oracles semantics)

"panics" is the number of inputs on which the run panics; "differs" is the number of inputs
whose output differs from the unmodified copy in the same mode.

| Kernel | Variant | release: panics / differs | debug and plain: panics / differs | Expected message |
|---|---|---|---|---|
| all | unmodified | 0 / 0, equal to the oracle | 0 / 0, equal to the oracle, outputs identical to release | none |
| guarded_div | plus_for_wrapping_add | 0 / 0 (BLIND) | 186 / 186 (detected; equals the safety-oracles count) | attempt to add with overflow |
| guarded_div | control_wrapping_sub | 0 / 296 | 0 / 296 | none |
| overflow_policy | plus_for_wrapping_add | 0 / 0 (BLIND) | 3210 / 3210 | attempt to add with overflow |
| overflow_policy | control_wrapping_sub | 0 / 7331 | 0 / 7331 | none |
| heat_advance | plus_for_wrapping_add | 0 / 0 (BLIND) | 142 / 142 | attempt to add with overflow |
| heat_advance | mask_dropped | 0 / 0 (BLIND) | 66 / 66 (the sets `shift_40` and `shift_max`, 2 x 33) | attempt to shift right with overflow |
| heat_advance | control_mask_30 | 0 / 63 | 0 / 63 | none |
| shift_scalar | mask_dropped | 0 / 0 (BLIND) | 12 / 12 (equals the safety-oracles count) | attempt to shift right with overflow |
| shift_scalar | control_mask_30 | 0 / 7 | 0 / 7 | none |

`run.py observe` also compares EVERY output of every run with the model's output for that input
(a panic matches only a panic with the expected message), not only the counts.

### Refutation conditions

- **The harness is invalid** (stop; no claim made) if an unmodified copy panics, differs from
  its oracle, or gives different outputs in release, debug and plain; or if a negative control
  of the oracle comparison (one oracle word flipped) does not give exactly 1 mismatch.
- **"Release is blind" is refuted** for a defect if its release run panics or differs from the
  unmodified release run on any input.
- **"Debug detects" is refuted** for a defect if its debug (or plain) run panics on no input.
- **The model is refuted** for a case if any per-input output disagrees with the model,
  including a panic count different from the table, or a panic message other than the one
  listed.
- **The release comparison is vacuous** if a control does not differ from the unmodified copy
  in release.

## 3. Results of the pre-registered run (release, debug, plain)

Observed with rustc 1.97.0 (2d8144b78 2026-07-07, LLVM 22.1.6) on x86_64 Linux, Python 3.13.18,
at the pre-registration commit `695620d` plus one edit: the comment of `kernels/shift_scalar.rs`
quoted the expression `x >> (s & 31u32)`, so the first run stopped with "2 matches, expected 1"
(the exact-count guard of the defect planting); the comment was reworded, the code unchanged.
Total time 6.2 s (36 builds). Raw data: `results/results.json` of that run (in the commit that
adds this section).

Every per-input output of every run agreed with the model (0 disagreements in 36 runs), and
every pre-registered count was observed exactly:

| Kernel | Variant | release: panics / differs | debug: panics / differs | plain: panics / differs | Message |
|---|---|---|---|---|---|
| guarded_div (326) | unmodified | 0 / 0 | 0 / 0 | 0 / 0 | |
| | plus_for_wrapping_add | 0 / 0 BLIND | 186 / 186 | 186 / 186 | attempt to add with overflow |
| | control_wrapping_sub | 0 / 296 | 0 / 296 | 0 / 296 | |
| overflow_policy (8584) | unmodified | 0 / 0 | 0 / 0 | 0 / 0 | |
| | plus_for_wrapping_add | 0 / 0 BLIND | 3210 / 3210 | 3210 / 3210 | attempt to add with overflow |
| | control_wrapping_sub | 0 / 7331 | 0 / 7331 | 0 / 7331 | |
| heat_advance (231) | unmodified | 0 / 0 | 0 / 0 | 0 / 0 | |
| | plus_for_wrapping_add | 0 / 0 BLIND | 142 / 142 | 142 / 142 | attempt to add with overflow |
| | mask_dropped | 0 / 0 BLIND | 66 / 66 | 66 / 66 | attempt to shift right with overflow |
| | control_mask_30 | 0 / 63 | 0 / 63 | 0 / 63 | |
| shift_scalar (42) | unmodified | 0 / 0 | 0 / 0 | 0 / 0 | |
| | mask_dropped | 0 / 0 BLIND | 12 / 12 | 12 / 12 | attempt to shift right with overflow |
| | control_mask_30 | 0 / 7 | 0 / 7 | 0 / 7 | |

Unmodified copies: equal to their oracles on every input and identical across the three modes.
Negative control of the oracle comparison (one oracle word flipped): exactly 1 mismatch for each
kernel. Negative control of the model comparison (observed, run from a scratch copy, not
committed): the same run with the model told that release also has overflow checks reports 5
unexpected rows, the release rows of the five planted defects, with 186, 3210, 142, 66 and 12
per-input disagreements.

No refutation condition was met. The safety-oracles predictions for G (`wrapping_add` as `+`:
debug 186 of 326, release BLIND) and S (mask dropped: debug 12 of 42, release BLIND) agree with
rustc 1.97.0, input for input.

## 4. Addendum, pre-registered after section 3 and before its run: how check.sh builds

Reading the build commands after the run above showed that the premise "checked only in
release" needs a qualification. The experiments do not compile the emitted Rust together with
the harness: `scripts/check-generated.sh:67-72` (`rust_build`, used by every
`bash "$checker" rust ...`) builds the emitted file as a LIBRARY with
`rustc --edition=2021 --crate-type lib -Dwarnings`, that is WITHOUT `-O`, and the harness is then
built with `-O` and linked to that library (`experiments/overflow-policy/check.sh:162,175`;
`experiments/scalar-params/check.sh:345,350-351` for `heat_advance`). Overflow checks are a
setting of the crate whose MIR is built, so the hypothesis is that the emitted functions keep
the debug checks even though the harness is `-O`.

Two more modes, `run.py` `SPLIT`:

- `split`: the kernel copy as a library with exactly `rust_build`'s flags, the harness with
  `-O --extern kernel=...`;
- `split_lib_O`: the same with `-O` added to the library (as
  `experiments/f32-transcendentals/check.sh:180` builds one of its libraries).

Predictions (the model with overflow checks on for `split`, off for `split_lib_O`):

| Kernel | Variant | split: panics / differs | split_lib_O: panics / differs |
|---|---|---|---|
| all | unmodified | 0 / 0 | 0 / 0 |
| guarded_div | plus_for_wrapping_add | 186 / 186 | 0 / 0 (BLIND) |
| overflow_policy | plus_for_wrapping_add | 3210 / 3210 | 0 / 0 (BLIND) |
| heat_advance | plus_for_wrapping_add | 142 / 142 | 0 / 0 (BLIND) |
| heat_advance | mask_dropped | 66 / 66 | 0 / 0 (BLIND) |
| shift_scalar | mask_dropped | 12 / 12 | 0 / 0 (BLIND) |
| controls | as in section 2 | as release | as release |

Refutation: if `split` panics on no input for a planted defect (for example because the `-O`
harness inlines the function and drops the check), the premise of #705 holds for the experiment
build as it stands; if `split` panics with the counts above, the experiments' existing harnesses
already run the emitted code with overflow checks on, and the gap is narrower than #705 states.
Per-input model agreement and the other conditions of section 2 apply unchanged.
