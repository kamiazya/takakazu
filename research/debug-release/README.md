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
  every `a.wrapping_add(b)` -> `(a + b)` (overflow_policy, 6 sites; `a + b` from section 4 on); the outer
  `.wrapping_add(r.wrapping_mul(p))` -> `+` (heat_advance, 1 site).
- `mask_dropped`: `>> (s & 31u32)` -> `>> s` (heat_advance, shift_scalar).
- Controls that change values (to show the release comparison can detect something):
  `control_wrapping_sub` (`wrapping_add` -> `wrapping_sub` at the same sites) and
  `control_mask_30` (`& 31u32` -> `& 30u32`).

### Modes

- release: `rustc --edition=2021 -O` (as every experiment's `check.sh` builds; corrected in
  section 4: `check.sh` builds the harness with `-O`, the emitted library without it);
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
adds this section, `a15f2bf`; that file came from the three-mode `run.py` of `695620d`, and later
commits overwrite it with the five-mode run).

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
kernel. Negative control of the model comparison: the same run with the model told that release also
has overflow checks reports 5 unexpected rows, the release rows of the five planted defects,
with 186, 3210, 142, 66 and 12 per-input disagreements. It was first run from a scratch copy;
it is now reproducible as `run.py negctl-model` (section 9), which writes
`results/negctl-model.json` and exits 0 only when exactly those 5 rows are flagged.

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
`experiments/scalar-params/check.sh:345,350-351` for `heat_advance`). The hypothesis was that
the emitted functions keep the debug checks even though the harness is `-O`. (The reason first
written here, that overflow checks are a setting of the crate whose MIR is built, is wrong in
general; see section 9: the checks follow the crate where the code is code-generated, which is
the library only for a non-generic function without `#[inline]`.)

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

Deviation recorded before any split result was read: the first run with these modes stopped
when building the `overflow_policy` `plus_for_wrapping_add` library, because `-Dwarnings`
rejected the planted text `(a + b)` with `unused_parens` ("unnecessary parentheses around block
return value", at the two sites `else { (a + b) }` and `== 0u32 { (a + b) }`). That rejection is an
artefact of how the defect was parenthesised, not a safety check: the defect is now planted as
`a + b` without parentheses (the same value at all six sites, since `+` binds tighter than `^`
and `<`), and every mode is rerun with it. The `guarded_div` split builds had completed in that
run; their outputs were not recorded.

Refutation: if `split` panics on no input for a planted defect (for example because the `-O`
harness inlines the function and drops the check), the premise of #705 holds for the experiment
build as it stands; if `split` panics with the counts above, the experiments' existing harnesses
already run the emitted code with overflow checks on, and the gap is narrower than #705 states.
Per-input model agreement and the other conditions of section 2 apply unchanged.

## 5. Results with the split builds

Same environment; 65 runs (13 variants x 5 modes) in 13.8 s; `results/results.json`. With the
defect text of section 4, the release, debug and plain counts are those of section 3 again, and:

| Kernel | Variant | split: panics / differs | split_lib_O: panics / differs |
|---|---|---|---|
| guarded_div | plus_for_wrapping_add | 186 / 186 | 0 / 0 BLIND |
| overflow_policy | plus_for_wrapping_add | 3210 / 3210 | 0 / 0 BLIND |
| heat_advance | plus_for_wrapping_add | 142 / 142 | 0 / 0 BLIND |
| heat_advance | mask_dropped | 66 / 66 | 0 / 0 BLIND |
| shift_scalar | mask_dropped | 12 / 12 | 0 / 0 BLIND |
| guarded_div / overflow_policy | control_wrapping_sub | 0 / 296, 0 / 7331 | 0 / 296, 0 / 7331 |
| heat_advance / shift_scalar | control_mask_30 | 0 / 63, 0 / 7 | 0 / 63, 0 / 7 |

Unmodified copies: 0 panics, equal to the oracle, identical across all five modes. Model
disagreements: 0 in 65 runs. Panic messages as pre-registered. Unexpected outcomes: 0.

For these kernels, the `-O` harness does not remove the checks of a library built without `-O`:
the two split modes separate the library's flags from the harness's, and here the library's
decide. That holds because every kernel here is a non-generic `pub fn` without `#[inline]`, so it
is code-generated in the library crate. Section 9 shows that a `#[inline]` or a generic function
in the same library loses the checks under a `-O` harness.

## 6. Comparison with the safety-oracles model

| Case | Model (safety-oracles, Python) | rustc 1.97.0 | Status |
|---|---|---|---|
| G, `wrapping_add` as `+`, 326 committed rows | debug detected 186 (panic); release BLIND | debug and plain 186 panics, `attempt to add with overflow`; release 0 differing | agrees, input for input; now **tested** on rustc 1.97.0, x86_64 Linux |
| S, mask dropped, 42 inputs | debug detected 12 (panic); release BLIND | debug and plain 12 panics, `attempt to shift right with overflow`; release 0 differing | agrees, input for input; **tested** as above |
| O, `+` for `wrapping_add`, overflow-policy | release exit 0 (BLIND); debug detected (no count stated) | release BLIND; debug 3210 of 8584 (2 of the 13 functions only) | agrees |
| (new) heat_advance, both defects | not modelled at the kernel level | `+`: debug 142 of 231; mask: debug 66 of 231; release BLIND for both | agrees with this record's model |

The rustc semantics the model assumed (wrap and mask modulo 32 with overflow checks off; panic
with them on) were observed on every input used here. That is a test on these inputs, with one
rustc version on one host, not a proof.

What the model did not represent is the build: the safety-oracles record, and #705, read the
`-O` on the harness as "the emitted Rust is checked only in release". By the commands in the
repository (not run here: they need a Lean build), `scripts/check-generated.sh:67-72` builds the
emitted library without `-O`, and the split mode reproduces that shape on rustc: the planted
defects panic. For overflow-policy and scalar-params, whose harnesses link that library and
whose generated vectors include the overflowing and `s >= 32` inputs (sections 3 and 5, on the
reproduced inputs), and whose emitted functions are non-generic and carry no `#[inline]`
(every Rust function template of the printers is `pub fn $fn_name(...)` with no attribute and no
type parameter: `Evidentc/Target/Rust.lean:657,665,683`, `Evidentc/Target/RustIndexed.lean:135`,
`Evidentc/Target/RustF32Indexed.lean:135`, `Evidentc/Ir/U64Native/Rust.lean:113`; no
`#[inline` occurs under `Evidentc/`; the committed `guarded_div.rs` and the README-printed texts
agree), a `+` for `wrapping_add` or a dropped mask in the emitted code would make the
harness panic and `check.sh` fail. The premise of #705 is therefore **refuted for the experiment
harnesses that link `rust_build`'s library**, as far as these copies represent them, and holds
where the emitted Rust is built with `-O`: `tests/gpu-conformance` (`cargo build --release`,
which includes the emitted file as a module, for example
`tests/gpu-conformance/src/bin/overflow_policy.rs:25`, `run-overflow-policy.sh:39`) and any
library built with `-O` (`experiments/f32-transcendentals/check.sh:180`, binary32 code). It also
holds in another form for `storage-lowering`, which only compiles its emitted Rust through the
shared checker (`experiments/storage-lowering/check.sh:152,254`) and never runs it on vectors:
there the emitted Rust is executed in no profile.

Build profile per experiment (from an independent review that traced every `check.sh`; the line
numbers were spot-checked for overflow-policy, scalar-params, fixed-point, splitmix64,
wave-grid, contract-shrinking, bounded-u32, f32-transcendentals and storage-lowering):

| Experiment | Emitted library | Harness | Overflow checks in emitted code |
|---|---|---|---|
| overflow-policy | rust_build (no -O) check.sh:162 | -O --extern :175 | on |
| scalar-params (incl. heat_advance) | rust_build :125,:345 | -O --extern :166,:350 | on |
| splitmix64, fixed-point, bounded-u32, wave-grid, prefix-xor, refined-values, two-sum, dimensioned-quantities, metamorphic-relations, exp-f32, posterize-f32, assumed-ops | rust_build or the same flags inline (e.g. fixed-point:247) | -O --extern | on |
| contract-shrinking | rust_build :218 | -O :240-244 | on |
| bounded-u32 unit | rustc --test, no -O :151 | same crate | on |
| f32-transcendentals mutants | lib with -O :180 | -O | off (f32 code only) |
| storage-lowering | rust_build only | none | never executed |
| certifying-bfs, semiring-graph | handwritten, -O | -O | off (not emitted) |
| tests/generation step 8 | cargo test / cargo hack test, dev profile, RUSTFLAGS=-Dwarnings | - | on |
| tests/generation step 11 | cargo test --release (xorshift, constant shifts only) | - | off |
| tests/gpu-conformance | cargo build --release with #[path] mod generated | - | off |

"On" assumes the emitted functions stay non-generic and without `#[inline]` (section 9).

## 7. Proposal (not a change)

1. No new debug run is needed for the experiments that link `rust_build`'s library: their
   existing harness run already executes the emitted functions with overflow checks on. What is
   missing is a guard that keeps it so: nothing fails if `-O` is ever added to `rust_build`.
   The cheapest guard is a teeth case in the self-test of `scripts/check-generated.sh` (which
   every experiment's `check.sh` runs first): build a two-line library with `a + b` through
   `rust_build`, link a `-O` harness, and require a panic on `(0xFFFFFFFF, 1)`; and the same
   with `x >> s` on `s = 32`. Cost measured here for the same shape: 0.24 to 0.28 s per split
   build (library plus harness), under 0.03 s per run, so about 0.6 s for both cases, once per
   `check.sh`. A handwritten two-line library cannot catch the printer starting to emit
   `#[inline]` or a generic function, which would silently remove the checks (section 9). So the
   guard should also either check the emitted Rust for the absence of `#[inline]` and of generic
   functions, or build its library from the printer's own output form (a function printed by
   the Rust printer, with a `+` planted in it).
2. `tests/gpu-conformance` builds the emitted Rust in release. If its CPU-side comparison is
   meant as a falsifier of these defects, a `[profile.release] overflow-checks = true` in its
   Cargo.toml (or a debug build of the same binary) would cover it; its cost was not measured.
3. `tests/generation` already runs `cargo test` in the debug profile on the committed
   `guarded_div` and its 326 vectors, which by section 3 catches `+` for `wrapping_add` on 186
   rows; a planted `+` in `mutants.py` would make that a recorded teeth case.

## 8. Limitations

- `heat_advance` is a transliteration of the IR program, not the generated text; the
  overflow-policy kernel is the README's printed text for 2 of 13 functions. Only `guarded_div`
  is a committed generated file.
- The experiment inputs (overflow-policy's 8584 argument lists, scalar-params' 231 vectors) are
  reproduced in Python from the Lean definitions, not read from `lake exe generate vectors`; only
  the overflow-policy count is cross-checked (against the GPU record). The `shift_scalar` values
  of `x` are the safety-oracles record's choice, not committed vectors, and its oracle is not
  independent of the program.
- rustc 1.97.0 here; the repository's records name 1.97.1. One host (x86_64 Linux).
- No `check.sh` was run (it needs a Lean build), so the claim about the experiments' build is
  from reading the commands plus the split-mode reproduction, not from an observed `check.sh`.
- The conclusion about the experiments' build depends on the emitted functions being
  non-generic and without `#[inline]` (section 9); that is read from the printer templates, not
  enforced by any check.
- `storage-lowering` executes its emitted Rust in no profile, so nothing here bears on it.
- The split harness is built without `-Dwarnings` (`run.py`, `compile_mode`), which the real
  harnesses use; that lint level does not change code generation.
- The other experiments of section 1 (splitmix64, fixed-point, bounded-u32, contract-shrinking,
  wave-grid, and those with no printed text) were not run. Detection counts are on the listed
  inputs only.

## 9. Probe: where the overflow checks come from

Added after an independent review. `probe/lib.rs` holds the same two operations (`a + b`,
`x >> s`) as a plain `pub fn`, a `#[inline] pub fn` and a generic fn; it is built with
`rust_build`'s flags (no `-O`), and `probe/main.rs` calls each on `(0xFFFFFFFF, 1)` and `(1, 32)`
under `catch_unwind`, built once with `-O` and once without. Run by `run.py observe` (the last
record of `results/results.json`); rustc 1.97.0:

| Harness | plain fn | `#[inline]` fn | generic fn |
|---|---|---|---|
| `-O` | panic (`+` and `>>`) | no panic: 0 and 1 | no panic: 0 and 1 |
| no `-O` | panic | panic | panic |

So the checks follow the crate where the function is code-generated (for an inline or generic
function, the harness), not the crate that defines it. The emitted Rust keeps its checks under the
experiments' `-O` harnesses only because the printers emit non-generic functions without
`#[inline]` (section 6). This reproduces the reviewer's measurement; it is a test on one rustc
version, and rustc's cross-crate inlining heuristics could change it for small plain functions
in a later version.

## Reproduce

```
python3 -I research/debug-release/run.py predict   # model counts, no rustc
python3 -I research/debug-release/run.py observe   # about 15 s; writes results/results.json
python3 -I research/debug-release/run.py negctl-model   # wrong-model control; results/negctl-model.json
```
