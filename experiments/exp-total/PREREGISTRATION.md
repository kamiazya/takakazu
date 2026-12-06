# exp-total: pre-registration

This document was written before any definition, proof or check of the experiment. It fixes the
question, the design, the hypotheses with their predictions, which part is proven by the kernel,
by reasoning in Lean core, or over ℝ with mathlib, the negative controls, the tests, the
acceptance conditions, the stopping rule and what would refute each hypothesis, so that the
results in `README.md` can be read against it. It is not updated as the work changes; a later
deviation is recorded in `README.md` with its reason.

Notation: `u = 2^-24`. `rne` is `Evidentc.Binary32.rne`, `eval` is `F32Program.eval` (the IR's
semantics, over `rne`). `T = 2^128 − 2^103` is the overflow threshold (`Binary32Real.overflowThreshold`):
an exact result of magnitude at least `T` rounds to `±∞`. Three `f32` constants, each written as an
exact decimal literal of at most 20 digits (`Binary32.literalOk`):

| Name | Bits | Value | Why |
|---|---|---|---|
| `P` | `0x42AE0001` | `87.00000762939453125` | the successor of `87`: `x < P` is `x ≤ 87` for every non-NaN `x` |
| `H` | `0x42B17218` | `88.72283935546875` | the least `f32` with `e^x ≥ T`: `e^H = T·(1 + 2.74·10^-7)`, and its predecessor `0x42B17217` has `e^x = T·(1 − 7.36·10^-6)` |
| `L` | `0xC2CFF1B4` | `−103.972076416015625` | the least `f32` with `e^x > 2^-150`: `e^L = 2^-150·(1 + 6.7·10^-7)`, and its predecessor `0xC2CFF1B5` has `e^x = 2^-150·(1 − 7.0·10^-6)` |

(The values were computed with Python's `decimal` at 60 digits before this document was written;
the proofs recompute what they use.) `−L` is the literal `103.972076416015625`; a literal cannot be
negative, so `x < L` is written `−L < 0 − x`.

## 1. Question

Issue #455: `Evidentc.Ir.Exp.program` has a value only on part of the `f32` line, and nothing says
on which part. `Binary32Real.exp_f32_error` (`experiments/binary32-real`) proves that for finite `x`
with `|x| ≤ 87` the program returns a finite `z` within `6·u·e^x`, but that is stated over ℝ with
mathlib; a caller that guards the argument with the IR's own operations has no theorem that its
guarded call is `some`, and a caller that needs `e^x` on all of `f32` (for example `e^(−s)` for an
unbounded square `s`) cannot splice the program at all, because one `none` operand makes the whole
`selectLt` around it `none` (`selectLt` evaluates all four operands).

The issue asks for (A) a variant total on all `f32`, or (B) a theorem that `Exp.value rne x` is
`some` on `−87 ≤ x ≤ 87`. This experiment answers both:

- **(B')** the theorem of (B), and the same in the form a caller uses: a guard written with
  `selectLt`, whose output `Exp.value rne` always has a value;
- **(A)** a program `ExpTotal.program`, built from today's `FExpr` operations and a splice of
  `Exp.program`'s declarations, with no change to `Evidentc/`: a value on every bit pattern, the
  value of `Exp.program` on `|x| ≤ 87`, `+∞` exactly where the correctly rounded `e^x` is `+∞`,
  `+0` exactly where it is `+0`, the input NaN unchanged, and an error bound everywhere else.

## 2. Design fixed before the implementation

### 2.1 What `FExpr` offers, and what it does not

`FExpr` has the comparison and choice `selectLt a b t f` (IEEE 754 compareQuietLess: false on a
NaN and on two zeros), and `FExpr.min`, `FExpr.max`, `FExpr.clamp` written with it. That is enough;
nothing in `FExpr` blocks (A). What is missing, and how the design works around it, without
proposing an addition:

- **No negative literal and no negation.** `x < −87` is written `87 < 0 − x`; `0 − x` is exact
  (`ExpF32.SinCosBound.zero_sub_exact` proves the same over ℝ).
- **No infinite literal** (`literalOk`) and `ofBits` has no value on the pattern of `+∞`. `+∞` is
  produced as `1.0 / (q − q)` with `q = selectLt x P x P`, which is the finite `P` whenever this
  value is selected (`x ≥ H` or `x = +∞`), so `q − q = +0` and `1 / +0 = +∞` are concrete
  computations the kernel decides. (`(x·10^19)·(x·10^19)` was rejected: its overflow on every
  `x ≥ H` needs a range argument; `1 / (x − x)` was rejected: it is a NaN at `x = +∞`.)
- **No NaN test.** A NaN fails every `<`, so the last `else` of the chain is `x` itself.
- **Choice evaluates both values.** A guard on the *result* does not help; every operand must have
  a value on every input. See 2.3.

### 2.2 The program

One `f32` parameter `x`. Declarations, in order (names of `Exp.program`'s declarations prefixed
`e_`, its parameter `x` renamed `a`):

```
nx  = 0.0 - x
h   = x * 0.5
a   = selectLt x P (selectLt nx P x h) h       // x on |x| ≤ 87, else x / 2
e_t, e_k, e_r, e_p = Exp.program's t, k, r, p, reading a
tc  = selectLt e_t 254.0 (selectLt 1.0 e_t e_t 1.0) 254.0   // e_t clamped to [1, 254]; NaN → 254
e   = e_p * bitcast<f32>(u32(tc) << 23)        // Exp.program's result, with tc for t
sq  = e * e
q   = selectLt x P x P
inf = 1.0 / (q - q)
result = selectLt (−L) nx 0.0                  // x < L, −∞ included:   +0
         (selectLt x P (selectLt nx P e sq)    // −87 ≤ x ≤ 87: e;   L ≤ x < −87: sq
         (selectLt x H sq                      // 87 < x < H:    sq
         (selectLt P x inf x)))                // x ≥ H, +∞ included: +∞;   NaN: x
```

- **Halving.** Outside `|x| ≤ 87`, `e^x = (e^(x/2))^2` with `x / 2 = x·0.5` exact (a normal `x`
  with `|x| > 87` halves to a normal number) and `|x/2| ≤ 52` inside `Exp.program`'s proven domain.
  One splice serves both branches. The branch covers `[L, −87)` (results down into the subnormal
  range) and `(87, H)` (results up to the largest finite `f32`).
- **Thresholds.** `−87` and `87` are the ends of `exp_f32_error`'s domain, so the program *is*
  `Exp.program` there. `H` and `L` are the points where the correctly rounded `e^x` becomes `+∞`
  and `+0`, so the two constant branches return the correctly rounded value, not an approximation.
- **The clamp of `t` (`tc`).** It exists only so that totality is a theorem of Lean core:
  `u32(tc)` lies in `[1, 254]` for every bit pattern of `e_t`, so the bit cast has a value whatever
  `a` is, without any analysis of rounding. Where `Exp.value` has a value, `u32(tc) = u32(t)`, so
  the clamp changes nothing there (H4). Without it, totality rests on `exp_f32_error` (mathlib),
  because Lean core has no monotonicity of rounding and the kernel cannot enumerate the
  `2.2·10^9` patterns of `|x| ≤ 87`.
- **Predicted static cost:** 41 operations (`Exp.program`'s 26, the clamp 2, and 13 others),
  counted by `Evidentc.Cost` on the emitted function; information only.

### 2.3 The guard of (B')

`ExpTotal.guard : FExpr` is `selectLt x P (selectLt nx P x 0.0) 0.0` (with `nx = 0.0 − x`): `x`
when `|x| ≤ 87`, `+0` otherwise, NaN and infinities included. `ExpTotal.accepts x` is its test over
`rne`: `lt x P && lt (sub 0 x) P`. A caller writes the guard, splices `Exp.program` on its output,
and selects its own value where `accepts` is false.

### 2.4 Name, placement, reuse and layers

- A new experiment `experiments/exp-total`. Nothing under `Evidentc/`, `std/`, `.github/`,
  `scripts/` or another experiment changes. The unit proposed for `governance/units.json`
  (section 9) is appended when the experiment is implemented, not now.
- **Two layers in one package**, as in `experiments/exp-realization-choice`:
  - **core** (Lean core and evidentc only): the program, its value over every `Binary32Ops`,
    `checked`, the guard, H1–H4 and H6's bit form, the Lean halves of the controls, and the
    generator `Main.lean` (`rust`, `wesl`, `vectors`, `manifest`, `cost`). `check.sh` checks that
    no core module imports mathlib, and runs every core Lean process under 4 GiB.
  - **bound** (mathlib v4.19.0 through `experiments/binary32-real`, and `experiments/exp-f32` for
    `zero_sub_exact` and `signedUnits_eq`): H5–H9.
- **Reuse:** `Exp.program`, `Exp.value`, `Exp.program_evalWith` (core); `exp_f32_error`,
  `reduce`, `mul_err`, `Rounded.abs_sub_le`, `overflowThreshold`, `ofBits_shift`,
  `toU32_of_pos` (binary32-real); `zero_sub_exact`, `signedUnits_eq`, `exactRat_grid`
  (exp-f32); the checked lowerings `F32Program.toRust_evalF32`, `F32Program.toWgsl_evalF32`;
  `scripts/f32_results.rs`, `scripts/check-generated.sh`, `scripts/cost-check.py`,
  `scripts/tested-claims.py`, `scripts/check-axioms.py`.
- **The renaming** of `Exp.program`'s declarations is a 15-line function in the experiment, with
  the renamed declarations equal to an explicit list by `decide` (as `polyProgram_eq` in
  exp-realization-choice). `AssumedOps.Channel.rename` does the same, but requiring assumed-ops
  would bring mathlib into the core layer's dependency closure; the duplicate is recorded in
  `README.md` as the second instance of a renaming (section 9).

## 3. Hypotheses

Each hypothesis is marked with how it is established: **kernel** (`decide` / `decide +kernel` on
finitely many concrete cases), **core** (a Lean proof in Lean core and evidentc, by reasoning on
bit patterns and natural numbers), **mathlib** (a proof over ℝ), or **tested**.

- **H1 (the program; core, kernel).** `ExpTotal.program.checked = true` (kernel). Its declarations
  `e_t`, `e_k`, `e_r`, `e_p` are `Exp.program`'s renamed (kernel). Over every `Binary32Ops`,
  `program.evalWith ops [.inr x] = ExpTotal.value ops x`, a function written with the operations
  of `ops` (core, by unfolding as `Exp.program_evalWith`).
- **H2 (totality; core).** For every `x : BitVec 32`, `∃ z, ExpTotal.program.eval [.inr x] = some z`.
  The one lemma: for every bit pattern `t`, `toU32 (clamp t) = some w` with `1 ≤ w ≤ 254`
  (core, from `lt`'s definition through `signedUnits`), and `ofBits (w <<< 23)` is `some` for each
  of those 254 words (kernel). Every other operation of `rne` is total.
- **H3 (special values; core, kernel, mathlib).** For every `x`:
  (a) `isNaN x` → the result is `x`, the same bits (not the canonical NaN of `rne`'s arithmetic);
  (b) `x = +∞`, or `x` finite and `¬ lt x H` → the result is `0x7F800000` (`+∞`);
  (c) `x = −∞`, or `x` finite and `lt (−L) (sub 0 x)` → the result is `0x00000000` (`+0`).
  Core, by the `lt` lemmas of `Evidentc.Binary32` and the selection; `1.0 / (P − P) = +∞` by the
  kernel. The conditions are the program's own comparisons. That `0 − x` is exact, so that
  `lt (−L) (sub 0 x) ↔ toReal x < L` and the tests on `nx` are the intended ones, is proven in the
  bound layer (`zero_sub_exact`); in the core only its sign is used (`0 − x` is negative for a
  positive finite `x`, needed in (b)), attempted from `roundSum`'s definition and otherwise moved
  to the bound layer.
- **H4 (agreement with `Exp.program`; core).** For every `x` with `accepts x` and every `z`,
  `Exp.value rne x = some z → ExpTotal.program.eval [.inr x] = some z`. More generally, the
  clamped splice has the value of `Exp.value` wherever `Exp.value` has one.
- **H5 (B: `Exp.value` has a value on `[−87, 87]`; mathlib).** For every finite `x` with
  `|toReal x| ≤ 87`, `∃ z, Exp.value rne x = some z ∧ isFinite z ∧ |toReal z − e^x| ≤ 6·u·e^x`.
  A corollary of `exp_f32_error` and `Exp.program_eval`; expected in under 20 lines.
- **H6 (B': the guard; mathlib, core).**
  (a) `accepts x = true ↔ isFinite x ∧ |toReal x| ≤ 87` (mathlib, with `signedUnits_eq` and
  `zero_sub_exact`);
  (b) `accepts x = true ↔ (x &&& 0x7FFFFFFF).toNat ≤ 0x42AE0000` (core attempted; if it exceeds
  its budget in section 7, proven in the bound layer instead and reported);
  (c) for every `x`, `∃ z, Exp.value rne (guardVal x) = some z ∧ isFinite z`, where `guardVal` is
  the guard's value over `rne` (mathlib, from (a), H5 and `Exp.value rne 0 = some 0x3F800000` by
  the kernel). (c) is what lets a caller with this guard drop the `Option`.
- **H7 (error on `|x| ≤ 87`; mathlib).** For every finite `x` with `|toReal x| ≤ 87`, the program
  returns `Exp.value`'s `z`, so `|toReal z − e^x| ≤ 6·u·e^x`. From H4, H5, H6(a).
- **H8 (error on `(87, H)`; mathlib).** For every finite `x` with `87 < toReal x` and `lt x H`, the
  program returns a finite `z` with `|toReal z − e^x| ≤ 13.0001·u·e^x`
  (`(1 + 6u)^2·(1 + u) − 1 < 13.0001·u`; `x·0.5` exact; `e·e` below `T` by the margin of `H`'s
  predecessor, `7.36·10^-6 ≫ 13.0001·u`; `mul_err` covers the top binade). Also: `e^x < T` there,
  and `e^x ≥ T` for finite `x ≥ H`, so the `+∞` of H3(b) is the correctly rounded value and no
  finite `x` below `H` returns `+∞`.
- **H9 (error below `−87`; mathlib).** For every finite `x` with `¬ lt x L` and `toReal x < −87`,
  the program returns a finite `z ≥ 0` with `|toReal z − e^x| ≤ 13.0001·u·e^x + 2^-150`
  (`Rounded.abs_sub_le` for a subnormal or zero product). For every finite `x` with `lt x L`,
  `e^x < 2^-150`, so `+0` is the correctly rounded value and `|0 − e^x| < 2^-150 < e^L`: the
  form "`|result − e^x| ≤ e^threshold`" of the request, with the threshold `L`.
- **H10 (lowerings; core, tested).** `F32Program.toRust_evalF32` and `toWgsl_evalF32` apply (the
  program is checked), so the Rust and WGSL ASTs return `ExpTotal.value` over every binary32
  interface. rustc 1.97.1 `-Dwarnings` accepts the emitted Rust and naga-cli validates the emitted
  WGSL (`scripts/check-generated.sh`).
- **H11 (exhaustive CPU run; tested).** Rust 1.97.1, release, x86_64 Linux, the emitted function
  on all `2^32` bit patterns, against `(x as f64).exp()`:
  - `16777214` NaN inputs return their own bits;
  - `1020169705` inputs (`0x42B17218` to `0x7F800000`) return `+∞`;
  - `1018170956` inputs (`0xC2CFF1B5` to `0xFF800000`) return `+0`;
  - the other `2239849421` inputs return a finite value within the bound of H7, H8 or H9 for their
    range (`2237399042` in `|x| ≤ 87`, `225815` in `(87, H)`, `2224564` in `[L, −87)`).
  Prediction (information, not acceptance): the largest relative error is below `3·u` on
  `|x| ≤ 87` and below `5·u` on `(87, H)`. The f64 reference's own error (Rust's `f64::exp`
  promises no precision; glibc's is about `2^-52` relative) is about `10^-8·u` and is reported, not
  assumed away silently.
- **H12 (Lean vectors; tested).** On the Lean vectors (both neighbours and the values `L`, `−87`,
  `87`, `H` ± 2 ulps; `±0`; `±∞`; quiet, signalling and negative NaNs; the smallest and largest
  subnormal and normal values of both signs; `0x42B10000`; and a grid of 200 points on `[−110, 95]`),
  the compiled Rust returns the Lean value with bit equality, NaNs included (`scripts/f32_results.rs`).

Optional, not acceptance conditions:

- **O1 (GPU).** If the host of `experiments/gpu-conformance` runs the emitted WGSL with only a new
  shader and input list (`cargo --offline --locked`, no new crate), the results on lavapipe on the
  finite inputs of H12's vectors and a `2^20` sample of `[L, H)` are recorded as observations. No
  tolerance is claimed: WGSL may round either way and reassociate, and under the Finite Math
  Assumption (§ 15.7.2) NaN, infinite and subnormal values may be indeterminate or flushed, so
  H3's special values are claims about the IR and Rust only. If the reuse needs more, it is
  recorded as not done.
- **O2 (cost).** The static cost against a committed `cost.json` (`scripts/cost-check.py`).

## 4. Negative controls

Each mutant is a copy of the program with one change, defined beside the real one in the core.
Each must be refuted through the stated channel; a control that is not refuted fails the
experiment.

| # | Mutant | Refuted by |
|---|---|---|
| 1 | No clamp: `tc := e_t` | Kernel: `eval` at `0x7FC00000` (NaN) and at `0x7F800000` is `none`, so H2 fails for it. Exhaustive Rust: not applicable (Rust saturates `as u32`), which is recorded as the reason the control is at the IR level |
| 2 | `H` one ulp lower (`0x42B17217`) | Kernel: the mutant returns `+∞` at `0x42B17217`; mathlib: `e^x < T·(1 − 7·10^-6)` there, so H8 fails for it. Exhaustive Rust: 1 input outside the bound |
| 3 | No `+∞` branch: `x ≥ H` returns `sq` | Kernel: at `0x7F800000` the mutant does not return `+∞` (predicted NaN). Exhaustive Rust: the `+∞` count differs |
| 4 | No flush: `x < L` returns `sq` | Kernel: at `0xFF800000` the mutant does not return `+0` (predicted NaN). Exhaustive Rust: the `+0` count differs |
| 5 | NaN returns `+0` (last `else` is `0.0`) | Kernel at `0x7FC00000`. Exhaustive Rust: the NaN count differs |
| 6 | No halving: `a := x` and `sq := e` | Exhaustive Rust: inputs in `[88.38, H)` outside H8's bound (predicted: about half the true value, since `k = 128` while the scale stays `2^127`); kernel: the bits at `0x42B10000` recorded |
| 7 | `P` replaced by `87` (`x < 87`) | Kernel: at `0x42AE0000` the mutant returns `sq`, and H4 fails if those bits differ from `Exp.value`'s. If they are equal the mutant is recorded as equivalent at that input, not as detected |
| 8 | The checkers | The H11 checker rejects a copy of the emitted function with one constant of the bound changed by one ulp; the H12 check rejects a vector changed by one ulp; `tested-claims.py teeth` on the manifest |

## 5. What is proven, tested and assumed

| Statement | Kind |
|---|---|
| H1 checked and renaming, constants' bits, `1/(P−P) = +∞`, `ofBits` on 254 words, controls 1–5 and 7 | proven, kernel (`decide`, `decide +kernel`) |
| H1 value, H2 totality, H3 special values, H4 agreement, H6(b) | proven, core (no mathlib) |
| H5 (issue's (B)), H6(a)(c), H7, H8, H9, control 2's real half | proven, mathlib |
| H10's lowering theorems | proven, core (existing library theorems) |
| rustc, naga, H11, H12 | tested: that compiler, that machine, those inputs |
| Rust's `f32` is binary32 round-to-nearest-even; the AST semantics and printers match rustc and naga | assumed (`rust_f32_is_ieee_binary32`, `target_semantics_faithful`) |
| WGSL accuracy, special values on a GPU | not claimed (O1 is information) |

H11 is a run over every input of one binary on one machine; it is reported as that, not as a
guarantee about other platforms.

## 6. Acceptance conditions

1. `lake build` checks H1–H10 and the Lean halves of the controls; `Axioms.lean` prints their
   axioms and `scripts/check-axioms.py` accepts them (`propext`, `Classical.choice`,
   `Quot.sound` only). No `sorry`, `admit`, `native_decide` or new axiom.
2. The core modules and the generator import neither mathlib nor the bound layer.
3. H10–H12 hold with the counts above and zero inputs outside the bounds.
4. Every control of section 4 is refuted through its channel (control 7 may be equivalent, as
   stated).
5. `tested-claims.py verify` and `teeth` pass; `python3 -I scripts/lint-experiments.py --strict .`
   reports no `E` finding.
6. Nothing outside `experiments/exp-total/` changes but the unit appended to
   `governance/units.json`.

The predictions (cost 41, the largest errors of H11, the NaN of controls 3 and 4) are not
acceptance conditions; a different value is reported as a failed prediction.

## 7. Stopping rule

- **Lines.** Core layer (program, value, H1–H4, H6(b), controls, generator) expected under 700
  lines of Lean, bound layer (H5–H9) under 450, checkers (Rust, Python, `check.sh`) under 400. The
  work stops if the core passes 1200, the bound layer 800, or the checkers 700; what is proven is
  reported and the rest is reported as not proven, not weakened.
- **Per part.** H2's clamp lemma: 300 lines; if it does not close, totality is proven in the bound
  layer from H5 (a deviation: the program is then not eligible for `evidentc-core` as core-only).
  H6(b): 150 lines, then moved to the bound layer. H9's subnormal part: 200 lines; if it does not
  close, it is reported as not proven and that range rests on H11 only. No threshold, constant or
  branch of section 2 is changed after a test result is seen; a change is a deviation with its
  reason.
- **Resources.** A Lean process above 8 GiB, or a single `decide` above 10 minutes, stops that
  approach; H11 runs once, single-threaded or parallel, and is not re-run with a looser bound.
- **Bound constants.** If `13.0001` does not close, the constant proven is reported; a bound is
  never widened to pass a test.

## 8. What would refute

- **H1–H4:** a bit pattern on which the program has no value, or a value other than the stated
  one; found by a proof failing and then a kernel evaluation of that input, recorded.
- **H5–H6:** a finite `x` in `[−87, 87]` where `Exp.value rne x` is `none`, or an `x` where
  `accepts` differs from `|x| ≤ 87`; this would contradict `exp_f32_error` or the guard's design,
  and is reported with the input.
- **H7–H9:** no proof at the stated constant; the constant proven is reported. An input of H11
  outside the bound refutes either the proof's link to the program, Rust's arithmetic, or the
  checker, and is reported with the input; the bound is not widened.
- **H8's boundary claim:** an `f32` below `H` with `e^x ≥ T`, or one at or above `H` with
  `e^x < T` (the constants of the notation table would be wrong).
- **H11–H12:** a count different from section 3, or a bit difference from the Lean vectors.
- **A control not refuted:** the property or checker it targets is too weak; the claim it supports
  is invalid until that is fixed.

## 9. Scope and placement

In scope: `e^x` on every `f32` input in the IR's semantics, the guard and theorems of (B'), the
bounds above, the Rust and WGSL lowerings, and the tests and controls above.

Out of scope: correct rounding (the finite results are within the stated bounds, not correctly
rounded; only the `+∞` and `+0` branches are); a WGSL tolerance; changing `Exp.program` or any
module of `Evidentc/`; `exp` of other formats; the behaviour of `Exp.value` itself on
`87 < |x| < 88.38`, where it also has a value (`k = 127`) but no bound is proven, which is
recorded by a few kernel evaluations and not claimed.

**Placement** (docs/placement-policy.md). Two units are proposed:

- `exp-total/program` — the program, its value, checked, totality, special values, agreement with
  `Exp.program` and the guard, Lean core and evidentc only — for **`evidentc-core`** by
  incubation, as `f32-transcendentals/log` is: it would later become `Evidentc/Ir/ExpTotal.lean`
  beside `Exp.lean`, in its own pull request. It needs no new `FExpr` operation; it is definitions
  on what the core has, so it is a *small addition* in the policy's sense, with this experiment as
  the incubation evidence. If H2 has to move to the bound layer (section 7), the unit is not
  eligible for `evidentc-core` and is proposed for `model-kernel`.
- `exp-total/bound` — H5–H9 — for **`model-kernel`**, as `exp-f32/package` holds the other mathlib
  bounds of IR programs; `shared-math` is excluded because the proofs require evidentc. H5, being
  a corollary of `exp_f32_error`, would sit better in `experiments/binary32-real/Binary32Real/Exp.lean`;
  that is a separate change to that experiment, proposed in `README.md`, not made here.

Whether a further core addition is justified: no new operation is (selectLt suffices; an infinite
constant or a NaN test would only shorten the program). A generic renaming of `FExpr` variables
for splicing a program into another would be the second instance (after
`AssumedOps.Channel.rename`), and is recorded in `README.md` as a candidate small addition, not
proposed here.
