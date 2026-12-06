# exp-f32: pre-registration of `log`

> **Moved.** This pre-registration was written and committed in `experiments/exp-f32`, and
> moved here unchanged below this note when the mathlib-free part of `log` (the program, its
> lowerings, the generator and the tests) moved to `experiments/f32-transcendentals`, so that
> this part depends on Lean core and evidentc only. The error bound stayed in
> `experiments/exp-f32` (`ExpF32/LogBound.lean`, with mathlib). The text below names the
> places before the move: the new modules are `F32Transcendentals/Log.lean` and
> `F32Transcendentals/LogKernel.lean` of this directory, the `README.md` it refers to is the one
> of this directory, and acceptance condition 1 is checked by `experiments/exp-f32/check.sh`.

This section was written before the definition of the `log` program, its proofs and its
checks. It fixes the hypotheses, the expected bound, the negative controls and the acceptance
conditions, so that the results in `README.md` can be read against it. It is not updated as
the work changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

`docs/transcendentals.md` rules out lowering `log` to a platform function (Rust leaves the
precision of `f32::ln` unspecified) and leads to an approximation written as a program of the
shared `f32` IR, as for `exp`. The IR has no bit cast from `f32` to `u32`, so the exponent of
the argument cannot be read from its bits. Can the natural logarithm be written with the IR's
present operations only (`+`, `-`, `*`, `/`, decimal literals and `selectLt`), lowered to Rust
and WGSL by the existing checked lowerings, with an error bound against mathlib's `Real.log`
proven on every positive normal `f32` input?

## 2. Design fixed before the implementation

- **Exponent.** The exponent is found by comparisons (`selectLt`) and exact scalings by powers
  of two: an input below `1` is first scaled up by `2^64 · 2^63`, then seven levels halve the
  binary exponent (`y ≥ 2^j` gives `y / 2^j` and `e + j`, `j = 64, 32, ..., 1`), so that
  `y ∈ [1, 2)`; a last comparison with `√2` (a binary32 value just below it) halves `y` again
  when it is above, so that `m ∈ [√2/2, √2)`. The exponent `e` is an integer held in an `f32`
  value with a bias, removed by one exact subtraction. The scalings are divisions by `2^j`
  (the decimal literals of `2^-64` and `2^-32` exceed the 20 significant digits that the IR
  admits). About 60 operations in all, against about 25 for a program with a bit cast.
- **Mantissa.** `f = m - 1` (exact), `s = f / (f + 2)`, `z = s·s`,
  `p = z·(1/3 + z·(1/5 + z·(1/7 + z/9)))`, `ln m ≈ 2s + 2s·p`: the series
  `ln m = 2·atanh(s) = 2·Σ s^(2k+1) / (2k+1)` up to `s^9`.
- **Result.** `e·ln2Hi + (ln m + e·ln2Lo)`, with the split of `ln 2` of `exp`
  (`Evidentc.Ir.Exp.ln2Hi`, `Evidentc.Ir.Exp.ln2Lo`), `e·ln2Hi` exact.
- **Integers.** No conversion to an integer is needed. Were one needed, it would be `trunc`
  of a value with a bias, not `floor`.
- **Placement.** New modules in `experiments/exp-f32`; nothing under `Evidentc/` and nothing of
  `exp` changes.

## 3. Hypotheses

- **H1 (bound, proven).** For every finite `x` with `x ≥ 2^-126` (the positive normal
  numbers, `2^-126 ≤ x < 2^128`), the program returns, in the IR's semantics
  (`Evidentc.Binary32.rne`), a finite `z` with `|z - ln x| ≤ c·u·|ln x|`, `u = 2^-24`.
  Expected `c`: about `5.3` (rounding of `f + 2` and of the quotient, `2u`; the last sum of
  the series, `u`; the polynomial and the truncation of the series, about `0.2u`; for `e ≠ 0`,
  the two sums of the reconstruction, about `2u` relative to `|ln x| ≥ 0.3466`). The theorem
  will state `c = 5.5` or a smaller round value if the proof gives one. At `x = 1` the bound
  says `z = 0` exactly.
- **H2 (measured error).** On every positive normal `f32` input (`2^31 - 2^24 - 2^23`, that is
  `2130706432`, bit patterns `0x00800000` to `0x7F7FFFFF`), the compiled Rust function is
  within the proven bound of `ln x` computed in `f64`, and its largest relative error is at
  most `3·u` (a prototype measured `2.95·u`, `1.97` ULP).
- **H3 (lowering).** The Rust and WGSL ASTs, from the checked lowerings, return the program's
  value over every binary32 interface; rustc and naga accept the emitted code; the compiled
  Rust has the bits of the IR program on the Lean vectors, which an independent Python
  implementation with exact rational arithmetic reproduces.
- **H4 (outside the domain).** The program has a value (no `none`) on every bit pattern: it
  uses no conversion and no bit cast. It is not claimed to approximate `ln x` there; the
  values at `±0`, a negative number, a subnormal, `+∞` and a NaN are recorded as they are.

## 4. Negative controls

Each mutant below is a copy of the emitted Rust with one change, run by the same exhaustive
check over the positive normals. Each must fail it (at least one input outside the proven
bound):

1. a wrong series coefficient: `1/5` replaced by `1/4`;
2. a wrong exponent step: the increment of `e` at the level `j = 1` (`+ 1`) replaced by `+ 2`;
3. a missing low part of `ln 2`: `ln2Lo` replaced by `0`.

And the Python check of the Lean vectors must reject a vector whose result is changed by one
unit in the last place.

## 5. Acceptance conditions

The experiment accepts H1 to H3 when all of these hold:

1. `lake build` of `experiments/exp-f32` checks the bound theorem, and its axioms are
   `propext`, `Classical.choice` and `Quot.sound` only.
2. The exhaustive Rust check finds no positive normal input outside the bound, and each
   negative control finds at least one.
3. The vectors of the Lean program match the Python implementation and the compiled Rust
   under bit equality up to NaN.
4. The outputs of `exp` (`generate rust`, `wesl`, `vectors`, `convert-vectors`, `manifest`,
   `cost`) are byte for byte those before the change.

H2's figure of `3·u` is a prediction, not an acceptance condition; a larger measured error
within the proven bound is reported as a refutation of H2 only. A measured error above the
proven bound refutes the assumption that Rust's `f32` arithmetic is the model's, or the
accuracy of the `f64` reference, and is reported as such. If the proof does not reach `5.5`,
the bound proven is reported with its value.
