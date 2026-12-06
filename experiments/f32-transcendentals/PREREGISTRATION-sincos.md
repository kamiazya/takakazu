# exp-f32: pre-registration of `sin` and `cos`

> **Moved.** This pre-registration was written and committed in `experiments/exp-f32`, and
> moved here unchanged below this note when the mathlib-free part of `sin` and `cos` (the
> programs, their lowerings, the mutants, the generator commands and the tests) moved to
> `experiments/f32-transcendentals`, so that this part depends on Lean core and evidentc only.
> The error bound stayed in `experiments/exp-f32` (`ExpF32/SinCosBound.lean`, with mathlib).
> The text below names the places before the move: the module of the programs is now
> `F32Transcendentals/SinCos.lean` of this directory, the `README.md` it refers to is the one
> of this directory, the manifest and the cost of `sin` and `cos` are those of
> `generate sincos-manifest` and `sincos-cost.json` here, and the axioms of the bound are
> printed by `experiments/exp-f32/check.sh`. What the move changed against H6 is recorded in
> `README.md`.

This document was written before the definitions, the proofs and the checks of `sin` and `cos`
in this experiment were committed. It fixes the hypotheses, the scope, the acceptance criteria
and the negative controls of that addition, so that the results in `README.md` can be read
against it. It is not updated as the experiment changes; a later deviation is recorded in
`README.md` with its reason. The exponential function of this experiment predates this
document and is not pre-registered here.

The numbers in the predictions below come from a simulation of the planned program with
NumPy's `float32` arithmetic on every `f32` value of the domain, against NumPy's `float64`
`sin` and `cos`, run before this document was written. It is a test of a prototype outside
the repository, not a proof and not one of the checks of this experiment.

## 1. Question

Can `sin` and `cos` on `f32` be written as programs of the shared IR (`Evidentc.Ir.F32Program`)
from its own operations, without changing `Evidentc/`, with an error bound relative to the
exact function that is proven in Lean with mathlib on a stated domain, including near the
zeros of the functions, and lowered to Rust and WGSL by the existing checked lowerings?

## 2. Scope

- Domain: every finite `f32` value `x` with `|x| ≤ π` (as a real number), that is
  2157060022 bit patterns, both zeros included. Outside it nothing is claimed.
- The program (one for `sin`, one for `cos`, with the same declarations): `k = round(x·2/π)`
  by `trunc(x·2/π + 4.5) - 4` (truncation with an offset, no `floor`, which the IR does not
  have); `r = x - k·π/2` by a Cody–Waite reduction with `π/2` split into three `f32` values;
  the Taylor polynomials of degree 9 for `sin r` and degree 10 for `cos r` in Horner's form in
  `r²`; the quadrant `q = ki - 4·trunc(ki/4)` with `ki = k + 4`, and the result chosen with
  `selectLt`.
- Files: a module of its own in `experiments/exp-f32` for the programs and their lowerings
  (Lean core and evidentc), and one for the error bound (mathlib, through
  `experiments/binary32-real`, which is not changed). The polynomial step with a subtraction
  is proven in the new module, under a name that tells it belongs to `sin` and `cos`.
- Not changed: `Evidentc/`, `std/`, `experiments/binary32-real`, the protected files of the
  placement policy. `governance/units.json` gets exactly one new unit.

Out of scope: arguments outside `[-π, π]` (a wider reduction), `tan` and the inverse
functions, a GPU run of the new functions, and a proven tolerance between CPU and GPU.

## 3. Hypotheses and predictions

- **H1 (error bound, proof).** For every finite `f32` `x` with `|x| ≤ π`, each program
  returns, in the IR's semantics (`Binary32.rne`), a finite `z` with
  `|z - sin x| ≤ C·u·|sin x|` (and `|z - cos x| ≤ C·u·|cos x|` for `cos`), `u = 2^-24`,
  against mathlib's `Real.sin` and `Real.cos`, with no axiom beyond `propext`,
  `Classical.choice` and `Quot.sound`. The Taylor remainders are bounded with
  `Complex.exp_bound`. Prediction: `C ≤ 4` for both (a hand estimate before the proof gives
  about 3.9 for `sin` and 3.7 for `cos`). A proof with a larger constant is recorded as a
  refutation of the prediction, not as a failure of H1.
- **H2 (lowering, proof).** The Rust and WGSL ASTs of both functions return the program's
  value over every binary32 interface, from `Evidentc.Ir.F32Program.toRust?_eval` and
  `Evidentc.Ir.F32Program.toWgsl?_eval`, without a change to `Evidentc/`.
- **H3 (independent implementation, test).** The Lean vectors of both programs equal an
  implementation in Python with exact rational arithmetic on every vector input, and are within
  the proven bound of `sin x` and `cos x` computed with Python's `decimal` module at 60 digits
  on the vector inputs in the domain.
- **H4 (measurement on every input, test).** The compiled Rust has the bits of the IR program
  on every vector input, and is within the proven bound (with a margin for the reference) of
  Rust's `f64::sin` and `f64::cos` on every one of the 2157060022 inputs of the domain.
  Prediction from the simulation: the largest relative error is 1.93·u for `sin` (at
  `x ≈ 3.13962`) and 2.02·u for `cos` (at `x ≈ 2.35974`), about 1.42 and 1.44 ULP of the
  exact result; a largest error outside `[1.8, 2.2]·u` refutes the prediction.
- **H5 (negative controls, test).** Three mutants of the program, each emitted through the same
  generator and run through the same measurement:
  - (a) the quadrants 1 and 3 exchanged: predicted outside the proven bound (simulation: a
    relative error near `2^25·u`), so caught;
  - (b) the last coefficient of the `sin` polynomial (`1/9!`) dropped: predicted outside the
    bound for `sin` and for `cos` (simulation: 8.4·u and 8.7·u), so caught;
  - (c) the third part of the Cody–Waite split dropped: predicted **not** caught. In the
    simulation this mutant gives the same bits as the program on every input of the domain:
    `|k·pio2Lo|` (at most `1.8·10^-15` for `|k| = 1` and `3.5·10^-15` for `|k| = 2`) is below
    half a unit in the last place of `r` whenever `k ≠ 0` (then `|r| ≥ 4.3·10^-8`, and
    `|r| ≥ 1.5·10^-7` for `|k| = 2`), so adding it never changes the rounded `r`. It is an equivalent
    mutant on this domain, and no check of outputs can catch it; the check records that it
    gives the same bits on every input instead. The third part is kept, as decided before this
    document: it is what the reduction would need on a wider domain, and the proof covers it.
- **H6 (no change elsewhere).** The outputs of `generate rust`, `wesl`, `vectors` and
  `convert-vectors` (the exponential function) are byte-identical before and after. The
  manifest of this experiment and the committed `cost.json` change, by additions only: new
  claims for `sin` and `cos`, and the cost of the two new functions; the claims and the cost of
  `exp_f32` keep their text. Other experiments are not compared: no file they read is changed
  (`Evidentc/` and `experiments/binary32-real` are untouched), which is an argument, not a
  test, and the experiments that use mathlib are not rebuilt for this.

## 4. Acceptance criteria

1. H1 and H2 are theorems, printed by `Axioms.lean` with the standard axioms only, and the
   bound and the lowering are claims `proven` in the manifest.
2. H3 and H4 pass in `check.sh`, with the counts taken from the run into the manifest through
   `tested-claims.txt`, each with a negative control (a changed vector rejected, a wrong count
   rejected).
3. H5 (a) and (b) fail the measurement in `check.sh`; (c) gives the same bits as the program on
   every input of the domain, which `check.sh` checks.
4. `check.sh`, `python3 -I scripts/lint-experiments.py --strict .` and
   `experiments/placement-policy/check.sh` pass.

## 5. Stop rule

If the proof of H1 grows well beyond 1200 lines, the work stops there, what exists is
committed, and the remaining part is reported with an estimate; no weaker statement is put in
its place.
