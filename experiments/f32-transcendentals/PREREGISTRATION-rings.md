# f32-transcendentals: pre-registration of a shading kernel built from `log` and `sin`

This document was written before the definitions, the proofs and the checks of the kernel
were committed, and is committed on its own, before them. It fixes the hypotheses, the range,
the predictions and the negative controls, so that the results in `README.md` can be read
against it. It is not updated as the experiment changes; a later deviation is recorded in
`README.md` with its reason.

No prototype of the kernel was run before this document was written. The predictions below
are estimates by hand from the proven bounds of the parts and from the largest errors
measured for the parts alone (`log`: 2.95·u relative; `sin`: 1.93·u relative), as recorded in
`README.md`.

## 1. Question

Can a shading kernel that combines two of the transcendental programs of this experiment be
written as one `f32` program of the shared IR, lowered to Rust and WGSL by the existing checked
lowerings with a theorem that the program's value is the composition of the parts' values,
and its error measured against a high-precision reference on a stated range, with an error
bound composed from the parts' proven bounds?

## 2. The kernel and the range

- **Kernel.** `rings_f32(x) = sin(ln x)`: a periodic pattern in the logarithm of its input,
  that is, bands equally spaced in `ln x` (rings that keep their look under a change of scale
  of `x`, the inverse of an exponential falloff fed to a periodic function), from the
  motivation of the issue "the inverse of an exponential falloff, a periodic pattern". It is
  chosen over a hash with `fract` because `floor` and `fract` are not in the IR of this branch,
  and over a product of two separate terms because the composition is the case where the range
  of one part must lie in the domain of the other.
- **Program.** One `F32Program` with the parameter `x`: the declarations of
  `F32Transcendentals.Log.program` unchanged, a declaration `lnx` with the result of that
  program, then the declarations of `F32Transcendentals.SinCos.sinProgram` with their names
  prefixed (so that they do not clash with those of `log`) and `x` read as `lnx`, and the
  result of `sinProgram` with the same renaming. No new operation and no change to
  `Evidentc/`, `Log.lean` or `SinCos.lean`.
- **Range.** Every `f32` value `x` with `2^-4 ≤ x ≤ 2^4`, both ends included: the bit patterns
  `0x3D800000` to `0x41800000`, 67108865 inputs. On it `|ln x| ≤ 4·ln 2 < 2.7726`, so the
  computed `ln x` (within `5.5·u·|ln x|`) lies in `[-π, π]`, the domain of the bound of `sin`,
  and every input is a positive normal number, the domain of the bound of `log`. Outside the
  range nothing is claimed.
- **Inputs measured.** Every input of the range (not a sample), for the compiled Rust against
  `f64` references; and the Lean vectors (special values and pseudo-random bit patterns, inside
  and outside the range) against a Python implementation and a reference to 60 digits.
- **Files.** A module of its own in this experiment for the program, its value and its
  lowerings (Lean core and evidentc), one for the mutants, and one module for the bound in
  `experiments/exp-f32` (mathlib), as for `log` and `sin`. `governance/units.json` gets
  exactly one new unit, a module unit of this experiment, proposed for `model-kernel` (one
  mathematical problem and its computational realization).

## 3. Hypotheses and predictions

- **H1 (value and lowering, proof).** The program is checked
  (`Evidentc.Ir.F32Program.checked`), its value over every binary32 interface is
  `SinCos.sinValue ops (Log.value ops x)` on every argument, and its Rust and WGSL ASTs return
  that value over every binary32 interface (from `toRust?_eval` and `toWgsl?_eval`).
- **H2 (error bound, proof; decided here: it is proven, not left unknown).** For every finite
  `f32` `x` with `1/16 ≤ x ≤ 16`, the program returns, in `Binary32.rne`, a finite `z` with
  `|z - sin(ln x)| ≤ 4.2·u + 5.5·u·|ln x|`, and therefore `|z - sin(ln x)| ≤ 20·u`
  (absolute), `u = 2^-24`, against mathlib's `Real.sin` and `Real.log`, composed from
  `ExpF32.LogBound.log_f32_error` and `ExpF32.SinCosBound.sin_f32_error` and the bound
  `|sin a - sin b| ≤ |a - b|`, with no axiom beyond `propext`, `Classical.choice` and
  `Quot.sound`. The bound is absolute, not relative: a relative bound would need a lower
  bound of `|sin(ln x)|` against `|ln x|` and is not claimed (unknown).
- **H3 (independent implementation, test).** The Lean vectors equal an implementation in
  Python with exact rational arithmetic (the `log` and `sin` of `check_log_vectors.py` and
  `check_sincos.py`, composed) on every vector input, and, on the vector inputs in the range,
  are within the bound of H2 of `sin(ln x)` computed with Python's `decimal` module (`ln x` and
  `sin` to 60 significant digits or more).
- **H4 (measurement on every input of the range, test).** The compiled Rust has the bits of
  the Lean vectors, and on every one of the 67108865 inputs of the range is within the bound of
  H2 (with a margin of `2^-40` for the reference) of `f64::sin(f64::ln(x))`. Predictions, made
  by hand: the largest absolute error is at most `6·u`; the largest error in units in the last
  place of the reference (the spacing of `f32` values at its magnitude) is at most 16 ULP; the
  largest relative error is at most `20·u`. Each prediction is refuted, and recorded so, if the
  measurement exceeds it.
- **H5 (negative controls, test).** Two mutants of the kernel, emitted by the same generator
  and run through the same measurement on the whole range:
  - (a) `cos` in place of `sin` (the result of `cosProgram` chosen instead of that of
    `sinProgram`): predicted outside the bound of H2 on most of the range, so caught;
  - (b) the low part of `ln 2` dropped from the reconstruction of `log` (`k·ln2Lo` removed):
    an absolute error of about `|k|·1.43·10^-6·|cos(ln x)|`, up to about `80·u` near
    `x = 1/16` (`k = -4`); predicted outside the bound of H2, so caught.
  Each must make the measurement fail (inputs outside the bound). In addition, a Lean vector
  moved by one unit in the last place must be rejected by the Python check, and a manifest
  with a wrong count by the tested-claims check.
- **H6 (no change elsewhere).** The outputs of the generator for `log` and for `sin` and `cos`
  (`log-*`, `sincos-*`), their committed costs and tested claims, and the claims of
  `experiments/exp-f32` keep their text; the new kernel adds a manifest, a cost file and a
  rules file of its own.

## 4. Acceptance criteria

1. H1 and H2 are theorems, printed by `Axioms.lean` (this experiment's for H1,
   `experiments/exp-f32/Axioms.lean` for H2) with the standard axioms only, and are claims
   `proven` in the kernel's manifest.
2. H3 and H4 pass in `check.sh`, with the counts and the largest errors taken from the run into
   the manifest through the tested-claims rules, each with a negative control.
3. H5 (a) and (b) fail the measurement in `check.sh`.
4. `check.sh` of this experiment and of `experiments/exp-f32`,
   `python3 -I scripts/lint-experiments.py --strict .` and
   `experiments/placement-policy/check.sh` pass.

## 5. Stop rule

If the Lean for the kernel and its bound grows well beyond 600 lines, or the bound of H2
cannot be completed, the work stops there, what exists is committed, the bound is recorded as
unknown with the reason, and no weaker statement is put in its place.
