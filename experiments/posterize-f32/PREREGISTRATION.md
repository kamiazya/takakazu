# posterize-f32: pre-registration of `floor` and `fract`

This document was written before any definition, proof or code of the addition it describes. It
fixes the hypotheses, the scope, the acceptance criteria and the falsification controls, so that
the results in `README.md` can be read against it. It is not updated as the work changes; a later
deviation is recorded in `README.md` with its reason. The posterization kernel of this experiment,
its GPU record and its claims are not part of this addition and are not changed by it.

## 1. Question

The `f32` IR of evidentc has `trunc` (toward zero). Shading kernels also need `floor` (toward
negative infinity) and the fractional part `fract(x) = x - floor(x)`. Can `floor` be added to the
IR as one operation with a meaning in `Binary32.rne` on every bit pattern (negative inputs, both
zeros, values from `2^23` up, infinities, NaN), lowered to Rust `e.floor()` and WGSL `floor(e)`
with the lowerings proven to compute the IR's value, and can `fract` be written from it, with the
inputs on which `fract` rounds known exactly?

## 2. Scope

- `floor` is a new operation of the shared IR (`Binary32Ops.floor`, `Binary32.floor`,
  `FExpr.floor`), printed as `e.floor()` in Rust and `floor(e)` in WGSL, with the same rule as
  `trunc`: its operand reads a variable.
- `fract` is not a new operation: it is the definition `FExpr.fract a = a - floor(a)`, printed as
  that subtraction in both targets. Its value in `Binary32.rne` is `x - floor(x)` rounded once.
  It is not claimed to be exact. Rust's `f32::fract` (`x - trunc(x)`, with the sign of `x`) and
  WGSL's built-in `fract` are not used.
- A new module `PosterizeF32.Floor` holds two programs, `floor(x)` and `fract(x)`, and the
  theorems about their lowerings. It depends on Lean core and evidentc only.
- Out of scope: `log`, `sin`, `cos`, a GPU run, a proof over the reals that `floor` is the
  mathematical floor (tested here, not proven).

## 3. Hypotheses

- **H1 (model).** `Binary32.floor` equals the build machine's `floorf` (`Float32.floor` in Lean)
  on the shared test inputs and on further pseudo-random inputs of both signs, NaN results
  compared as NaN. Refuted by one difference.
- **H2 (lowerings).** For every binary32 interface `ops`, the Rust and WGSL ASTs lowered from the
  two programs return the programs' values (Lean theorems, no axiom beyond `propext`,
  `Classical.choice` and `Quot.sound`), and no `floor` or `-` of the WGSL is a
  const-expression.
- **H3 (Rust).** The emitted Rust `floor` and `fract`, compiled by rustc 1.97.1, equal the Lean
  vectors under bit equality up to NaN, and equal an independent specification computed in `f64`
  on every one of the `2^32` bit patterns.
- **H4 (rounding of `fract`).** Over all `2^32` bit patterns, `x - floor(x)` in binary32 with
  round-to-nearest-even is inexact exactly for the finite negative `x` with `|x| < 1/2` whose
  magnitude is not a multiple of `2^-24`: `1048576000` patterns. Its result is `1.0` exactly for
  `x` in `[-2^-25, 0)`: `855638016` patterns. Every other finite input gives the exact value
  `x - floor(x)`, in `[0, 1)`. Refuted if either set differs.
- **H5 (no change elsewhere).** The Rust and WGSL text, the vectors, the manifests and the cost
  files that the existing generators print are byte-identical before and after the addition.

## 4. Falsification controls

- A mutated program with `trunc` in place of `floor`, and one with `x - trunc(x)` (Rust's
  `f32::fract`) in place of `fract`, each lowered to Rust, compiled and run against the vectors,
  must be rejected, and must differ only on negative inputs. The same mutants as WGSL ASTs,
  evaluated in the Lean semantics of the WGSL AST on the vectors, must differ from the programs.
- The exhaustive check counts its inexact results with an error-free transformation (TwoSum) of
  the subtraction, independent of the Lean model.

## 5. Acceptance

The addition is accepted when H1 to H5 hold and both controls reject their mutants. A refuted
hypothesis is reported as refuted in `README.md`, not weakened.
