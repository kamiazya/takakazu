# reference-realization

A reference realization of `e^x`, independent of the fixed-precision lowering, against which the binary32 program of [`experiments/exp-f32`](../../experiments/exp-f32/) is compared. The reference computes, for a binary32 input `x`, two dyadic numbers `lo ≤ e^x ≤ hi` with exact integer and rational arithmetic rounded outward, and a theorem proves that every enclosure it returns contains `e^x` (`ReferenceRealization.enclose_sound`, against mathlib's `Real.exp`). The comparison then measures the program's result against the enclosure, exactly, on a stated sample, and reports what it observed separately from what exp-f32 proves for every input.

The two kinds of evidence answer different questions:

- **Universal bound (exp-f32, proven).** For every finite `x` with `|x| ≤ 87`, the program returns a finite `z` with `|z − e^x| ≤ 6·u·e^x`, `u = 2^-24` (`Binary32Real.exp_f32_error`). This experiment does not prove it again and does not extend it.
- **Sampled agreement (here, tested).** On each input of the sample, the error of the program's result lies in a bracket that a theorem proves to contain it (`measureWith_brackets`), and a confirmation or refutation of the bound on that input is proven sound (`measureWith_within_sound`, `measureWith_outside_sound`); on the sample, the brackets were narrower than `2^-85` units in the last place. The summary over the sample (the largest values and where they occur, the counts) and the printing of decimals are computed by code that is not proven. Nothing is claimed about the inputs outside the sample.

The existing checks of exp-f32 compare the program with an independent implementation of the same program (`check_vectors.py`), and with `e^x` from Python's `decimal` module and from `f64::exp`, neither of which comes with a proven bound. The reference here is a computation whose result is proven to contain `e^x`.

## Design

### The reference evaluator

`ReferenceRealization/Enclosure.lean` imports nothing (Lean core only). For a dyadic number `x = man · 2^exp`:

1. **Scaling.** `y = x / 2^m`, exactly, with `m` such that `|y| ≤ 2^-8` (`reduceSteps`; any `m` with `|y| ≤ 1` is sound).
2. **Series.** `S = Σ_{i<12} y^i / i!` in exact rational arithmetic, and the remainder bound `R = |y|^12 · 13 / (12! · 12)` of mathlib's `Real.exp_bound`, so that `S − R ≤ e^y ≤ S + R`.
3. **Rounding.** `S − R` rounded down and `S + R` rounded up to a multiple of `2^-128`, the lower end raised to `0` if negative.
4. **Squaring.** `m` times, `lo := lo²` rounded down and `hi := hi²` rounded up to 128 significant bits: squaring is monotone on nonnegative numbers and `(e^z)² = e^(2z)`, so the result encloses `e^(2^m · y) = e^x`.

No step uses floating-point arithmetic (`check.sh` also searches the evaluator's code outside comments for floating-point types, operations and literals), a constant such as `ln 2`, or the program's literals, polynomial or rounding. Every recursion is structural, so the kernel can evaluate the evaluator (`decide +kernel`) and the compiler can run it. The soundness theorem holds for every number of squarings, terms and bits (`expEnclose_sound`); the parameters only affect the width.

`decode` reads a binary32 bit pattern as a dyadic number, written from IEEE 754 § 3.4. It is the one definition the reference and the program must agree on, and that agreement is proven rather than assumed: `decode x` has a value exactly when `Evidentc.Binary32.isFinite x`, and that value is `Evidentc.Binary32.signedUnits x · 2^-149` (`decode_finite`, `decode_val`).

### The comparison

`ReferenceRealization/Compare.lean` is the only module that imports both the evaluator and the program (`Evidentc.Ir.Exp`). The program's result is its value in the IR's semantics, `Evidentc.Ir.Exp.value Binary32.rne x` (`Evidentc.Ir.Exp.program_eval`); exp-f32 proves that its Rust and WGSL ASTs return that value and tests the compiled Rust against it. For an input `x`, result `z` and enclosure `[lo, hi]`, with `ulp(z) = 2^(E − 150)` for the biased exponent `E` of `z`:

| Quantity | Lower bound | Upper bound |
|---|---|---|
| relative error `\|z − e^x\| / e^x` | distance from `z` to `[lo, hi]`, over `hi` | `max(\|z − lo\|, \|hi − z\|)`, over `lo` |
| signed error `(z − e^x) / ulp(z)` | `(z − hi) / ulp(z)` | `(z − lo) / ulp(z)` |

The bound `|z − e^x| ≤ 6·u·e^x` is confirmed on an input when the upper bound allows it, refuted when the lower bound excludes it, and undecided otherwise. All of it is exact integer arithmetic; only the printed decimals are rounded, each outward.

These readings are theorems over ℝ, from `enclose_sound` and `decode_val`, for every input on which `measureWith` returns a measure: a confirmation implies `|z − e^x| ≤ 6·u·e^x` (`measureWith_within_sound`), a refutation implies `6·u·e^x < |z − e^x|` (`measureWith_outside_sound`), and the relative error, the error in units of `ulpOf z` and the signed error lie in their brackets (`measureWith_brackets`). That `ulpOf z` is the unit in the last place of `z` is a definition, not a theorem; the one-ulp control below tests it. Not proven: the summary over the sample (`Summary.add` in `Main.lean`: largest values, the input where the largest relative error occurs and on which side of `e^x`, the counts) and the decimal printing (`Q.decimal`).

### The sample

- **Boundary inputs** (2533): zeros, the smallest and largest subnormals, the smallest normal, `±1/2`, `±1`, `±2`, `±10`, `±87` and the values below `±87`, three special values of exp-f32; and the five bit patterns around each of `±(n + 1/2)·ln 2`, `n = 0, …, 125`, where the program's integer `k` changes, and `±n·ln 2`, `n = 1, …, 125`, where `e^x` crosses a power of two and `ulp(z)` changes. These points are chosen with a 40-digit decimal of `ln 2`; nothing depends on its accuracy.
- **Pseudo-random inputs** (100000): xorshift32 from the seed `0x2545F491`; every other one a bit pattern of magnitude up to that of `87`, the others a magnitude between `1` and `87`, each with a random sign. A bit pattern uniform up to that of `87` has `|x| < 1` with probability about 95 % (`0x3F800000 / 0x42AE0001`), so about half of all pseudo-random inputs have `|x| < 1`, where `e^x` is close to `1`; the other half covers `1 ≤ |x| ≤ 87`.
- **Sweep** (with `--exhaustive`, on pushes to `main` and manual runs): every one of the `2^23` inputs of the binade `[1, 2)`.

### Negative controls

- **The enclosure.** `expEncloseWith noRemainder` drops the remainder bound, as if the truncated series were exact. With 4 terms and no squaring, its enclosure of `e^1` is below the lower end of the sound enclosure with 20 terms, decided by the kernel (`noRemainder_bits`), so it misses `e^1` (`noRemainder_not_sound`).
- **One unit in the last place.** `generate compare --perturb X D` adds `D` to the bits of the result for the input `X`. With the result for `x = 1.0` moved up by one unit, exactly that input's line changes, and its signed error bracket is disjoint from the unperturbed one and moved by one ulp within 1 %: the reference resolves a one-ulp change, and `ulpOf` is not off by a factor (half or double the ulp would move the bracket by 2 or 1/2).
- **The bound.** The result at the input with the largest observed error, moved 12 units in the last place farther from `e^x`, is refuted by the bound while every other input stays confirmed, and the comparison exits with 1.
- **The edge of the bound.** `generate edge X` moves the result at that input by `d = 0, …, 16` units away from `e^x`. The comparison must confirm every `d` below some `D ≥ 1` and refute every `d` from `D` on, and agree on each `d` with `|z − e^x| ≤ 6·u·e^x` computed in Python with `e^x` to 60 digits (`decimal`), an evaluation independent of the Lean code.

Some plausible mistakes in the comparison would survive a test that only counts refutations; the theorems rule them out instead. A confirmation that always says yes, a bound other than `6·u` in `provenU`, a `min` in place of the `max` of the upper error bound, or the upper end `hi` in place of `lo` in the denominator of the upper relative bound would each make `measureWith_within_sound` or `measureWith_brackets` false, so the build fails. A wrong `ulpOf` would not (the theorems are stated in units of `ulpOf z`); the one-ulp control catches a factor of 2. The refutation and edge controls also catch a confirmation that always says yes and a wrong `provenU` at run time.

## Shared dependencies and assumptions

| Dependency | Reference | Program and its bound | Consequence |
|---|---|---|---|
| Reading of bit patterns | `decode` | `Evidentc.Binary32.signedUnits` | proven equal (`decode_val`) |
| mathlib `Real.exp`, `Real.exp_bound` | soundness of the enclosure | `Binary32Real.exp_f32_error` (through `Binary32Real.approx`) | shared: an error there would affect both |
| Lean 4.19.0 kernel | the proofs | the proofs | shared, as for every proof here |
| Lean compiler, big-integer arithmetic and, for the sweep, the runtime's parallel tasks | runs `generate compare` | runs the program's value in the same process | the tested claims trust them |
| Summary and printing (`Summary.add`, `Summary.addResult`, `Q.decimal`) | aggregates the proven measures | — | not proven; the controls test them |
| `ln 2`, the program's literals and polynomial, binary32 rounding | not used | used | independent |

The production kernel is not changed and does not depend on this experiment: `check.sh` fails if any file under `crates/` or `experiments/exp-f32` names it. The reference runs only in `check.sh`, offline.

## Theorems

| Theorem | Statement |
|---|---|
| `ReferenceRealization.expEnclose_sound` | for every dyadic `x` and all `m`, `n`, `p`: if `expEnclose x m n p = some (lo, hi)` then `lo ≤ e^x ≤ hi` |
| `ReferenceRealization.enclose_sound` | the same for the parameters of the reference |
| `ReferenceRealization.squares_sound` | `k` outward squarings of an enclosure of `e^z` with `0 ≤ lo` enclose `e^(2^k · z)` |
| `ReferenceRealization.taylor_spec`, `remainder_spec` | the exact Taylor sum and remainder bound, read over ℝ |
| `ReferenceRealization.decode_finite`, `decode_val` | `decode` has a value exactly on finite bit patterns, and it is `signedUnits x · 2^-149` |
| `ReferenceRealization.noRemainder_bits`, `noRemainder_not_sound` | without the remainder bound, the enclosure of `e^1` misses `e^1` |
| `ReferenceRealization.measureWith_within_sound` | if `measureWith x z = some m` and `m.within`, then `x` and `z` are finite and `\|z − e^x\| ≤ 6 · 2^-24 · e^x`, with `x` and `z` read as `signedUnits · 2^-149` |
| `ReferenceRealization.measureWith_outside_sound` | if `measureWith x z = some m` and `m.outside`, then `x` and `z` are finite and `6 · 2^-24 · e^x < \|z − e^x\|` |
| `ReferenceRealization.measureWith_brackets` | if `measureWith x z = some m`: `relLow · 2^-24 · e^x ≤ \|z − e^x\| ≤ relUp · 2^-24 · e^x`, `ulpLow · ulpOf z ≤ \|z − e^x\| ≤ ulpUp · ulpOf z`, `signedLow · ulpOf z ≤ z − e^x ≤ signedUp · ulpOf z` |

## Claims

| Claim | Status | Evidence |
|---|---|---|
| Every enclosure of the reference contains `e^x` | proven | `ReferenceRealization.enclose_sound` |
| The reference reads bit patterns as the program's semantics does | proven | `ReferenceRealization.decode_val`, `decode_finite` |
| The evaluator uses Lean core only, nothing of the program, and no floating point | tested | `check.sh`, the import lines and a search of the code outside comments |
| An enclosure without the remainder bound is not sound | proven | `ReferenceRealization.noRemainder_not_sound` |
| Each confirmation, refutation and bracket of the comparison is sound | proven | `ReferenceRealization.measureWith_within_sound`, `measureWith_outside_sound`, `measureWith_brackets` |
| On the boundary and pseudo-random inputs, every result is within the proven bound; the largest relative error observed is about `1.6047·u`, the largest error about `1.1347` ulp | tested | `generate compare` |
| The same with the binade `[1, 2)` added | tested (with `--exhaustive`) | `generate compare --sweep` |
| A one-ulp change, a change beyond the bound and the edge of the bound are detected | tested | `generate compare --perturb`, `generate edge` against Python |
| The bound holds on every input | unknown here | proven in exp-f32 (`Binary32Real.exp_f32_error`), not by this experiment |
| The reference and the universal bound share mathlib's `Real.exp_bound`; the summary over the sample and the printing are not proven | assumed | the table above |
| The production kernel does not use the reference | tested | `check.sh`, a search of `crates/` and `experiments/exp-f32` |
| The comparison covers the compiled Rust or a GPU | unknown | not run here |

The manifest (`lake exe generate manifest`) lists every claim with its scope and the values the checks observed; `tested-claims.txt` ties those values to what `check.sh` records. A run without `--exhaustive`, as on every pull request, checks the numbers of `sampled_agreement`, `perturbation_detected`, `reference_independent` and `no_runtime_dependency`; the numbers of `sampled_sweep` are checked only by `check.sh --exhaustive` (on pushes to `main` and manual runs), and a run without it reports them as not checked.

## Not proven

- The bound on inputs outside the sample: the comparison is a finite test. The universal bound is exp-f32's theorem.
- The width of the enclosures: no theorem bounds it; the observed width (below `2^-85` ulp of the result on every input of the sample) is measured.
- That `enclose` returns an enclosure for every finite input: it does for every input of the sample, which the comparison counts.
- The compiled Rust and the WGSL of exp-f32: the comparison is with the program's value in compiled Lean, which exp-f32 ties to the ASTs by proof and to the compiled Rust by test.
- The result of `generate compare` itself is computed by compiled code, not checked by the kernel; the theorems are about the definitions it runs.
- The summary over the sample: the largest relative error and error in ulps, the input where the largest relative error occurs and its side, and the counts (`Summary.add`, `Summary.addResult`), and the decimal printing (`Q.decimal`). Each measure they aggregate is proven; the aggregation and printing are tested by the controls only.
- That `ulpOf z` is the unit in the last place of `z`: a definition, tested by the one-ulp control.
- That no run-time panic occurred in the compiled code: under Lean's defaults a panic prints a message and the computation continues with a default value, and neither the sample nor the sweep checks for one. The count of the inputs that the sweep adds to the summary guards only against a wrong number of inputs.

## Running

Requires Lean 4.19.0 and mathlib v4.19.0 (pinned in `lake-manifest.json`), and Python 3. `bash check.sh` runs every step and exits nonzero, naming the failed step, on the first failure; `bash check.sh --exhaustive` adds the sweep of `[1, 2)` (parallel tasks measure the inputs, and one thread adds the measures to the summary in the order of the inputs, so that by construction the output does not depend on the number of cores; in two runs on a 4-core x86_64 Linux machine shared with other builds, the sweep took 397 s and 309 s of wall time and 1159 s and 1114 s of processor time in user mode; in the first CI run on `main` after the change, the sweep took about 339 s and the whole job 462 s, against 1181 s and 1327 s on one thread before; the CI timeout of 30 minutes leaves room for a slower runner, and for the time of the sweep on one thread). CI runs it in the `check (reference-realization)` job.

```sh
lake exe cache get
lake build                                   # the proofs
lake env lean Axioms.lean
lake exe generate manifest
lake exe generate compare > out/compare.txt  # one line per input: x, z, signed error bracket in ulps
lake exe generate compare --perturb 1065353216 1
lake exe generate compare --sweep            # with every input of [1, 2)
lake exe generate edge 3246906202            # the edge of the bound at x = 0xc187db5a
lake exe generate check sampled_agreement=proven   # exits 1: tested, not proven
```
