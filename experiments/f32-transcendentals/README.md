# f32-transcendentals

Transcendental functions on `f32`, each written as an `f32` program of the shared IR from the IR's own operations and lowered to Rust and WGSL by the shared checked lowerings, as [docs/transcendentals.md](../../docs/transcendentals.md) decides for functions that are not lowered to a platform function. This package depends on Lean core and the shared evidentc library only. A proof that needs mathlib, such as an error bound against `Real.log`, is not here: it is in an experiment that requires this package ([`experiments/exp-f32`](../exp-f32/) for `log`, `sin` and `cos`).

Each function has its own modules: the program (`F32Transcendentals/<Function>.lean`) and its Rust and WGSL ASTs (`F32Transcendentals/<Function>Kernel.lean`), its commands of the generator, its checks in `check.sh` and its tested-claims rules. The functions so far are the natural logarithm and `sin` and `cos`; a shading kernel built from two of them, `sin(ln x)`, has modules, commands, checks and rules of the same kind, and so has a kernel with two copies of the core's exponential, the two Gaussian bumps.

## The natural logarithm

`F32Transcendentals.Log.program` computes `ln x` with the IR's `+`, `-`, `*`, `/`, decimal literals and `selectLt` only, as [docs/transcendentals.md](../../docs/transcendentals.md) decides for `log`. It was pre-registered in [PREREGISTRATION.md](PREREGISTRATION.md) before the Lean program, the proof and the checks were written, but after a Rust prototype had been measured; the pre-registration and the implementation were committed together, so the order is stated, not shown by git.

The work was done in `experiments/exp-f32` and then split: the program, its lowerings, the generator and the tests, which need no mathlib, moved here with the pre-registration; the error bound, which needs mathlib, stayed in `experiments/exp-f32` (`ExpF32/LogBound.lean`), which requires this package. The program, the emitted code (but for the theorem names in its comments), the vectors and the static cost are those before the move.

- **Exponent.** The IR has no bit cast from `f32` to `u32`, so the exponent is found by comparisons: an input below `1` is scaled by `2^64·2^63`; seven levels `y < 2^j ? (y, e) : (y / 2^j, e + j)`, `j = 64, …, 1`, bring `y` into `[1, 2)`; a comparison with `1.41421356` (the binary32 value just below `√2`) gives `m` in `[√2/2, √2)` and `k = e - 128`. Each scaling and each sum of the exponent is exact.
- **Series.** `f = m - 1` (exact), `s = f / (f + 2)`, `z = s·s`, `p = z·(1/3 + z·(1/5 + z·(1/7 + z/9)))`, `l = 2s + 2s·p`: the series of `2·atanh(s)` up to `s^9`.
- **Reconstruction.** `k·ln2Hi + (l + k·ln2Lo)`, with the split of `ln 2` of `exp`; `k·ln2Hi` is exact.

## sin and cos

`sin_f32` and `cos_f32` compute `sin x` and `cos x` on `[-π, π]` as two `f32` programs of the shared IR (`F32Transcendentals.SinCos.sinProgram`, `cosProgram`, in `F32Transcendentals/SinCos.lean`), lowered by the same checked lowerings, without a change to `Evidentc/`. They were written in `experiments/exp-f32` and moved here with the log program; the bound stayed there. They were pre-registered in [PREREGISTRATION-sincos.md](PREREGISTRATION-sincos.md) before their code and proofs were committed.

- **Reduction.** `t = x·(2/π) + 4.5` lies between about `2.5` and `6.5`, so `kᵢ = trunc(t)` is between `2` and `6` and `k = kᵢ - 4` is `x·2/π` rounded to an integer (truncation with an offset; the IR has no `floor`).
- **Cody–Waite, three parts.** `r = ((x - k·pio2Hi) + k·pio2Mid) + k·pio2Lo`, where `pio2Hi` is the `f32` value nearest `π/2` and the two lower parts are added because a literal cannot be negative. For `|k| ≤ 2` the three products are exact, and `x - k·pio2Hi` is exact (Sterbenz), so `r` is within `2.0001·u·|x - k·π/2|` of `x - k·π/2`, also near the zeros of `sin` and `cos`.
- **Polynomials.** The Taylor polynomials of degree 9 of `sin r` (`r - r·(r²·ps)`) and of degree 10 of `cos r` (`1 - r²·pc`), in Horner's form in `r²` with the alternating signs written as subtractions.
- **Quadrant.** `q = kᵢ - 4·trunc(kᵢ·0.25)` is `k mod 4`; `selectLt` chooses `s`, `c`, `0 - s` or `0 - c` for `sin`, and `c`, `0 - s`, `0 - c` or `s` for `cos`.

The error bound is `ExpF32.SinCosBound.sin_f32_error` and `cos_f32_error` (mathlib, in `experiments/exp-f32`): for every finite `x` with `|x| ≤ π`, each program returns a finite `z` with `|z - sin x| ≤ 4.2·u·|sin x|`, respectively `|z - cos x| ≤ 4.2·u·|cos x|`. The proof gives about `3.83·u` for the `sin` polynomial and `4.13·u` for the `cos` polynomial after the reduction; each function uses both. The pre-registered prediction of a constant of at most `4` is refuted by this proof; whether a tighter argument reaches `4` is not known.

Files: `F32Transcendentals/SinCos.lean` (the programs, their values and the Rust and WGSL ASTs, Lean core and evidentc), `../exp-f32/ExpF32/SinCosBound.lean` (the bound, with mathlib, in `experiments/exp-f32`), `F32Transcendentals/SinCosMutant.lean` (three mutants, the negative controls), `check_sincos.py` (the programs in Python with exact rational arithmetic, against the Lean vectors, and `sin` and `cos` at 70 digits), `sincos_cpu.rs` (the emitted Rust against the Lean vectors, and against the bound on every `f32` value with `|x| ≤ π`, with `f64::sin` and `f64::cos` as references), `sincos_same.rs` (two builds compared bit for bit on that domain).

Negative controls (`check.sh`): with the quadrants 1 and 3 exchanged, or with the last coefficient of the `sin` polynomial dropped, the measurement finds inputs outside the bound. Without the third part of the Cody–Waite split the results have the same bits as the program on every input of the domain: `|k·pio2Lo|` is below half a unit in the last place of `r` whenever `k ≠ 0`, so this mutant is equivalent on `[-π, π]` and no check of outputs there can catch it. The third part is kept, as decided before the pre-registration; on this domain it changes no result.

Deviations from [PREREGISTRATION-sincos.md](PREREGISTRATION-sincos.md), recorded here as its rule asks:

- **The constant of the bound.** The prediction `C ≤ 4` (H1) is refuted. The value `4.2·u` was chosen after the proof had given about `3.83·u` and `4.13·u`, that is, after the refutation, as a round number above both; it is not a pre-registered value.
- **The digits of the reference.** H3 names `sin` and `cos` computed with `decimal` at 60 digits; `check_sincos.py` uses 70 significant digits (the series is summed at 80 and rounded to 70). The reason was a margin: the terms of the Taylor series near `|x| = π` exceed the result, and the extra digits keep the summation's rounding far below the 60 digits named. Using more digits makes the reference more accurate, not the test weaker; the change was made when the checker was written, before any result was seen.
- **The stop rule.** `ExpF32/SinCosBound.lean` (in `experiments/exp-f32`) had 1480 lines (1482 after the move, which rewrapped its comments), above the guide of 1200 in section 5. The overrun was found when the proof was nearly complete (the reduction, the polynomials and the remainders were proven, and only the step back to `ρ` and the quadrant were left), so it was finished rather than stopped; no statement was weakened.
- **H6, the manifest.** The claims and the cost of `exp_f32` keep their text (the line of `exp_f32` in `cost.json` only gains a trailing comma). The member `model` of the manifest keeps the text of `exp` and has the text of `sin` and `cos` appended after it.
- **H6 after the move.** When `sin` and `cos` moved to this experiment, their claims and their cost left the manifest and the `cost.json` of `experiments/exp-f32`, whose outputs (`generate rust`, `wesl`, `vectors`, `convert-vectors`, `manifest`, `cost`) and committed `cost.json` and `tested-claims.txt` are again those of `main` byte for byte, which is closer to H6 than the addition was. `sin` and `cos` have their own manifest here (`generate sincos-manifest`, with the model text that had been appended, and `sincos-cost.json`, the two entries unchanged); the claims keep their names and their text, but for the names of the modules and theorems (`ExpF32.SinCos` is now `F32Transcendentals.SinCos`), the commands of the generator (`rust-sincos`, `wesl-sincos`, `vectors-sincos`, `rust-sincos-mutant` are now `sincos-rust`, `sincos-wesl`, `sincos-vectors`, `sincos-mutant`) and the place of the bound and of `check_vectors.py`. The emitted functions, the vectors and the three mutants are byte for byte those before the move, except for the theorem names in the comments of the emitted files (compared once, by hand, with the generator of the commit before the move built against the same evidentc).
- **H5 (c).** The equivalence check (`sincos_same.rs`) runs the self-test of `scripts/f32_results.rs` and a positive control (a result with its last bit changed is reported as a mismatch) before comparing, so that "the same bits on every input" is not the output of a comparison that cannot fail.

Not done: no GPU run of `sin_f32` and `cos_f32`, and no tolerance between CPU and GPU is derived for them (`sincos_gpu_values` is `unknown`).

## The shading kernel `sin(ln x)`

`rings_f32(x) = sin(ln x)` is a periodic pattern in the logarithm of its input: bands equally spaced in `ln x`, which keep their look under a change of scale of `x` (the inverse of an exponential falloff fed to a periodic function). `F32Transcendentals.Rings.program` (`F32Transcendentals/Rings.lean`) is one `f32` program of the shared IR: the declarations of `Log.program`, then `lnx`, its result, then the declarations of `SinCos.sinProgram` with their names prefixed by `s_` and `x` read as `lnx`, and the result of `sinProgram` renamed alike. No new operation, and no change to `Evidentc/`, `Log.lean` or `SinCos.lean`. It was pre-registered in [PREREGISTRATION-rings.md](PREREGISTRATION-rings.md), committed on its own before the code, the proofs and the checks.

- **Value and lowering (proven).** The program is checked, its value over every binary32 interface is `SinCos.sinValue ops (Log.value ops x)` (`Rings.program_evalWith`, by `rfl`), and its Rust and WGSL ASTs return that value (`Rings.ringsRust_evalF32`, `Rings.ringsWgsl_evalF32`).
- **Bound (proven, in `experiments/exp-f32`, mathlib).** For every finite `x` with `1/16 ≤ x ≤ 16`, the kernel returns a finite `z` with `|z − sin(ln x)| ≤ 4.2·u + 5.5·u·|ln x|`, so at most `20·u` (`ExpF32.RingsBound.rings_f32_error`, `rings_f32_error_20u`), composed from `log_f32_error` and `sin_f32_error`: on the range `|ln x| ≤ 2.7726`, so the computed `ln x` lies in `[-π, π]`. The bound is absolute; a relative bound is not proven (`rings_relative_error`, unknown).
- **Range.** Every `f32` value from `1/16` to `16`, 67108865 inputs, all of them measured (not a sample).
- **Measurement.** The compiled Rust against `f64::sin(f64::ln(x))` on every input of the range (`rings_cpu.rs`), and the Lean vectors (4022: 22 special values and 4000 pseudo-random bit patterns, 2045 of them in the range) against the Python implementations of `log` and `sin` composed and against `sin(ln x)` to 70 digits (`check_rings.py`). The largest errors on the range were `3.0436·u` absolute (at `x = 0x41276525`, about 10.46), `5.5212` ULP of the reference (at `0x3D945555`, about 0.0724) and `5.9730·u` relative (at `0x415A7231`, about 13.65), 0 inputs outside the bound (x86_64 Linux, Rust 1.97.1, this run). These three inputs were added to the special values after this measurement, so that `check_rings.py` compares them with the reference to 70 digits; its largest absolute error, `3.0436·u`, is the same.
- **Negative controls.** With `cos` in place of `sin`, 67108839 of the 67108865 inputs are outside the bound; with the low part of `ln 2` dropped from the reconstruction of `log`, 48112978. A vector moved by one unit in the last place is rejected by `check_rings.py`, and a manifest with a wrong count by the tested-claims check.

Against [PREREGISTRATION-rings.md](PREREGISTRATION-rings.md):

- H1, H2: met; the bound is the pre-registered one.
- H4: the predictions (largest absolute error at most `6·u`, at most 16 ULP, relative at most `20·u`) are not refuted: `3.0436·u`, `5.5212` ULP, `5.9730·u`.
- H5: (a) and (b) are caught, as predicted.
- H6: met. The 13 outputs of `log` and of `sin` and `cos` (`log-rust`, `log-wesl`, `log-vectors`, `log-manifest`, `log-cost`, `sincos-rust`, `sincos-wesl`, `sincos-vectors`, `sincos-manifest`, `sincos-cost` and the three `sincos-mutant` outputs) were compared byte for byte, once, by hand, with those of the generator of the pre-registration's commit built against the same evidentc: identical. `check.sh` does not repeat that comparison; their committed costs and tested claims still pass.
- Deviation: for control (b) the pre-registration predicted an absolute error up to about `80·u` near `x = 1/16`; the measured largest absolute error is `91.4870·u`, at `x = 0x417fff6e`, near 16. The control is caught as predicted, but the size and the place of the largest error differ from the prediction.
- Deviation: the Lean vectors were enlarged after the measurement by the three inputs of the largest errors (above); the pre-registration names the vectors without fixing their inputs. The pre-registered prediction is judged on the full sweep of the 67108865 inputs of the range, which does not depend on the vectors; those three vectors are regression tests, not confirmatory evidence.

Not done: no GPU run of `rings_f32`, and no tolerance between CPU and GPU (`rings_gpu_values` is `unknown`). The kernel calls no function: the two programs are inlined, so its static cost is the sum of theirs and one declaration (`rings-cost.json`).

## Two Gaussian bumps

This module and its checks were written after the core's splicing of the exponential (`Evidentc.Ir.Exp.decls`, `Exp.result`) and the renaming of declarations (`Evidentc.Ir.Rename`) had been written and proven, as a check of their use by a caller, not as a test of a pre-registered hypothesis; there is no pre-registration for it.

`bumps_f32(a, b) = 0.7·exp(-a²) + 0.6·exp(-b²)` is `F32Transcendentals.Bumps.program` (`F32Transcendentals/Bumps.lean`), which is the core's example `Evidentc.Ir.Exp.twoBumps`: the declarations of `Exp.program` spliced twice by `Exp.decls`, under the prefixes `ea_` and `eb_` with the argument expressions `0 - a*a` and `0 - b*b`, and `0.7 * Exp.result "ea_" + 0.6 * Exp.result "eb_"`. Without the renaming, a second copy would declare the same names, which `F32Program.checked` refuses.

- **Checked and value (proven).** `Bumps.program_checked` (by `decide`). `Bumps.program_evalWith`: over every binary32 interface, the program's value is `Bumps.value ops a b`, that is `0.7 * u + 0.6 * w` (each operation of `ops`) where `u` and `w` are `Exp.value ops` of `0 - a*a` and `0 - b*b`, and none when either has none; `Bumps.program_evalWith_of_values` states the sum under the hypotheses that both have values. The proof uses `Exp.decls_evalWith` for each copy, and `FExpr.evalWith_rename` with the identity renaming for the first result read after the second copy's declarations.
- **Lowerings (proven).** `Bumps.bumpsRust_evalF32` and `Bumps.bumpsWgsl_evalF32`: the Rust and WGSL ASTs from the checked lowerings return `Bumps.value ops a b`; `bumpsWgsl_noConstArith`.
- **Tested.** rustc (`-Dwarnings`) compiles the emitted Rust and naga validates the emitted WESL; the compiled Rust has the bits of the IR program, under bit equality up to NaN, on the 2508 of the 4012 vector pairs (12 special pairs, 4000 pseudo-random pairs, half of them with both arguments below 9.25 in magnitude) on which the IR program has a value; on the other 1504 the IR program has no value (the conversion or the bit cast of `exp` has none, for example when `a²` is above about 87 or an argument is a NaN), the Rust function is not called on them, and nothing is claimed of its result there (x86_64 Linux, Rust 1.97.1, this run). A vector moved by one unit in the last place is rejected, and a manifest with a wrong count by the tested-claims check.

Not done: no error bound of the kernel against `0.7·e^(-a²) + 0.6·e^(-b²)` (`bumps_bounded_error`, unknown; the bound of each exponential, `Binary32Real.exp_f32_error`, is not composed here), no comparison with a reference other than the Lean vectors, no GPU run (`bumps_gpu_values`, unknown).

## atan2 and the hue kernel

`atan2_f32(y, x)` computes the angle of the point `(x, y)` in `[-π, π]` as one `f32` program of the shared IR (`F32Transcendentals.Atan2.program`, `F32Transcendentals/Atan2.lean`), from `+`, `-`, `*`, `/`, `neg`, decimal literals, `selectLt` and `FExpr.selectLeGuard` only, lowered by the same checked lowerings, without a change to `Evidentc/`. The hue kernel (`F32Transcendentals.Hue.cosProgram`, `sinProgram`, `F32Transcendentals/Hue.lean`) is `cos h` and `sin h` of `h = 10^-12 < a·a + b·b ? atan2(b, a) : 0`, the declarations of `atan2` and of `cos`, `sin` renamed by `Evidentc.Ir.renameDecls`. Both were pre-registered in [PREREGISTRATION-atan2.md](PREREGISTRATION-atan2.md), committed on its own before the code, the proofs and the checks.

- **Program.** The magnitudes; the smaller over the larger (the swap `|x| < |y|`); infinite and zero magnitudes replaced by `(0, 1)`, `(1, 1)` or `(n, 1)`; both scaled by `0.25` when the larger is at least `2^126`; above the ratio `1/2` the fold `(n - d)/(n + d)` (`n - d` exact); one rounded division `q`; the Taylor polynomial of `arctan` of degree 23 in Horner's form in `q²`; an offset among `0`, `π/4`, `π/2`, `3π/4`, `π`, each the binary32 value just above it plus a low part subtracted, chosen by the sign of `x` (and of `1/x`, for `-0`), the swap and the fold; the sign of `y` (and of `1/y`); a NaN input returned (`x` first). It has a value on every pair of bit patterns. Static cost (`atan2-cost.json`, each target): 3 `f32.add`, 15 `f32.sub`, 15 `f32.mul`, 4 `f32.div`, 4 `f32.neg`, 47 `f32.lt` and 47 `select`.
- **Special values.** At zeros, infinities and NaN the program returns the values of C's Annex F (N1570 F.10.1.4) with `π`, `π/2`, `π/4`, `3π/4` read as their high parts; proven by the kernel on the eight pairs `(±0, ±0)` and `(±∞, ±∞)` (`Atan2.special_zero_inf`), tested on the 273 such pairs of the special set.

Against the pre-registration (each result names its kind):

- **H1 (bound, proof): proven, `C = 4.1`.** `ExpF32.Atan2Bound.atan2_f32_error` (`experiments/exp-f32`, mathlib): for every pair of finite `y`, `x` not both zero, the program returns, in `Binary32.rne`, a finite `z` with `|z − θ(y, x)| ≤ 4.1·u·|θ(y, x)| + 2^-149`, `θ` as in section 4 (`Atan2Bound.theta`: `Complex.arg (x + y·i)`, `−π` for `y = −0` and `x < 0`); axioms `propext`, `Classical.choice`, `Quot.sound` only. `4.1` is the smallest step of `0.1` that the proof gives: its worst case, the folded first octant, sums to about `4.04·u` (`p` within `3.38·u·|φ|` of `φ = arctan ρ`, `|φ| ≤ 0.6941·θ`, and the two roundings of the reconstruction). The prediction `C ≤ 4.5` is not refuted; the hand estimate was `4.0`. The proof follows the plan below (the subnormal regime took no separate part: every rounding is bounded by `u·|t| + 2^-150`), in 1417 lines (guide 1400, cap 1800; see the line counts). `Atan2Bound.atan2_value` also states `|z| ≤ fl(π)`, which H7 (b) needs. The plan as it was written before the proof: the comparisons, `selectLeGuard` and the sign tests on finite values as real comparisons, and `1/±0` (about 150 lines); the magnitudes, the swap, `(n1, d1)` and the scaling (about 200); the fold test, the exact numerator (Sterbenz) and the rounded denominator and quotient (about 200); the polynomial (about 250); the Taylor remainder of `arctan` and `arctan` Lipschitz (about 200); the eight cases of the offset, `arctan r = π/4 + arctan((r - 1)/(r + 1))`, the reconstruction and `Complex.arg` as `±(K ± arctan)` (about 450); the subnormal regime (about 100); about 1550 lines in all.
- **The tested constant.** The tests hold the program to `C = 4.1` (`Main.lean`, `atan2C`), the constant of the error budget, fixed before the proof and before any measurement of the bound was run; the proof then gave the same `4.1`, so the tested constant is the proven one.
- **H2 (special values): (a) proven, (b) tested.** On the 273 pairs of `V × V` with a zero, an infinity or a NaN, the compiled Rust `atan2_f32` has the values of section 4, 0 mismatched, and Rust's `f32::atan2` on the platform of the run has them too, 0 mismatched, NaN as NaN (`atan2_cpu_special_values`). The prediction for the three pairs is not refuted: on `(1, −2^-149)`, `(2^128 − 2^104, −1)` and `(2^128 − 2^104, −2^-149)` the program gives `0x3FC90FDB` where `f32::atan2` gives `0x3FC90FDA` (observed locally, glibc 2.39). Locally, 48 of the 256 finite nonzero pairs of `V × V` have other bits than `f32::atan2`; that count depends on the C library, whose version on CI's runner was not recorded, so it is not part of a claim CI checks.
- **H3 (lowering, proof): met.** `Atan2.atan2Rust_evalF32`, `atan2Wgsl_evalF32`, `atan2Wgsl_noConstArith`.
- **H4 (independent implementation, test): met.** The 4529 Lean vectors (529 of `V × V`, 4000 of S3) equal `check_atan2.py`, and the 4320 in the domain are within `4.1·u·|θ| + 2^-149` of `θ` to 70 digits; the largest relative error among them was `1.8624·u`.
- **H5 (measurement, test): not refuted.** On S1, S2 and S3 (4517265408 pairs) the compiled Rust is within the tested bound of `f64::atan2`, 0 outside; the largest relative error was `2.7354·u` (S3 (b), `y = 0xd3b618f4`, `x = 0x542620df`), on S1 `2.5741·u`, on S2 `1.3688·u`, inside the predicted `[1.5, 3.0]·u`. (x86_64 Linux, Rust 1.97.1, this run; about six minutes on four threads.)
- **H6 (negative controls, test): as predicted.** (a) `octant`: 33961725 pairs of S3 outside; (b) `coef`: 141412604; (c) `threshold`: 46718697 (and 4 special pairs, `(±∞, ±∞)`); (d) `zero-sign`: 21 special pairs differ from section 4, 0 pairs of S3 outside; (e) `no-scale`: 3529374, all in S3 (a), (b), (c); (f) `no-23`: not caught, 0 and 0, as predicted. A vector moved by one unit in the last place is rejected by `check_atan2.py`, and a manifest with a wrong count by the tested-claims check.
- **H9 (WGSL on lavapipe, test with a record): the prediction for (b) is refuted on 4 pairs.** `experiments/gpu-conformance/run-atan2.sh`, record `records/atan2.json` (2026-12-07, Mesa 25.2.8, llvmpipe, LLVM 20.1.2): the emitted WGSL `atan2_f32` has the program's bits on the 4000 pairs of S3 and on 525 of the 529 pairs of `V × V`; at `(±∞, ±∞)` it returns a NaN where the program returns `±fl(π/4)`, `±fl(3π/4)`. WGSL allows an indeterminate value where a result is infinite or NaN, and the program computes `d - d` of an infinite `d`; the cause on lavapipe was not investigated. (a) WGSL's built-in `atan2` differs from section 4 at 22 of the 273 special pairs (for example `atan2(+0, +0)` gives `0x4016cbd6`); the bits of each pair are in the record. The run is made by hand; adding it to the `gpu-conformance` workflow is proposed separately.
- **H7 (hue kernel).** (a) proven: the programs are checked and their values are `cosValue`, `sinValue` of the guarded `Atan2.value` (`Hue.cos_evalWith`, `sin_evalWith`, by `rfl`), and their ASTs return them. (b) **proven**: `ExpF32.HueBound.hue_cos_error` and `hue_sin_error` (mathlib): for finite `a`, `b`, where the computed guard holds, a finite `z` with `|z − cos θ(b, a)| ≤ 18·u + 2^-149` (`sin` for the second), `18` the integer above `4.2 + π·4.1`; where it does not, exactly `1` and `0`. Composed from `Atan2Bound.atan2_value`, `SinCosBound.cos_f32_error`, `sin_f32_error` and `|cos s − cos t| ≤ |s − t|`; the angle is at most `fl(π)` in magnitude (the reconstruction is at most `π + 10^-13` before its last rounding, and above `2` the values are multiples of `2^-22`), so outside `[−π, π]` it is `±fl(π)`, where the kernel evaluates the programs (`HueBound.vals`: `cos` gives `−1`, `sin` gives `±(π − fl(π))` rounded to binary32) and they are compared with `π` to 20 digits. Axioms `propext`, `Classical.choice`, `Quot.sound` only. 222 lines (cap 400). (c) tested: on S5 (72351744 pairs, 71262933 with the guard) the compiled Rust is within `18·u + 2^-149` (the integer above `4.2 + π·4.1`, the proven constant of (b)) of `a/hypot(a, b)`, `b/hypot(a, b)` where the guard holds, and `1`, `0` where it does not; the largest absolute errors were `2.9518·u` (cos) and `2.9307·u` (sin), the prediction of at most `6·u` not refuted. (d) both mutants leave that bound (72351692 and 71262881 pairs outside).
- **H8 (no change elsewhere): met.** `Evidentc/`, `std/` and `experiments/binary32-real` are unchanged. The 25 outputs of `log`, `sin` and `cos`, `sin(ln x)` and the bumps (`*-rust`, `*-wesl`, `*-vectors`, `*-manifest`, `*-cost` of each, the three `sincos-mutant` and the two `rings-mutant` outputs) were compared byte for byte, once, by hand, with those of the generator of the pre-registration's commit: identical. Their committed costs and tested claims still pass in `check.sh`. Nothing is added to `ExpF32.SinCosBound`.

Deviations from [PREREGISTRATION-atan2.md](PREREGISTRATION-atan2.md):

- **Line counts logged late.** The row of `hue_cpu.rs` was not appended at its first write; it was estimated later (the table says how). The row of `Atan2Bound.lean` was not appended at its first write either (03:09, 239 lines, from the record of the session): it was written to this file at 04:53, together with the list of what remained. The row of `HueBound.lean` was appended a few minutes after its first write, when it first compiled.
- **`Atan2Bound.lean` passed the guide before the list.** The file went from 1334 lines (with `atan2_f32_error` complete) to 1405 in one edit (the range `|z| ≤ fl(π)` for H7 (b)) before this README listed what remained; the list (below the line counts) was written at 1405 lines, and the file ended at 1417, below the cap of 1800.
- **`V` has 23 values, not 25.** Section 7 counts 25 values and 625 pairs, but its list names 23 (`±0`, `±2^-149`, `±(2^-126 − 2^-149)`, `±2^-126`, `±0.5`, `±1`, `±2`, `±2^126`, `±(2^128 − 2^104)`, `±∞` and three NaNs). The list is followed: 529 pairs.
- **The digits of the reference.** H4 names at least 60 digits; `check_atan2.py` computes at 80 and rounds to 70.
- **The GPU run records instead of failing.** S6 predicted equal bits on every pair and said a differing pair is recorded with both values; `run-atan2.sh` therefore exits 0 when the run completes and records the differing pairs (`differs`), and its negative control requires mismatches on the pseudo-random pairs.
- **S5 (a)** is read as `a`, `b` on the grid `k·2^-24` of `[-0.5, 0.5)` (`k` an integer, so each value has at most 24 significant bits), uniform over `k`. **S5 (c)**: the squared radius uniform in `[10^-12/2, 2·10^-12]`, the angle uniform, computed in `f64` and rounded to `f32`. The pre-registration fixes neither in more detail.
- **The hue vectors** (`generate hue-vectors`, not fixed by the pre-registration): the 529 pairs of `V × V` and the first 1000 pairs of S5 (a) and (b); the pairs of S5 are those that `hue_cpu.rs` draws (`check.sh` compares them).
- **`exp-f32/check.sh` was run locally with `lake exe cache get` answered by a stand-in** (mathlib's build files linked from another checkout of the same revision), so as not to download the cache; the script itself is unchanged.

Line counts (`wc -l`, at the first write of each file, UTC, against the caps of section 9):

| File | First written | Lines | Cap |
|---|---|---|---|
| `F32Transcendentals/Atan2.lean` | 2026-12-07 01:14 | 284 | 500 |
| `check_atan2.py` | 2026-12-07 01:15 | 242 | 500 |
| `atan2_cpu.rs` | 2026-12-07 01:17 | 432 | 600 |
| `F32Transcendentals/Atan2Mutant.lean` | 2026-12-07 01:17 | 71 | 150 |
| `F32Transcendentals/Hue.lean` | 2026-12-07 01:35 | 148 | 250 |
| `F32Transcendentals/HueMutant.lean` | 2026-12-07 01:35 | 42 | 100 |
| `hue_cpu.rs` | 2026-12-07 01:38 | 258 (the row was not appended at the first write: the present 259 less one line of a later edit of its header) | 400 |
| `../exp-f32/ExpF32/Atan2Bound.lean` | 2026-12-07 03:09 | 239 (a draft with `sorry`); later: 1186 at 04:25; 1334 at about 04:45, `atan2_f32_error` complete; 1405 at 04:53, past the guide (see below); 1417 when complete, 04:57 | guide 1400, cap 1800 |
| `../exp-f32/ExpF32/HueBound.lean` | 2026-12-07 05:00 | 223 (222 when complete, 05:02) | 400 |

**`Atan2Bound.lean` past the guide** (2026-12-07 04:53, 1405 lines). `atan2_f32_error` was complete at 1334 lines. What remains in the file is the range `|z| ≤ fl(π)` that H7 (b) needs (the angle reaches `±fl(π)`, the one value above `π`, and nothing larger): a fifth part of `offsets` (`K ≤ 3π/4` or the case `K = π`), `top_real` (`khi + v ≤ π + 10^-13`), `le_flpi` (above `2` the values are multiples of `2^-22`) and `atan2_value`, of which `atan2_f32_error` becomes a corollary. About 90 lines in all, about 70 of them written; estimate of the finished file: about 1430 lines, below the cap of 1800. (It ended at 1417 lines, 04:57.)

Files: `F32Transcendentals/Atan2.lean`, `Atan2Mutant.lean` (six mutants), `Hue.lean`, `HueMutant.lean` (two mutants), `check_atan2.py` (the program in Python with exact rational arithmetic, the special values as a table of cases, `θ` to 70 digits), `atan2_cpu.rs` (`vectors`, `special`, `bound` on S1 to S3, `mutant`, `pairs`), `hue_cpu.rs` (`vectors`, `bound` on S5, `pairs`), `atan2-cost.json`, `hue-cost.json`, `tested-claims-atan2.txt` (with the committed record of the lavapipe run), `tested-claims-hue.txt`.

Not done: a GPU run of the hue kernel; `atan2_f32` on another driver or on GPU hardware.

## Files

- `F32Transcendentals/Log.lean`: the program and its value (Lean core and evidentc only), with `#guard` tests of the values outside the domain.
- `F32Transcendentals/LogKernel.lean`: the Rust and WGSL ASTs from the checked lowerings, each proven to return the program's value over every binary32 interface (Lean core and evidentc only).
- `F32Transcendentals.lean`: imports the modules above, so that `lake build` checks them.
- `Main.lean`: the generator (`log-rust`, `log-wesl`, `log-vectors`, `log-manifest`, `log-cost`; `sincos-rust`, `sincos-wesl`, `sincos-vectors`, `sincos-mutant NAME`, `sincos-manifest`, `sincos-cost`, `sincos-check SPEC`; `rings-rust`, `rings-wesl`, `rings-vectors`, `rings-mutant NAME`, `rings-manifest`, `rings-cost`, `rings-check SPEC`; `bumps-rust`, `bumps-wesl`, `bumps-vectors`, `bumps-manifest`, `bumps-cost`, `bumps-check SPEC`).
- `Axioms.lean`: prints the axioms of the theorems of this package that the claims name. The error bounds are printed by `experiments/exp-f32/Axioms.lean`.
- `check_log_vectors.py`: an implementation in Python with exact rational arithmetic (it reuses the rounding and the operations of `../exp-f32/check_vectors.py`), and `ln x` at 60 digits.
- `log_cpu.rs`: the compiled Rust against the Lean vectors and against the bound on every positive normal value.
- `log-cost.json`: the static cost: 16 `f32.add`, 2 `f32.sub`, 11 `f32.mul`, 8 `f32.div`, 18 `f32.lt` and 18 `select`.
- `tested-claims-log.txt`: the rules for the tested claims of `generate log-manifest`.
- `PREREGISTRATION.md`: the pre-registration of `log`, moved from `experiments/exp-f32` unchanged but for a note at its top.
- `F32Transcendentals/SinCos.lean`, `F32Transcendentals/SinCosMutant.lean`, `check_sincos.py`, `sincos_cpu.rs`, `sincos_same.rs`: `sin` and `cos`, see [sin and cos](#sin-and-cos).
- `sincos-cost.json`: the static cost of `sin_f32` and `cos_f32`: each 3 `f32.add`, 14 `f32.sub`, 17 `f32.mul`, 2 `f32.trunc`, 3 `f32.lt` and 3 `select`.
- `tested-claims-sincos.txt`: the rules for the tested claims of `generate sincos-manifest`.
- `PREREGISTRATION-sincos.md`: the pre-registration of `sin` and `cos`, moved from `experiments/exp-f32` unchanged but for a note at its top.
- `F32Transcendentals/Rings.lean`, `F32Transcendentals/RingsMutant.lean`, `check_rings.py`, `rings_cpu.rs`, `rings-cost.json` (each target: 19 `f32.add`, 16 `f32.sub`, 28 `f32.mul`, 8 `f32.div`, 2 `f32.trunc`, 21 `f32.lt` and 21 `select`), `tested-claims-rings.txt`, `PREREGISTRATION-rings.md`: the shading kernel, see [The shading kernel](#the-shading-kernel-sinln-x).

- `F32Transcendentals/Bumps.lean`, `bumps_cpu.rs`, `bumps-cost.json` (each target: 17 `f32.add`, 8 `f32.sub`, 26 `f32.mul`, 2 `f32.trunc`, 2 `f32_to_u32`, 2 `u32.shl` and 2 `u32_bits_to_f32`), `tested-claims-bumps.txt`: the two Gaussian bumps, see [Two Gaussian bumps](#two-gaussian-bumps).

## Claims

| Claim | Status | Evidence |
|---|---|---|
| The IR program is checked and its value is `F32Transcendentals.Log.value Binary32.rne x`, on every bit pattern | proven | `F32Transcendentals.Log.program_checked`, `F32Transcendentals.Log.program_eval` |
| For every positive normal `x` (`2^-126 ≤ x < 2^128`), the program returns a finite `z` with `\|z − ln x\| ≤ 5.5·u·\|ln x\|` | proven, in `experiments/exp-f32` (mathlib) | `ExpF32.LogBound.log_f32_error`, from `reduce`, `lm_err`, `recon_real` |
| The Rust and WGSL ASTs return the program's value over every binary32 interface | proven | `F32Transcendentals.logRust_evalF32`, `F32Transcendentals.logWgsl_evalF32` |
| The Lean vectors (8028) equal the Python implementation, and those in the domain (6017) are within the bound of `ln x` to 60 digits | tested | `check_log_vectors.py` |
| The compiled Rust has the bits of the Lean vectors (NaN compared as NaN), and is within the bound on all 2130706432 positive normal values | tested | `log_cpu.rs` (reference `f64::ln`) |
| WGSL computes the program's value | unknown | WGSL's division is within 2.5 ULP only, so the scalings by `2^j` need not be exact; no GPU tolerance is derived |
| sin, cos: on finite `\|x\| ≤ π`, each program returns a finite `z` within `4.2·u` relative of `sin x`, `cos x` | proven, in `experiments/exp-f32` (mathlib) | `ExpF32.SinCosBound.sin_f32_error`, `ExpF32.SinCosBound.cos_f32_error` |
| sin, cos: the Rust and WGSL ASTs return the programs' values over every binary32 interface | proven | `F32Transcendentals.SinCos.sinRust_evalF32`, `cosRust_evalF32`, `sinWgsl_evalF32`, `cosWgsl_evalF32` |
| sin, cos: the Lean vectors equal a Python implementation, and are within the bound of `sin`, `cos` to 70 digits | tested | `check_sincos.py` |
| sin, cos: the compiled Rust is within the proven bound on every `f32` with `\|x\| ≤ π` | tested | `sincos_cpu.rs` (references `f64::sin`, `f64::cos`) |
| sin, cos: two mutants leave the bound; the third gives the same bits on the domain | tested | `check.sh`, `F32Transcendentals/SinCosMutant.lean` |
| sin(ln x): the program is checked and its value is `sinValue ops (Log.value ops x)` over every binary32 interface; its Rust and WGSL ASTs return that value | proven | `F32Transcendentals.Rings.program_evalWith`, `program_checked`, `ringsRust_evalF32`, `ringsWgsl_evalF32` |
| sin(ln x): on finite `1/16 ≤ x ≤ 16`, a finite `z` with `\|z − sin(ln x)\| ≤ 4.2·u + 5.5·u·\|ln x\| ≤ 20·u` | proven, in `experiments/exp-f32` (mathlib) | `ExpF32.RingsBound.rings_f32_error`, `rings_f32_error_20u` |
| sin(ln x): a bound relative to `\|sin(ln x)\|` | unknown | not proven |
| sin(ln x): the Lean vectors equal the Python implementation, and those in the range are within the bound of `sin(ln x)` to 70 digits | tested | `check_rings.py` |
| sin(ln x): the compiled Rust has the bits of the Lean vectors and is within the bound on every `f32` with `1/16 ≤ x ≤ 16` | tested | `rings_cpu.rs` (reference `f64::sin(f64::ln(x))`) |
| sin(ln x): two mutants leave the bound | tested | `check.sh`, `F32Transcendentals/RingsMutant.lean` |
| bumps: the program is checked and its value is `0.7·u + 0.6·w` of the two `Exp.value`s, none when either has none, over every binary32 interface; its Rust and WGSL ASTs return that value | proven | `F32Transcendentals.Bumps.program_checked`, `program_evalWith`, `program_evalWith_of_values`, `bumpsRust_evalF32`, `bumpsWgsl_evalF32`, from `Evidentc.Ir.Exp.decls_evalWith` |
| bumps: the compiled Rust has the bits of the Lean vectors on which the IR program has a value | tested | `bumps_cpu.rs` |
| bumps: an error bound against `0.7·e^(-a²) + 0.6·e^(-b²)` | unknown | not proven |
| atan2: the program is checked, its value is `Atan2.value ops y x` over every binary32 interface, and its Rust and WGSL ASTs return it | proven | `F32Transcendentals.Atan2.program_checked`, `program_evalWith`, `atan2Rust_evalF32`, `atan2Wgsl_evalF32` |
| atan2: the values at `(±0, ±0)` and `(±∞, ±∞)` are those of C's Annex F | proven | `F32Transcendentals.Atan2.special_zero_inf` (by `decide`) |
| atan2: on finite pairs not both zero, `\|z − θ\| ≤ 4.1·u·\|θ\| + 2^-149` | proven | `ExpF32.Atan2Bound.atan2_f32_error` (`experiments/exp-f32`, mathlib) |
| atan2: the Lean vectors equal a Python implementation and are within `4.1·u·\|θ\| + 2^-149` of `θ` to 70 digits; the compiled Rust has their bits, the special values of section 4 on `V × V` (as has `f32::atan2` on the platform of the run), and is within that bound on S1, S2, S3 | tested | `check_atan2.py`, `atan2_cpu.rs` (reference `f64::atan2`) |
| atan2: five mutants are caught, the sixth (degree 21) is not | tested | `check.sh`, `F32Transcendentals/Atan2Mutant.lean` |
| atan2 on lavapipe: the program's bits on every pair but `(±∞, ±∞)` (a NaN there); the built-in `atan2` differs from C's Annex F at 22 of 273 special pairs | tested, with the record `../gpu-conformance/records/atan2.json` | `../gpu-conformance/run-atan2.sh` |
| hue: the programs are checked and their values are `cos`, `sin` of the guarded `atan2(b, a)`; their Rust and WGSL ASTs return them | proven | `F32Transcendentals.Hue.cos_evalWith`, `sin_evalWith`, `cosRust_evalF32`, `sinRust_evalF32`, `cosWgsl_evalF32`, `sinWgsl_evalF32` |
| hue: an absolute bound `18·u + 2^-149` (`4.2 + π·4.1` rounded up) of `cos θ`, `sin θ` where the guard holds; `1`, `0` where it does not | proven | `ExpF32.HueBound.hue_cos_error`, `hue_sin_error` (`experiments/exp-f32`, mathlib) |
| hue: the compiled Rust has the bits of the Lean vectors and is within `18·u + 2^-149` on S5; two mutants leave it | tested | `hue_cpu.rs` (reference `a/hypot`, `b/hypot` in `f64`), `check.sh` |

`check.sh` checks that every theorem a proven claim of the manifest names is printed by `Axioms.lean`, or, for the error bounds (the names `ExpF32.*`), is listed in `../exp-f32/Axioms.lean`; that the bounds are proven and their axioms accepted is checked by `experiments/exp-f32/check.sh`, not by this one.

**Outside the domain** the program has a value, which is not `ln x`: at `+0`, `-0` and the smallest subnormal `2^-149` the finite `-91.6` (not `-∞`, and not `ln 2^-149 = -103.3`), at `-1` the finite `-84.46` (in the vectors, the 1013 negative inputs at or below `-2` give a NaN and the other 967 negative inputs a finite value that is not `ln x`), at `+∞` and at a NaN a NaN (the `#guard` tests of `F32Transcendentals/Log.lean`). A subnormal input is scaled by `2^127` but not normalised, so its result is not `ln x` either. A caller that needs `-∞`, a NaN for a negative input, or subnormal inputs handles them before the call.

**Against the pre-registration.**

- H1 (bound, proven): met with `c = 5.5`. The terms of the proof sum to about `5.26·u` (the series part `3.25·u`, as `lm_err` states, the two sums of the reconstruction about `2·u`); `5.26` is an estimate from the proof, not a theorem.
- H2 (measured error at most `3·u`): not refuted. This is a reproduction of the prototype's measurement (`2.95·u`, stated in the pre-registration), not a prediction made without it. On every positive normal value the largest relative error against `f64::ln` was `2.9476·u` (at `x = 0x3F8102A3`), 0 values outside the bound (x86_64 Linux, Rust 1.97.1, this run).
- H3 (lowering): met. rustc and naga accept the emitted code; the 8028 Lean vectors equal the Python implementation and the compiled Rust (1032 results NaN on both sides, 1031 of them with other bits than the model's NaN).
- H4 (outside the domain): the program has a value on every bit pattern (`F32Transcendentals.Log.program_evalWith` gives `some`); the values are recorded above.
- Negative controls: each of the three mutants of the emitted Rust leaves the bound (the coefficient `1/5` as `1/4`: 183144509 values outside; the increment of `e` at `j = 1` as `2`: 1065353216; `ln2Lo` as `0`: 2122317824), and the Python check rejects a vector moved by one unit in the last place.
- Acceptance condition 4 (the outputs of `exp` unchanged): the six outputs of `exp` in `experiments/exp-f32` were compared byte for byte with those generated before the change, by hand, when `log` was added and again when it moved here (against the outputs of the commit before the move); neither `check.sh` repeats that comparison (the `cost.json` and the tested claims of `exp` still pass).
- Deviation: the pre-registration estimated about 60 operations; the emitted code has 37 arithmetic operations, 18 comparisons and 18 selections.

## Reproduce

Requires Lean 4.19.0, Rust (`RUSTUP_TOOLCHAIN=1.97.1`, as in CI), naga-cli 30.0.2 and Python 3; no mathlib. `bash check.sh` runs every step and exits nonzero, naming the failed step, on the first failure. CI runs it on every pull request (the `check (f32-transcendentals)` job).

```sh
(cd ../.. && lake build)          # evidentc alone
lake build                        # the program, its lowerings, their proofs and #guard tests
lake env lean Axioms.lean
mkdir -p out
lake exe generate log-rust > out/log_f32.rs && lake exe generate log-wesl > out/log_f32.wesl
lake exe generate log-vectors > out/log_vectors.txt && lake exe generate log-manifest > out/log_manifest.json
lake exe generate log-cost > out/log_cost.json
python3 ../../scripts/cost-check.py log-cost.json out/log_cost.json out/log_manifest.json
bash ../../scripts/check-generated.sh rust out out/log_f32.rs
bash ../../scripts/check-generated.sh wgsl out/log_f32.wesl
python3 check_log_vectors.py out/log_vectors.txt
rustc --edition=2021 -Dwarnings -O log_cpu.rs --extern log_f32=out/liblog_f32.rlib -o out/log_cpu
./out/log_cpu out/log_vectors.txt   # every positive normal f32 value
lake exe generate sincos-rust > out/sincos_f32.rs && lake exe generate sincos-wesl > out/sincos_f32.wesl
lake exe generate sincos-vectors > out/vectors_sincos.txt && lake exe generate sincos-manifest > out/sincos_manifest.json
python3 check_sincos.py out/vectors_sincos.txt
bash ../../scripts/check-generated.sh rust out out/sincos_f32.rs
rustc --edition=2021 -Dwarnings -O sincos_cpu.rs --extern sincos_f32=out/libsincos_f32.rlib -o out/sincos_cpu
./out/sincos_cpu vectors out/vectors_sincos.txt
./out/sincos_cpu bound   # every f32 with |x| <= pi, sin and cos against f64
lake exe generate rings-rust > out/rings_f32.rs && lake exe generate rings-wesl > out/rings_f32.wesl
lake exe generate rings-vectors > out/rings_vectors.txt && lake exe generate rings-manifest > out/rings_manifest.json
python3 check_rings.py out/rings_vectors.txt
bash ../../scripts/check-generated.sh rust out out/rings_f32.rs
rustc --edition=2021 -Dwarnings -O rings_cpu.rs --extern rings_f32=out/librings_f32.rlib -o out/rings_cpu
./out/rings_cpu vectors out/rings_vectors.txt
./out/rings_cpu bound    # every f32 with 1/16 <= x <= 16, against f64::sin(f64::ln(x))
lake exe generate bumps-rust > out/bumps_f32.rs && lake exe generate bumps-wesl > out/bumps_f32.wesl
lake exe generate bumps-vectors > out/bumps_vectors.txt && lake exe generate bumps-manifest > out/bumps_manifest.json
bash ../../scripts/check-generated.sh rust out out/bumps_f32.rs
bash ../../scripts/check-generated.sh wgsl out/bumps_f32.wesl
rustc --edition=2021 -Dwarnings -O bumps_cpu.rs --extern bumps_f32=out/libbumps_f32.rlib -o out/bumps_cpu
./out/bumps_cpu out/bumps_vectors.txt
```

`log-cost.json`, `sincos-cost.json`, `rings-cost.json` and `bumps-cost.json` are committed, and `check.sh` fails when the generator produces something else. After a change of the emitted code, regenerate them with `lake exe generate log-cost > log-cost.json`, `lake exe generate sincos-cost > sincos-cost.json`, `lake exe generate rings-cost > rings-cost.json` and `lake exe generate bumps-cost > bumps-cost.json`.
