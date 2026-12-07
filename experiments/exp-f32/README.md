# exp-f32

The exponential function `e^x` on `f32`, written as an `f32` program of the shared IR (`Evidentc.Ir.Exp.program`, in `Evidentc/Ir/Exp.lean`) from the IR's own operations, and lowered to Rust and WGSL by the shared checked lowerings. As [docs/transcendentals.md](../../docs/transcendentals.md) decides, `exp` is not lowered to a platform function: Rust leaves the precision of `f32::exp` unspecified, and WGSL's `exp` is accurate only to `3 + 2·|x|` ULP. The program reduces the argument with the IR's truncation, conversion to `u32` and bit cast, evaluates a polynomial, and scales by a power of two; its error bound against `Real.exp` is a theorem.

```rust
pub fn exp_f32(x: f32) -> f32 {
    let t: f32 = ((x) * (1.4426950408889634)) + (127.5);
    let k: f32 = (t.trunc()) - (127.0);
    let r: f32 = ((x) - ((k) * (0.693145751953125))) - ((k) * (0.0000014286068203094172));
    let p: f32 = (1.0) + ((r) * ((1.0) + ((r) * ((0.5) + ((r) * ((0.16666666666666666) + ((r) * ((0.041666666666666664) + ((r) * ((0.008333333333333333) + ((r) * ((0.001388888888888889) + ((r) * (0.0001984126984126984))))))))))))));
    (p) * (f32::from_bits((t as u32) << 23u32))
}
```

```wgsl
fn exp_f32(x: f32) -> f32 {
    let t: f32 = ((x) * (1.4426950408889634)) + (127.5);
    let k: f32 = (trunc(t)) - (127.0);
    let r: f32 = ((x) - ((k) * (0.693145751953125))) - ((k) * (0.0000014286068203094172));
    let p: f32 = (1.0) + ((r) * ((1.0) + ((r) * ((0.5) + ((r) * ((0.16666666666666666) + ((r) * ((0.041666666666666664) + ((r) * ((0.008333333333333333) + ((r) * ((0.001388888888888889) + ((r) * (0.0001984126984126984))))))))))))));
    return (p) * (bitcast<f32>(u32(t) << 23u));
}
```

## The construction

- **Reduction.** `t = x·log₂e + 127.5` lies between about 2 and 253 on `|x| ≤ 87`, so truncating it rounds `x·log₂e` to an integer `k` (ties up) and adds the exponent bias `127`. `trunc(t) - 127.0` is `k` as an `f32` value, exactly; `u32(t)` is `k + 127`, and `u32(t) << 23` is the bit pattern of `2^k`. Truncation is used, not rounding to nearest, because it is what both targets' conversions do; Rust's `f32::round` and WGSL's `round` differ on ties.
- **Cody–Waite split.** `ln 2 = ln2Hi + ln2Lo`, with `ln2Hi = 22713 / 2^15 = 0.693145751953125`, a binary32 value with 15 significant bits, so that `k·ln2Hi` is exact for `|k| ≤ 126`, and `ln2Lo = 0.0000014286068203094172`, the rest to 17 digits. `x - k·ln2Hi` is then rounded once, relative to its own small size, and `r` lies within `5.5·10^-8` of `x - k·ln 2`, with `|x - k·ln 2| ≤ 0.3466`.
- **Polynomial.** The Taylor polynomial of degree 7 of `e^r`, `Σ r^i / i!`, in Horner's form, with the coefficients `1/i!` as decimal literals (the shortest decimals of their binary64 values). Its remainder on `|r| ≤ 0.34661` is below `5.9·10^-9`.
- **Scaling.** `p · 2^k`, one more rounding, to a normal number: on `|x| ≤ 87`, `k` is between `-126` and `126` and `e^x` is above `2^-126`.

## Files

- `ExpF32/Kernel.lean` (Lean core and evidentc only): the Rust and WGSL ASTs from the checked lowerings, each proven to return `Evidentc.Ir.Exp.value ops x`, the program's value, over every binary32 interface (`expRust_evalF32`, `expWgsl_evalF32`), with no const-expression in the WGSL (`expWgsl_noConstArith`). The program itself, its check (`Evidentc.Ir.Exp.program_checked`) and its value (`Evidentc.Ir.Exp.program_evalWith`, `Evidentc.Ir.Exp.program_eval`) are in the shared library.
- `ExpF32.lean`: imports the kernel and the error bounds `Binary32Real.Exp` (mathlib, through [`experiments/binary32-real`](../binary32-real/)) `ExpF32.LogBound`, `ExpF32.SinCosBound`, `ExpF32.RingsBound`, `ExpF32.Atan2Bound` and `ExpF32.HueBound`, so that `lake build` checks them.
- `Main.lean`: the generator (`rust`, `wesl`, `vectors`, `convert-vectors`, `manifest`, `cost`, `check SPEC`). It imports `ExpF32.Kernel` only, so it does not link mathlib.
- `ExpF32/LogBound.lean` (mathlib): the error bound of the natural logarithm, whose program is in [`experiments/f32-transcendentals`](../f32-transcendentals/); see [The error bound of `log`](#the-error-bound-of-log).
- `ExpF32/SinCosBound.lean` (mathlib): the error bounds of `sin` and `cos`, whose programs are in [`experiments/f32-transcendentals`](../f32-transcendentals/); see [The error bounds of `sin` and `cos`](#the-error-bounds-of-sin-and-cos).
- `ExpF32/RingsBound.lean` (mathlib): the error bound of the shading kernel `sin(ln x)`, whose program is in [`experiments/f32-transcendentals`](../f32-transcendentals/); see [The error bound of the shading kernel](#the-error-bound-of-the-shading-kernel-sinln-x).
- `ExpF32/Atan2Bound.lean`, `ExpF32/HueBound.lean` (mathlib): the error bounds of `atan2` and of the hue kernel, whose programs are in [`experiments/f32-transcendentals`](../f32-transcendentals/); see [The error bounds of `atan2` and of the hue kernel](#the-error-bounds-of-atan2-and-of-the-hue-kernel).
- `Axioms.lean`: prints the axioms of the theorems, the error bounds of `exp`, `log`, `sin`, `cos`, `sin(ln x)`, `atan2` and the hue kernel included.
- `check_vectors.py`: an independent implementation in Python, with exact rational arithmetic, of the program (every `+`, `-`, `*` and literal rounded to nearest, ties to even; truncation, conversion and bit cast on bit patterns), against the Lean vectors; and `e^x` computed with the `decimal` module at 60 digits, against the proven bound.
- `vectors_cpu.rs`: the compiled Rust against the Lean vectors, Rust's `f32::trunc` and `as u32` against the Lean model's `Binary32.trunc` and `Binary32.toU32` (the `f32` results under bit equality up to NaN, `scripts/f32_results.rs`: the same bits on results that are not NaN, and a NaN for a NaN; no result of the vectors is a NaN, so they have the model's bits, while 29 of the 30 NaN results of `f32::trunc` have other bits than the model's NaN), and the compiled Rust against the proven bound on every `f32` value with `|x| ≤ 87`, with `f64::exp` as the reference.
- `cost.json`: the static cost of the emitted function (`lake exe generate cost`): 8 `f32.add`, 3 `f32.sub`, 11 `f32.mul`, one `f32.trunc`, one `f32_to_u32`, one `u32.shl` and one `u32_bits_to_f32` in each language.
- `tested-claims.txt`: the rules that tie the tested claims of the manifest to what `check.sh` and `experiments/gpu-conformance/run-exp.sh` observed (`scripts/tested-claims.py`).

## Claims

| Claim | Status | Evidence |
|---|---|---|
| The IR program's value is `Evidentc.Ir.Exp.value Binary32.rne x`, which has no value where the conversion to `u32` or the bit cast has none | proven | `Evidentc.Ir.Exp.program_eval`, `Evidentc.Ir.Exp.program_checked` |
| On finite `\|x\| ≤ 87`, the IR program returns a finite `z` with `\|z − e^x\| ≤ 6·u·e^x` | proven | `Binary32Real.exp_f32_error` |
| The Rust and WGSL ASTs return the program's value over every binary32 interface | proven | `ExpF32.expRust_evalF32`, `ExpF32.expWgsl_evalF32`, `Evidentc.Ir.FWord.toRust_evalWord`, `Evidentc.Ir.FWord.toWgsl_evalWord` |
| Rust's `+`, `-`, `*`, `f32::trunc`, `as u32` and `f32::from_bits` are the model's on the program's domain | assumed | Rust reference (Numeric cast) and standard library documentation of Rust 1.97.1 |
| `Binary32.trunc` and `Binary32.toU32` agree with Rust's `f32::trunc` (bit equality up to NaN) and `as u32` | tested | `vectors_cpu.rs` on the bit patterns of `generate convert-vectors` |
| WGSL's operations are binary32 with round-to-nearest-even | unknown | WGSL does not promise it |
| Where the WGSL AST's semantics can differ from WGSL | assumed | WGSL § 14.4.4, § 15.7.2–§ 15.7.6, § 17.1.2.16, § 17.2.1, § 17.5.63 |
| Every result the WGSL accuracy table allows, without reassociation of the reduction, is within `17·u` of the CPU result | unknown | the derivation below, by hand, not formalised |
| The Lean vectors equal an independent Python implementation, and are within the bound of `e^x` to 60 digits | tested | `check_vectors.py` |
| The compiled Rust is within the proven bound on every `f32` with `\|x\| ≤ 87` | tested | `vectors_cpu.rs` (reference `f64::exp`) |
| On lavapipe, the WGSL result is within `17·u` of the Rust result | tested | `experiments/gpu-conformance/run-exp.sh`, recorded in `experiments/gpu-conformance/records/exp.json` |

The manifest (`lake exe generate manifest`) lists every claim, with its scope and the counts that the checks observed.

## Tolerance on the GPU

The tolerance of the GPU test, `17·u` relative to the CPU result, comes from the WGSL accuracy table (§ 15.7.4.1) by the argument below. It follows the proof of `Binary32Real.exp_f32_error` with WGSL's freedoms in place of round-to-nearest-even; it is not a Lean theorem, so the claim `gpu_tolerance_from_wgsl` is `unknown`.

- **Per operation.** Each `+`, `-` and `*` is correctly rounded, up or down (§ 15.7.2, § 15.7.4.1): within `2u` relative of its exact result, or `2^-126` absolute for a result that may be flushed to zero. A fused multiply-add (§ 15.7.5) is at least as accurate. A literal that is not a binary32 value is within `2u` (and `2^-52` for the step through `AbstractFloat`) of its decimal value; `127.5`, `127.0`, `1.0`, `0.5` and `ln2Hi` are binary32 values, so exact. `trunc`, `u32(t)` on `0 < t < 2^32`, `<< 23u` and `bitcast<f32>` of a normal pattern are exact (§ 15.7.4.1, § 15.7.6, § 17.2.1).
- **Exact steps.** `trunc(t) - 127.0` and `k * ln2Hi` have representable exact results, which the table's "correctly rounded" leaves no freedom on.
- **Not assumed away:** reassociation (§ 15.7.5). An implementation may evaluate `(x - k * ln2Hi) - k * ln2Lo` as `x - (k * ln2Hi + k * ln2Lo)`, where the rounding of the sum is about `2u·|k·ln 2|`, up to `87·2u` absolute, and the bound below does not hold. The derivation assumes no reassociation of that expression.
- **Reduction.** `t` is within `4.6·10^-5` of `x·log₂e + 127.5`, and `log₂e` within `2u` relative, so `|x - k·ln 2| ≤ 0.34662`; `kᵢ` stays in `[1, 253]`. The reduced argument is within `8.3·10^-8` (`1.39·u`) of `x - k·ln 2`.
- **Polynomial.** Horner's form with `2u` per operation: at most `4.79·u` absolute; the coefficients rounded either way add `0.002·u`; the Taylor remainder `0.1·u`.
- **GPU against `e^x`.** Dividing the absolute errors by `e^(-0.34662) ≥ 0.707`, adding the reduction's `1.39·u` and the last product's `2u`: within `10.4·u` relative of `e^x`.
- **GPU against CPU.** With `Binary32Real.exp_f32_error`, the CPU result is within `6·u` of `e^x`. Their difference, relative to the CPU result, is at most `(10.4·u + 6·u) / (1 − 6·u)`, below `16.5·u`. The test uses `17·u`.

Outside `|x| ≤ 87` the function is not claimed to compute `e^x`, and Rust and WGSL may convert `t` differently (from `2^32` up, or at a NaN); the inputs of `generate vectors` outside the domain are run and counted, but not held to the tolerance.

## The error bound of `log`

The natural logarithm `F32Transcendentals.Log.program`, its Rust and WGSL lowerings, its generator and its tests are in [`experiments/f32-transcendentals`](../f32-transcendentals/), which depends on Lean core and evidentc only; its README has the claims and the results. Its error bound needs mathlib and is proven here, in `ExpF32/LogBound.lean`, which imports that program (this package requires `f32-transcendentals` by path):

- `ExpF32.LogBound.log_f32_error`: for every finite `x` with `x ≥ 2^-126` (the positive normal numbers), the program returns, in the IR's semantics (`Binary32.rne`), a finite `z` with `|z − ln x| ≤ 5.5·u·|ln x|`, `u = 2^-24`, against mathlib's `Real.log`; from `ExpF32.LogBound.reduce` (the exponent, the kernel deciding the 254 exponents) and `ExpF32.LogBound.lm_err` (the series).

`lake build` checks it and `check.sh` prints its axioms (`Axioms.lean`). The work was done in this experiment and split afterwards; the outputs of `exp` are unchanged by it.

## The error bounds of `sin` and `cos`

The programs `F32Transcendentals.SinCos.sinProgram` and `cosProgram`, their lowerings, the mutants of the negative controls, their generator and their tests are in [`experiments/f32-transcendentals`](../f32-transcendentals/), with their claims, results and pre-registration. Their error bounds need mathlib and are proven here, in `ExpF32/SinCosBound.lean`:

- `ExpF32.SinCosBound.sin_f32_error`, `ExpF32.SinCosBound.cos_f32_error`: for every finite `x` with `|x| ≤ π`, each program returns, in the IR's semantics (`Binary32.rne`), a finite `z` with `|z − sin x| ≤ 4.2·u·|sin x|`, respectively `|z − cos x| ≤ 4.2·u·|cos x|`, `u = 2^-24`, against mathlib's `Real.sin` and `Real.cos`.

`lake build` checks them and `check.sh` prints their axioms and those of the lemmas they rest on (`Axioms.lean`). The work was done in this experiment and split afterwards; the outputs of `exp` are those of `main`.

## The error bound of the shading kernel `sin(ln x)`

The kernel `F32Transcendentals.Rings.program` (`rings_f32(x) = sin(ln x)`, the program of `log` followed by that of `sin`), its lowerings, mutants, generator, tests and pre-registration are in [`experiments/f32-transcendentals`](../f32-transcendentals/). Its bound composes the two bounds above, in `ExpF32/RingsBound.lean`:

- `ExpF32.RingsBound.rings_f32_error`: for every finite `x` with `1/16 ≤ x ≤ 16`, the kernel returns a finite `z` with `|z − sin(ln x)| ≤ 4.2·u + 5.5·u·|ln x|`, against mathlib's `Real.sin` and `Real.log`; `ExpF32.RingsBound.rings_f32_error_20u`: so `|z − sin(ln x)| ≤ 20·u` on that range. On the range `|ln x| ≤ 2.7726` (`abs_log_le`), so the computed logarithm lies in `[-π, π]`, the domain of `sin_f32_error`, and `|sin a − sin b| ≤ |a − b|` (`ExpF32.SinCosBound.sin_lip`) carries the error of `log` through `sin`. The bound is absolute; no relative bound is proven.

## The error bounds of `atan2` and of the hue kernel

The programs `F32Transcendentals.Atan2.program` and `F32Transcendentals.Hue.cosProgram`, `sinProgram`, their lowerings, mutants, generator, tests and pre-registration (`PREREGISTRATION-atan2.md`) are in [`experiments/f32-transcendentals`](../f32-transcendentals/).

- `ExpF32.Atan2Bound.atan2_f32_error`: for every pair of finite `y`, `x` that are not both zero, the program returns a finite `z` with `|z − θ| ≤ 4.1·u·|θ| + 2^-149`, where `θ` (`theta`) is mathlib's `Complex.arg (x + y·i)`, except `−π` for `y = −0` and `x < 0`. `atan2_value` adds `|z| ≤ fl(π)`.
- `ExpF32.HueBound.hue_cos_error`, `hue_sin_error`: for finite `a`, `b`, where the computed guard `10^-12 < a·a + b·b` holds, the programs return a finite `z` with `|z − cos θ(b, a)| ≤ 18·u + 2^-149` (`sin` for the second), absolute; where it does not, exactly `1` and `0`.

## Reproduce

Requires Lean 4.19.0, mathlib v4.19.0 (pinned in `lake-manifest.json`, through `experiments/binary32-real`), Rust (`RUSTUP_TOOLCHAIN=1.97.1`, as in CI), naga-cli 30.0.2 and Python 3. `bash check.sh` runs every step and exits nonzero, naming the failed step, on the first failure. CI runs it on every pull request (the `check (exp-f32)` job).

```sh
(cd ../.. && lake build)          # evidentc alone; its #guard tests compare trunc and toU32 with the machine
lake exe cache get
lake build                        # the proofs, the error bound included
lake env lean Axioms.lean
mkdir -p out
lake exe generate rust > out/exp_f32.rs
lake exe generate wesl > out/exp_f32.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate convert-vectors > out/convert_vectors.txt
lake exe generate manifest > out/manifest.json
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json
bash ../../scripts/check-generated.sh rust out out/exp_f32.rs
bash ../../scripts/check-generated.sh wgsl out/exp_f32.wesl
python3 check_vectors.py out/vectors.txt
lake exe generate check bounded_numeric_error=proven                          # met
lake exe generate check bounded_numeric_error=proven,gpu_tolerance_from_wgsl=proven   # exits 1: not proven
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern exp_f32=out/libexp_f32.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt out/convert_vectors.txt   # about a minute: every f32 with |x| <= 87
bash ../gpu-conformance/run-exp.sh   # optional, not in check.sh: needs lavapipe
```

`cost.json` is committed, and `check.sh` fails when the generator produces something else. After a change of the emitted code, regenerate it with `lake exe generate cost > cost.json`.
