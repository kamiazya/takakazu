# exp-f32

The exponential function `e^x` on `f32`, written as an `f32` program of the shared IR (`Evidentc.Ir.Exp.program`, in `Evidentc/Ir/Exp.lean`) from the IR's own operations, and lowered to Rust and WGSL by the shared checked lowerings. As [docs/transcendentals.md](../../docs/transcendentals.md) decides, `exp` is not lowered to a platform function: Rust leaves the precision of `f32::exp` unspecified, and WGSL's `exp` is accurate only to `3 + 2·|x|` ULP. The program reduces the argument with the IR's truncation, conversion to `u32` and bit cast, evaluates a polynomial, and scales by a power of two; its error bound against `Real.exp` is a theorem. The experiment also holds `sin` and `cos` on `[-π, π]`, built the same way ([sin and cos](#sin-and-cos)).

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
- `ExpF32.lean`: imports the kernel and the error bound `Binary32Real.Exp` (mathlib, through [`experiments/binary32-real`](../binary32-real/)), so that `lake build` checks both.
- `Main.lean`: the generator (`rust`, `wesl`, `vectors`, `convert-vectors`, `manifest`, `cost`, `check SPEC`). It imports `ExpF32.Kernel` only, so it does not link mathlib.
- `Axioms.lean`: prints the axioms of the theorems, the error bound included.
- `check_vectors.py`: an independent implementation in Python, with exact rational arithmetic, of the program (every `+`, `-`, `*` and literal rounded to nearest, ties to even; truncation, conversion and bit cast on bit patterns), against the Lean vectors; and `e^x` computed with the `decimal` module at 60 digits, against the proven bound.
- `vectors_cpu.rs`: the compiled Rust against the Lean vectors, Rust's `f32::trunc` and `as u32` against the Lean model's `Binary32.trunc` and `Binary32.toU32` (the `f32` results under bit equality up to NaN, `scripts/f32_results.rs`: the same bits on results that are not NaN, and a NaN for a NaN; no result of the vectors is a NaN, so they have the model's bits, while 29 of the 30 NaN results of `f32::trunc` have other bits than the model's NaN), and the compiled Rust against the proven bound on every `f32` value with `|x| ≤ 87`, with `f64::exp` as the reference.
- `cost.json`: the static cost of the emitted functions (`lake exe generate cost`): for `exp_f32`, 8 `f32.add`, 3 `f32.sub`, 11 `f32.mul`, one `f32.trunc`, one `f32_to_u32`, one `u32.shl` and one `u32_bits_to_f32` in each language; for `sin_f32` and `cos_f32`, each 3 `f32.add`, 14 `f32.sub`, 17 `f32.mul`, 2 `f32.trunc`, 3 `f32.lt` and 3 `select`.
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
| sin, cos: on finite `\|x\| ≤ π`, each program returns a finite `z` within `4.2·u` relative of `sin x`, `cos x` | proven | `ExpF32.SinCosBound.sin_f32_error`, `ExpF32.SinCosBound.cos_f32_error` |
| sin, cos: the Rust and WGSL ASTs return the programs' values over every binary32 interface | proven | `ExpF32.SinCos.sinRust_evalF32`, `cosRust_evalF32`, `sinWgsl_evalF32`, `cosWgsl_evalF32` |
| sin, cos: the Lean vectors equal a Python implementation, and are within the bound of `sin`, `cos` to 70 digits | tested | `check_sincos.py` |
| sin, cos: the compiled Rust is within the proven bound on every `f32` with `\|x\| ≤ π` | tested | `sincos_cpu.rs` (references `f64::sin`, `f64::cos`) |
| sin, cos: two mutants leave the bound; the third gives the same bits on the domain | tested | `check.sh`, `ExpF32/SinCosMutant.lean` |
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

## sin and cos

`sin_f32` and `cos_f32` compute `sin x` and `cos x` on `[-π, π]` as two `f32` programs of the shared IR (`ExpF32.SinCos.sinProgram`, `cosProgram`, in `ExpF32/SinCos.lean`), lowered by the same checked lowerings, without a change to `Evidentc/`. They were pre-registered in [PREREGISTRATION.md](PREREGISTRATION.md) before their code and proofs were committed.

- **Reduction.** `t = x·(2/π) + 4.5` lies between about `2.5` and `6.5`, so `kᵢ = trunc(t)` is between `2` and `6` and `k = kᵢ - 4` is `x·2/π` rounded to an integer (truncation with an offset; the IR has no `floor`).
- **Cody–Waite, three parts.** `r = ((x - k·pio2Hi) + k·pio2Mid) + k·pio2Lo`, where `pio2Hi` is the `f32` value nearest `π/2` and the two lower parts are added because a literal cannot be negative. For `|k| ≤ 2` the three products are exact, and `x - k·pio2Hi` is exact (Sterbenz), so `r` is within `2.0001·u·|x - k·π/2|` of `x - k·π/2`, also near the zeros of `sin` and `cos`.
- **Polynomials.** The Taylor polynomials of degree 9 of `sin r` (`r - r·(r²·ps)`) and of degree 10 of `cos r` (`1 - r²·pc`), in Horner's form in `r²` with the alternating signs written as subtractions.
- **Quadrant.** `q = kᵢ - 4·trunc(kᵢ·0.25)` is `k mod 4`; `selectLt` chooses `s`, `c`, `0 - s` or `0 - c` for `sin`, and `c`, `0 - s`, `0 - c` or `s` for `cos`.

The error bound is `ExpF32.SinCosBound.sin_f32_error` and `cos_f32_error` (mathlib): for every finite `x` with `|x| ≤ π`, each program returns a finite `z` with `|z - sin x| ≤ 4.2·u·|sin x|`, respectively `|z - cos x| ≤ 4.2·u·|cos x|`. The proof gives about `3.83·u` for the `sin` polynomial and `4.13·u` for the `cos` polynomial after the reduction; each function uses both. The pre-registered prediction of a constant of at most `4` is refuted by this proof; whether a tighter argument reaches `4` is not known.

Files: `ExpF32/SinCos.lean` (the programs, their values and the Rust and WGSL ASTs, Lean core and evidentc), `ExpF32/SinCosBound.lean` (the bound, with mathlib), `ExpF32/SinCosMutant.lean` (three mutants, the negative controls), `check_sincos.py` (the programs in Python with exact rational arithmetic, against the Lean vectors, and `sin` and `cos` at 70 digits), `sincos_cpu.rs` (the emitted Rust against the Lean vectors, and against the bound on every `f32` value with `|x| ≤ π`, with `f64::sin` and `f64::cos` as references), `sincos_same.rs` (two builds compared bit for bit on that domain).

Negative controls (`check.sh`): with the quadrants 1 and 3 exchanged, or with the last coefficient of the `sin` polynomial dropped, the measurement finds inputs outside the bound. Without the third part of the Cody–Waite split the results have the same bits as the program on every input of the domain: `|k·pio2Lo|` is below half a unit in the last place of `r` whenever `k ≠ 0`, so this mutant is equivalent on `[-π, π]` and no check of outputs there can catch it. The third part is kept, as decided before the pre-registration; on this domain it changes no result.

Deviations from [PREREGISTRATION.md](PREREGISTRATION.md), recorded here as its rule asks:

- **The constant of the bound.** The prediction `C ≤ 4` (H1) is refuted. The value `4.2·u` was chosen after the proof had given about `3.83·u` and `4.13·u`, that is, after the refutation, as a round number above both; it is not a pre-registered value.
- **The digits of the reference.** H3 names `sin` and `cos` computed with `decimal` at 60 digits; `check_sincos.py` uses 70 significant digits (the series is summed at 80 and rounded to 70). The reason was a margin: the terms of the Taylor series near `|x| = π` exceed the result, and the extra digits keep the summation's rounding far below the 60 digits named. Using more digits makes the reference more accurate, not the test weaker; the change was made when the checker was written, before any result was seen.
- **The stop rule.** `ExpF32/SinCosBound.lean` has 1480 lines, above the guide of 1200 in section 5. The overrun was found when the proof was nearly complete (the reduction, the polynomials and the remainders were proven, and only the step back to `ρ` and the quadrant were left), so it was finished rather than stopped; no statement was weakened.
- **H6, the manifest.** The claims and the cost of `exp_f32` keep their text (the line of `exp_f32` in `cost.json` only gains a trailing comma). The member `model` of the manifest keeps the text of `exp` and has the text of `sin` and `cos` appended after it.
- **H5 (c).** The equivalence check (`sincos_same.rs`) runs the self-test of `scripts/f32_results.rs` and a positive control (a result with its last bit changed is reported as a mismatch) before comparing, so that "the same bits on every input" is not the output of a comparison that cannot fail.

Not done: no GPU run of `sin_f32` and `cos_f32`, and no tolerance between CPU and GPU is derived for them (`sincos_gpu_values` is `unknown`).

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
lake exe generate rust-sincos > out/sincos_f32.rs
lake exe generate wesl-sincos > out/sincos_f32.wesl
lake exe generate vectors-sincos > out/vectors_sincos.txt
python3 check_sincos.py out/vectors_sincos.txt
lake exe generate check bounded_numeric_error=proven                          # met
lake exe generate check bounded_numeric_error=proven,gpu_tolerance_from_wgsl=proven   # exits 1: not proven
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern exp_f32=out/libexp_f32.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt out/convert_vectors.txt   # about a minute: every f32 with |x| <= 87
bash ../../scripts/check-generated.sh rust out out/sincos_f32.rs
rustc --edition=2021 -Dwarnings -O sincos_cpu.rs --extern sincos_f32=out/libsincos_f32.rlib -o out/sincos_cpu
./out/sincos_cpu vectors out/vectors_sincos.txt
./out/sincos_cpu bound   # minutes: every f32 with |x| <= pi, sin and cos against f64
bash ../gpu-conformance/run-exp.sh   # optional, not in check.sh: needs lavapipe
```

`cost.json` is committed, and `check.sh` fails when the generator produces something else. After a change of the emitted code, regenerate it with `lake exe generate cost > cost.json`.
