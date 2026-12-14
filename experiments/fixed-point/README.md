# fixed-point

Binary fixed-point arithmetic on integers: a format (signedness, width, fractional bits), three roundings and three overflow policies, with proofs of what a stored word denotes, of the error of encoding, adding, multiplying and rescaling, and of a format derived from an input range and a tolerance for one expression class, a linear filter. For a concrete filter, the derived format is computed by IR programs over `u32` words of the shared IR; the IR programs and their Rust and WGSL ASTs are proven to compute the model (the printed text, rustc and naga are not), and the printed Rust and WESL kernels are tested against vectors from the Lean model, compared with exact rationals and with binary32, and run on a CPU Vulkan driver. Everything is Lean core and the shared evidentc library; no mathlib.

## Design

**Format.** `FixedPoint.Format` is a signedness, a width `w` (bits of the stored word) and a number `f` of fractional bits. A value is an integer `n` in the range, `[-2^(w-1), 2^(w-1) - 1]` (signed, two's complement) or `[0, 2^w - 1]` (unsigned), and denotes the rational `n · 2^-f` exactly. The integer bits are `w - 1 - f` (signed) or `w - f` (unsigned); the README writes a signed format of width 17 with 13 fractional bits as `Q3.13`. Lean core has no rational type with order lemmas (it is in Batteries and mathlib), so every statement about rationals is written with the denominators multiplied out: `|n · 2^-f - a / d| ≤ e` becomes an inequality between integers.

**Rounding.** `divRound m a d` is the integer quotient `a / d` (`d > 0`) rounded by the mode `m`: `floor` (toward −∞, `Int.ediv`), `trunc` (toward zero) or `nearestEven` (ties to even). Every rounding of the experiment is one of these: encoding a rational `a / d` with `f` fractional bits rounds `a · 2^f / d`; narrowing from `f` to `g` fractional bits rounds `n / 2^(f-g)`; the product of two values rounds `x · y / 2^f`.

**Overflow policy.** `Format.fit p n` returns `n` as a value of the format under `wrapping` (modulo `2^w` into the range, which is what the stored word holds), `saturating` (clamped to the nearer end) or `checked` (`none` outside the range). The policies follow `experiments/overflow-policy`, which proves them for the 32-bit sum on words; here they are functions of the exact integer, for every width.

**Operations.** `add` and `sub` on one format are exact when the result is in range. `mul` forms the exact product (format `(2w, 2f)`: a 32-bit format needs a 64-bit intermediate) and rounds it once to `f` fractional bits. `rescale` multiplies by `2^(g-f)` when the target has more fractional bits (exact when the target also has at least as many integer bits) and rounds once when it has fewer.

**Derived format** (`FixedPoint.Dot`). The expression class is a linear filter `y = Σ c_i · x_i` with constant rational coefficients. A `Problem` gives the coefficients over a common denominator, the input range `[lo, hi]`, the tolerance `tol` on the absolute error, and the rounding of the result. The computation a plan prescribes for `f` fractional bits: encode every input and every coefficient with `f` fractional bits by nearest-even, form the products exactly with `2f` fractional bits, sum them exactly in a signed 32-bit accumulator, and round the sum once to `f` fractional bits. With `K = 2^f`, `h` = 1 (nearest-even) or 2 (floor, trunc), `C_i` the encoded coefficients and `A = max(|lo|, |hi|)`, the error is at most

```
h / (2K) + Σ|C_i| / (2K²) + n · A / (2K)
```

(the result's rounding, the input rounding weighted by the coefficients, the coefficient rounding weighted by the inputs). `Problem.derive` returns the least `f < 32` for which this bound is at most `tol` (`errorOk`) and the largest possible sum of products, `xmax · Σ|C_i|` with `xmax` the largest encoded input, fits the 32-bit accumulator (`accOk`); the input and output widths are `1 + bits(xmax)` and `1 + bits(ymax)`. `derive_sound` proves that the plan it returns is sufficient: for every vector of rational inputs `a_i / d` in the range, the computation with every step checked does not overflow and returns a result within `tol` of the exact value. It is not shown to be the least format that meets the tolerance; the bound is not attained in general.

**Instance and kernel** (`FixedPoint.Kernel`). The 5-tap Savitzky–Golay smoothing filter `(-3, 12, 17, 12, -3) / 35` on `[-4, 4]` with tolerance `3/2000`. `derive` chooses `f = 13` for both roundings (`sg_derive`, decided by the kernel): inputs and output `Q3.13` (signed, width 17), coefficients `(-702, 2809, 3979, 2809, -702) · 2^-13`, a signed 32-bit accumulator with 26 fractional bits, encoded inputs of magnitude at most `xmax = 32768`. The kernel is two IR programs over five `u32` words (the `i32` bits of the encoded inputs):

```rust
pub fn fir_nearest(x0: u32, x1: u32, x2: u32, x3: u32, x4: u32) -> u32 {
    let s = x0.wrapping_mul(4294966594u32).wrapping_add(x1.wrapping_mul(2809u32).wrapping_add(x2.wrapping_mul(3979u32).wrapping_add(x3.wrapping_mul(2809u32).wrapping_add(x4.wrapping_mul(4294966594u32)))));
    let m = (s >> 31u32).wrapping_mul(4294967295u32);
    let q = ((s ^ m) >> 13u32) ^ m;
    q.wrapping_add((s & 8191u32).wrapping_add(4095u32).wrapping_add(q & 1u32) >> 13u32)
}
```

`q` is the arithmetic shift of `s` written with the logical shift of the IR (`m` is the sign of `s` spread over 32 bits); `fir_floor` returns `q`, `fir_nearest` adds the carry of round-to-nearest-even. The wrapping operations never wrap on the domain: the sum of products is at most `32768 · 11001 < 2^31` in magnitude. `fir_f32` is the same filter in binary32, generated the same way, for the comparison.

## Theorems

All in `FixedPoint/`; `lake env lean Axioms.lean` prints only `propext`, `Classical.choice` and `Quot.sound` for each of the 61 listed names, and nothing for those decided by `decide +kernel`.

| Theorem | Statement |
|---|---|
| `Format.decode_word`, `decode_word_of_inRange`, `decode_inRange`, `wrap_congr` | the stored word of `n` holds `n` on the range and `n` modulo `2^w` into the range elsewhere; every word holds a value of the range |
| `Format.encode_exact` | the rational `n · 2^-f` is encoded as `n` by every mode |
| `divRound_err`, `divRound_err_lt` | `2 · \|a − q · d\| ≤ h · d`; `\|a − q · d\| < d` |
| `divRound_floor_spec`, `divRound_trunc_spec`, `divRound_nearestEven_tie`, `divRound_exact` | the directions of floor and trunc, ties to even, exact division of multiples |
| `Format.encode_err` | `\|n · 2^-f − a / d\| ≤ h · 2^-(f+1)` |
| `Format.fit_of_inRange`, `fit_inRange`, `fit_checked_none`, `fit_saturating_out`, `fit_wrapping_congr` | the three policies |
| `Format.add_exact`, `sub_exact`, `add_overflow` | exact in range; checked fails and saturating clamps outside |
| `Format.mul_wide`, `mul_err` | the exact product is in the format `(2w, 2f)`; the rounded product is within `h · 2^-(f+1)` of the product of the rationals |
| `Format.rescale_widen`, `rescale_narrow` | widening is exact and in range; narrowing rounds once |
| `derive_sound`, `planAt_sound` | the derived plan does not overflow and meets the tolerance on every input vector in the range |
| `sg_derive`, `sg_planAt`, `sg_xmax` | the plan of the instance (kernel decide) |
| `firFloor_eval`, `firNearest_eval` | on every five words with `\|x_i\| ≤ 32768`, the programs return the plan's result |
| `kernel_sound` | on the encoded inputs of every input vector in `[-4, 4]`, each program's result is within `3/2000` of the exact value |
| `rust_eval`, `wgsl_eval`, `wgsl_noConstArith`, `firF32Rust_evalF32`, `firF32Wgsl_evalF32` | the Rust and WGSL ASTs of the checked lowerings return the program's value (from the lowering theorems of evidentc) |

## Negative controls

Decided by the kernel on concrete inputs (`FixedPoint.Controls`):

| Choice | What fails |
|---|---|
| one fractional bit fewer, `f = 12` | with nearest-even on `(4, −65530/16384, −65530/16384, −65530/16384, 65530/16384)` the error is about `1.583 · 10^-3`, with floor on `(−4, 65533/16384, 65533/16384, 65533/16384, −4)` about `1.585 · 10^-3`, both above `3/2000`; the derived plan meets the tolerance on both (`frac_fewer_misses`, `frac13_meets`) |
| one integer bit fewer in the input format (width 16, `Q2.13`) | the encoded input `4` is `32768`, outside the range; the checked run fails (`input_fewer_overflows`) |
| one integer bit fewer in the output format | the result of `(−4, 4, 4, 4, −4)`, `44004 · 2^-13 ≈ 5.37`, does not fit (`output_fewer_overflows`) |
| more fractional bits, `f = 15` | the sum of products of that input, `5767692288`, overflows the 32-bit accumulator; `accOk 15` is false (`acc_overflows_at_15`) |

So for the instance, the plan with `f = 12` misses the tolerance on one concrete input for each rounding. Whether some plan with `f ≤ 11`, or another computation with fewer fractional bits, meets it is not checked; the derivation is sufficient only.

**The tolerance.** `3/2000` was chosen to lie between the proven bound of `errorOk` at `f = 13` (about `1.36 · 10^-3` for nearest-even) and the error observed with `f = 12` on the control input (about `1.58 · 10^-3`), so that the control at `f = 12` exists. For other tolerances, `derive` may choose more fractional bits than needed, since its bound is not attained.

`vectors_cpu.rs` compares `fir_f32` with the model under bit equality up to NaN (`scripts/f32_results.rs`: the same bits, the sign of zero included, where neither result is a NaN, and a NaN for a NaN whatever its bits), because Rust does not fix the bits of a NaN result (`Evidentc/Target/Binary32.lean`, section NaN results), and prints how many results were NaN on both sides and how many of those had different bits. No expected result of `fir_f32` is a NaN, so the comparison is plain bit equality on these inputs. check.sh checks that a copy of the vectors with one expected result changed to a NaN fails with exactly one mismatch; the converse controls (a NaN for another NaN passes, a NaN changed to a value fails) need an expected NaN, which the vectors do not have, and are left to the self-test of `scripts/f32_results.rs`, which `vectors_cpu.rs` runs first.

check.sh adds seven mutants of the emitted Rust (a coefficient, the shift, the sign spread, the mask, the half, the parity term, an operator of `fir_f32`), each of which must fail the vectors, and the GPU run two mutants of the WGSL.

## Claims

The manifest (`lake exe generate manifest`) lists each claim with its status and evidence; the tested ones are verified against what check.sh and the GPU run observed (`tested-claims.txt`).

| Claim | Status |
|---|---|
| `format_interpretation`, `rounding_error`, `overflow_policies`, `add_sub_exact`, `mul_rescaled`, `rescale` | proven |
| `derived_format_sound`, `instance_plan`, `negative_controls`, `kernel_computes_plan` | proven |
| `rust_lowering_exact`, `wgsl_lowering_exact` | proven |
| `signed_bits_assumed_rust`, `signed_bits_assumed_wesl`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` | assumed |
| `rust_output_parses`, `wesl_output_validates`, `f32_literals_nearest`, `cpu_matches_vectors`, `cpu_mutants`, `comparison_measured` | tested (check.sh) |
| `cpu_gpu_agreement_rust`, `cpu_gpu_agreement_wesl` | tested (the committed record of `run-fixed-point.sh`) |
| `format_minimality`, `gpu_values_other_platforms`, `not_covered` | unknown |

## Assumptions on the platform

The proofs end at the Rust and WGSL ASTs of evidentc. That rustc and WGSL implement `u32` wrapping products and sums, `^`, `&` and `>>` by a literal as those ASTs do, that an `i32` is passed as its bits by `as` or `bitcast`, and that the printers print the ASTs, are assumptions (claims `rust_semantics_faithful`, `wgsl_semantics_faithful`, `signed_bits_assumed_rust`, `signed_bits_assumed_wesl`, `printers_faithful_rust`, `printers_faithful_wesl`). The fixed-point kernels use only operations that WGSL defines exactly on `u32`, so nothing about floating point is assumed for them. For `fir_f32` the Rust claim assumes IEEE 754 binary32 evaluated as written, up to the bits of NaN results (a NaN result is any NaN, with sign and payload unspecified; `Evidentc/Target/Binary32.lean`, section NaN results); nothing is assumed of WGSL `f32`.

## GPU

`experiments/gpu-conformance/run-fixed-point.sh` (run by hand, not in CI) runs `fir_floor` and `fir_nearest` on Mesa lavapipe through wgpu and compares every output word with the emitted Rust: on the 27776 vector inputs and 4194304 pseudo-random inputs in the domain (one in four a tie of the rounding), 0 mismatched words; the WGSL with the shift by 12, or without the parity term, mismatches in both sets. The record is `experiments/gpu-conformance/records/fixed-point.json`.

## Comparison with exact values and binary32

Measured by `vectors_cpu.rs` (claim `comparison_measured`), not proven. On 1048576 pseudo-random input vectors in `[-4, 4]` (rationals `a / d`, half with `d = 2^20`, half with `d = 10^6`), against the exact value computed in `i128` rational arithmetic (exact, as `experiments/exact-sum` computes exact sums; no separate high-precision reference realization is used; the exact reference is `i128` rationals):

| Kernel | Largest absolute error | Operations per call (`cost.json`) |
|---|---|---|
| `fir_floor` (`Q3.13`) | `5.790e-4` (tolerance `1.5e-3`, met on every input) | 6 `u32` products, 4 sums, 2 xor, 2 shifts |
| `fir_nearest` (`Q3.13`) | `5.411e-4` (met on every input) | 6 products, 7 sums, 2 xor, 2 and, 3 shifts |
| `fir_f32` (binary32) | `7.766e-7` | 5 `f32` products, 2 sums, 2 differences |

The binary32 inputs are the binary32 values nearest to the rationals; its error is measured in binary64 against the exact value converted to binary64. Binary32 is far more accurate here (24 significant bits against 13 fractional bits); the fixed-point kernels give a proven absolute bound, exact integer operations that WGSL defines on every implementation, and the same bits on the CPU and the GPU. The operation counts are static (`Evidentc.Cost`) and say nothing about speed; one of the six products only spreads the sign. Timings are not measured.

## Not proven

- That the derived format is the least that meets the tolerance (`format_minimality`), for the instance or in general; for the instance only the plan with `f = 12` is shown to miss it on one input, and `f ≤ 11` is not checked.
- Other expression classes: polynomials, matrix products, recursive (IIR) filters, division and square root.
- Generated code for the generic product with a 64-bit intermediate: `Format.mul` and `Format.rescale` are model functions with proofs; the kernel uses a 32-bit accumulator, which `derive_sound` shows sufficient for the instance.
- Unsigned or mixed-signedness kernels, and the `trunc` rounding in a kernel.
- Any error bound for `fir_f32`, and its values on a GPU.
- Inputs outside the range: the kernel then wraps and its result is not specified.
- The assumptions above on rustc, WGSL and the printers.

## Related work

Daisy (Darulova, Izycheva, Nasir, Ritter, Becker and Bastian, "Daisy — Framework for Analysis and Optimization of Numerical Programs", TACAS 2018) and its predecessor Rosa (Darulova and Kuncak, "Sound Compilation of Reals", POPL 2014) analyse the ranges and the roundoff errors of numerical programs, including fixed-point arithmetic, and generate fixed-point code. As their papers describe it, the fixed-point mode takes a word length, assigns integer bits from a range analysis and reports a sound bound on the roundoff error, for straight-line programs in general. This experiment covers one expression class only and goes from a tolerance to the fractional bits; its error bound and its soundness are Lean theorems rather than the output of an analyser, and the kernel's IR programs and their Rust and WGSL ASTs are proven to compute the model. Daisy was not run, and none of its results are used or claimed here.

## Searched before writing

Lean core v4.19.0 for a rounded integer quotient (`Int.ediv`, `Int.tdiv`, `Int.bmod` exist; no round-to-nearest-even quotient), for a rational type with order lemmas (none in core; `Std.Internal.Rat` is internal and has no lemmas), and for fixed-point formats (none). The BitVec lemmas used are core's (`toInt_ofInt`, `toInt_sshiftRight`, `ofInt_add`, `ofInt_mul`, `sshiftRight_eq_of_msb_true`). `Nat.log2` is defined by well-founded recursion, which the kernel does not evaluate, so `bitsFor` is written by structural recursion.

## Running

```
bash experiments/fixed-point/check.sh
bash experiments/gpu-conformance/run-fixed-point.sh   # by hand, after check.sh; needs lavapipe
```

`check.sh` builds evident-std, evidentc and this package (Lean core only, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms, generates `out/` (Rust, WESL, vectors, manifest, cost), checks the emitted files with rustc and naga, runs `vectors_cpu.rs` and the mutants, and verifies the tested claims. It needs the rustc pinned in CI (`RUSTUP_TOOLCHAIN=1.97.1`) and naga-cli 30.0.2.
