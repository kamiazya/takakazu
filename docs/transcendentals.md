# Square root, transcendental functions and `f64` in the IR

The `f32` IR of evidentc (`Evidentc/Ir.lean`) gives every operation one meaning: IEEE 754 binary32 with round-to-nearest-even, on bit patterns (`Evidentc.Binary32.rne`). The conversion to `u32` and the bit cast have no value on the inputs where the targets disagree; the other operations, `trunc` and the arithmetic included, have a value everywhere, and the freedoms WGSL keeps for them (rounding direction, the sign of a zero, subnormals, infinities and NaN) are listed in the semantics scope of `Evidentc/Target/Wgsl.lean`. Rust and WGSL promise different things for the functions that numerical models need beyond `+`, `-`, `*` and `/`. This document records, for each function, what each target promises, and decides how the IR provides it:

- **(a) platform function:** lower to the target's own function, and state the accuracy the target promises as an assumed claim;
- **(b) approximation as IR:** emit a polynomial or rational approximation built from the IR's own operations, with a proven error bound;
- **(c) leave out:** the IR does not provide the function.

## Sources

Both were read for this document, and the descriptions below are paraphrases, not quotations.

- **WGSL:** W3C Candidate Recommendation Draft of 28 November 2026, <https://www.w3.org/TR/2026/CRD-WGSL-20261128/>. Sections used: § 6.2.1 Abstract Numeric Types, § 6.2.4 Floating Point Types, § 8.10 Bit Expressions, § 14.4.4 Internal Layout of Values, § 15.7.2 Differences from IEEE-754, § 15.7.3 Floating Point Rounding and Overflow, § 15.7.4 Floating Point Accuracy and § 15.7.4.1 Accuracy of Concrete Floating Point Expressions (the accuracy table), § 15.7.5 Reassociation and Fusion, § 15.7.6 Floating Point Conversion, § 15.7.7 Domains of Floating Point Expressions and Built-in Functions, the value constructor § 17.1.2.16 `u32`, the bit reinterpretation § 17.2.1 `bitcast`, and the built-in functions § 17.5.4 `asin`, § 17.5.11 `cos`, § 17.5.23 `exp`, § 17.5.32 `fma`, § 17.5.36 `inverseSqrt`, § 17.5.46 `pow`, § 17.5.52 `round`, § 17.5.55 `sin`, § 17.5.58 `sqrt` and § 17.5.63 `trunc`.
- **Rust:** the documentation of the primitive types `f32` and `f64` in the standard library of Rust 1.97.1, <https://doc.rust-lang.org/1.97.1/std/primitive.f32.html> and <https://doc.rust-lang.org/1.97.1/std/primitive.f64.html>: for each method, the section *Precision* or *Unspecified precision*, and the methods `trunc`, `round`, `round_ties_even` and `from_bits`; and the Rust reference of Rust 1.97.1, Operator expressions, Numeric cast (`expr.as.numeric.float-as-int`), <https://doc.rust-lang.org/1.97.1/reference/expressions/operator-expr.html>.

## What the targets promise

In WGSL, "ULP" is the distance between the two finite `f32` values around the exact result (§ 15.7.4); for a normal result `t` it is at most `2^-23·|t|`. "Correctly rounded" in WGSL means the exact result rounded up *or* down, with no rounding mode fixed (§ 15.7.2, § 15.7.4). WGSL also lets an implementation flush subnormal inputs and outputs to zero, ignore the sign of zero, give an indeterminate value when a run-time result overflows or is infinite or NaN (§ 15.7.2, § 15.7.3), and fuse or reassociate operations (§ 15.7.5). Where an accuracy is given only on an input interval, it is undefined outside it (§ 15.7.4).

In Rust, every function below except `sqrt` carries the same note: its precision is not deterministic; it may change with the platform and the Rust version, and may even differ between two calls in one run. For some functions (for example `asin`) the documentation names the C library's function that it calls today, `asinf`, and says that this may change; for `exp`, `sin` and `cos` it names none.

| Function | Rust (`f32`, `f64`) | WGSL `f32` (§ 15.7.4.1 unless noted) |
|---|---|---|
| `sqrt(x)` | The infinite-precision result, rounded: IEEE 754 squareRoot, and the documentation guarantees that this will not change. A negative input other than `-0` gives NaN; `sqrt(-0) = -0`. | No accuracy of its own: as accurate as the expression `1.0 / inverseSqrt(x)`, where `inverseSqrt` is within 2 ULP and the division within 2.5 ULP for a divisor in `[2^-126, 2^126]`. Domain `[0, +∞]` (§ 17.5.58). At `x = 0` that expression divides by an infinite `inverseSqrt(0)`, which the finite math assumption lets an implementation assume away, so the result at zero, and at subnormal inputs (which may be flushed), is not pinned down. |
| `exp(x)` | Unspecified (non-deterministic). | Within `3 + 2·|x|` ULP. |
| `pow(x, y)` | `powf`: unspecified. `powi` (integer `y`): unspecified too. | As accurate as `exp2(y * log2(x))`, where `exp2` is within `3 + 2·|x|` ULP, and `log2` within an absolute error of `2^-21` on `[0.5, 2]` and 3 ULP elsewhere. Domain: every pair except `x < 0`, `x = 1` with an infinite `y`, and an infinite `x` with `y = 0` (§ 17.5.46). |
| `sin(x)` | Unspecified. | Absolute error at most `2^-11` for `x` in `[-π, π]`; undefined outside. |
| `cos(x)` | Unspecified. | Absolute error at most `2^-11` for `x` in `[-π, π]`; undefined outside. |
| `asin(x)` | Unspecified (today the C library's `asinf`). | The worse of an absolute error of `6.81·10^-5` and the accuracy of `atan2(x, sqrt(1.0 - x * x))`, where `atan2` is within 4096 ULP. Domain `[-1, 1]` (§ 17.5.4). |
| `f64` | A type, IEEE 754 binary64; its arithmetic is documented like `f32`'s, and its functions carry the same notes as above. | No such type. The floating point types are `f32` and the optional `f16` (§ 6.2.4). `AbstractFloat`, which is binary64, exists only for expressions evaluated before the shader runs and cannot be written in a program (§ 6.2.1). |

## Principles

1. **One meaning in the IR.** Each IR operation has one definition in the finite binary32 model, and every theorem about a program is about that definition. A target that computes something else is described by an assumed claim that says where it differs, never by changing the IR's meaning per target.
2. **A platform function needs a stated accuracy.** A lowering to a target's function is admitted only when the target's specification states what the function computes. The claim that a compiler or driver meets the specification is assumed, with the section cited. A function whose specification promises nothing cannot be lowered this way: the claim would rest on behaviour the documentation disclaims, and could not support a requirement such as a bounded error or the same bits on every run.
3. **The stricter promise defines the IR.** When the targets promise different accuracies, the IR's semantics is the stricter one, and the lowering to the looser target states its accuracy in the scope of its assumed semantics claim. A tolerance between CPU and GPU results is then derived from that stated accuracy and the IR's error bound.
4. **Prefer what can be proven.** If the targets give nothing to rely on, the function is built from the IR's own operations, whose rounding is defined, so that its error bound is a theorem and the CPU result is the same on every run.

## Decisions

### `sqrt`: (a), lower to the platform function

- **Why (a):** Rust promises IEEE 754 squareRoot, correctly rounded, which is exactly what the IR means. WGSL promises an accuracy, inherited from `1.0 / inverseSqrt(x)`. Both targets therefore state what they compute. A polynomial (b) would be slower than the hardware instruction, less accurate than Rust's, and would not give Rust's bits.
- **Semantics:** the IR's square root (`Evidentc.Ir.FExpr.sqrt`) means `Evidentc.Binary32.sqrt`: a NaN for a NaN or a negative input, `x` itself for `±0` and `+∞`, and otherwise `√x` rounded to nearest, ties to even. It is defined in Lean core with an integer square root that the kernel can evaluate (`Evidentc.Binary32.natSqrt`, `natSqrt_spec`). The error bound is proven: for every finite `x > 0`, the result is `√x·(1+δ)` with `|δ| ≤ 2^-24` (`Binary32Real.sqrt_rel`, with mathlib, in `experiments/binary32-real`). That its bits are those of IEEE 754 squareRoot is tested, not proven, against the build machine's `sqrtf` and against Rust's `f32::sqrt`.
- **Lowering:** to `e.sqrt()` in Rust and `sqrt(e)` in WGSL, proven to denote `ops.sqrt` of the lowered operand for every binary32 interface (`Evidentc.Ir.FExpr.toRust_evalF32`, `Evidentc.Ir.FExpr.toWgsl_evalF32`). That Rust's `f32::sqrt` is `Evidentc.Binary32.sqrt` is assumed from its documentation. WGSL's accuracy is stated as an assumption in the scope of the WGSL semantics claim, not as a theorem.
- **Check:** the operand of a square root must read a variable (`Evidentc.Ir.FExpr.checked`). In WGSL `sqrt` of a literal is a const-expression, evaluated before the shader runs; in Rust a method call on a float literal of unknown type does not compile.
- **Example:** `experiments/vector-length`, the length `√(x² + y²)`, with a proven bound of `(2u + u²)` relative on `2^-62 ≤ |x|, |y| ≤ 2^62` and a GPU tolerance derived by hand from the WGSL accuracy table.

### Operations for argument reduction: truncation, conversion to `u32`, bit cast

A reduction needs an integer near a real number, that integer as an `f32` value, and a power of two built from it. The IR has three operations for this, The conversion and the bit cast are defined in the binary32 model only where both targets compute the model's value, so that a program that uses one outside that domain has no value, rather than a value that holds on one target only; `trunc` has a value everywhere, with WGSL's freedoms at infinities, NaN, zeros and subnormals as for the arithmetic.

| Operation | IR and model | Rust | WGSL |
|---|---|---|---|
| Integer part, toward zero | `FExpr.trunc`; `Binary32.trunc`: `x` for `±∞`, a NaN for a NaN, otherwise `⌊|x|⌋` with the sign of `x` (IEEE 754 roundToIntegralTowardZero). Exact: no rounding. | `e.trunc()`: the integer part, truncated toward zero; *this function always returns the precise result*. | `trunc(e)` (§ 17.5.63): the nearest whole number whose magnitude is at most that of `e`; correctly rounded (§ 15.7.4.1), so exact for a finite normal `e`; for `±∞` or a NaN the result may be an indeterminate value, the sign of a zero may be ignored, and a subnormal may be flushed to zero (§ 15.7.2). |
| Conversion to `u32` | `FWord.ofF32`; `Binary32.toU32`: `⌊x⌋` for a finite `0 ≤ x < 2^32` (`-0` included), `0` for a finite `x < 0`, **no value** for a NaN, an infinity or `x ≥ 2^32`. | `x as u32` rounds toward zero, gives `0` for a NaN, and saturates: `x ≥ 2^32`, `+∞` included, gives `4294967295`, and `x < 0` gives `0` (reference, Numeric cast). | `u32(x)` rounds toward zero (§ 17.1.2.16); a NaN gives an indeterminate value; a value out of range gives the value nearest to its truncation that is also an `f32` value, so `x ≥ 2^32` gives `4294967040` (§ 15.7.6); under the Finite Math Assumption an infinity may be assumed away (§ 15.7.2). |
| Bit cast `u32` to `f32` | `FExpr.ofBits` of a word `w`; `Binary32.ofBits`: `w` when it is the pattern of a normal number, **no value** otherwise. A word is the conversion of an `f32` variable, shifted left by constants below 32. | `f32::from_bits(w)`: identical to `transmute::<u32, f32>`, with a caveat on the signalling bit of a NaN only. | `bitcast<f32>(w)` (§ 17.2.1) reinterprets the bits of `w` (an `f32` is binary32, § 14.4.4); its result may be flushed to zero when subnormal (§ 15.7.2), and an infinity or a NaN may be an indeterminate value (§ 15.7.2). |

- **Rounding of the conversion:** toward zero, which is what both conversions do. Rounding to nearest is written `trunc(t)` or `u32(t)` of `t = y + 1/2` (or of `y` plus a larger half-integer, so that `t` is positive). The IR does not take `round`: Rust's `f32::round` rounds a tie away from zero, while WGSL's `round` (§ 17.5.52) rounds a tie to even, which is Rust's `round_ties_even`; one IR operation would need two lowerings with different names. The conversion to `i32` is not added, since an exponent bias makes the reduction's integer positive.
- **Domains:** the conversion has a value on the finite values below `2^32`, where Rust's and WGSL's results coincide; from `2^32` up Rust gives `4294967295` and WGSL `4294967040`, and at a NaN Rust gives `0` and WGSL an indeterminate value. The bit cast has a value on normal patterns, where neither flushing nor the finite math assumption applies. Where the targets differ, the IR's program has no value (`none`), and the Rust and WGSL AST semantics give none either, so the lowering theorems (`Evidentc.Ir.FWord.toRust_evalWord`, `Evidentc.Ir.FWord.toWgsl_evalWord`, and through them `Evidentc.Ir.F32Program.toRust_evalF32` and `Evidentc.Ir.F32Program.toWgsl_evalF32`) state equality over every binary32 interface. A model that uses these operations proves that its arguments stay in the domain, as the bound of `exp` below does.
- **Checks:** the operand of `trunc` reads a variable (a method call on a float literal is rejected by rustc, and `trunc` of a literal is a WGSL const-expression); a shift amount is below 32 (`FWord.checked`; rustc's `arithmetic_overflow` lint and WGSL § 8.10 reject larger constant amounts).
- **Tested, not proven:** that the model's `trunc` and `toU32` have the bits of the build machine's `floorf`, `ceilf` and float to `u32` conversion (`#guard` tests of `Evidentc/Target/Binary32.lean`), and of Rust's `f32::trunc` and `as u32` (`experiments/exp-f32`).
- **Cost kinds:** `f32.trunc`, `f32_to_u32` and `u32_bits_to_f32` (`Evidentc/Target/Cost.lean`).

### `exp`: (b), an approximation as IR

- **Why not (a):** Rust promises nothing, so the CPU side would rest on an unstated accuracy and need not give the same bits twice. WGSL's `3 + 2·|x|` ULP grows with `|x|`, to about 180 ULP at the largest finite results.
- **Why (b):** a range reduction `x = k·ln 2 + r`, a polynomial in `r` and a scaling by `2^k` are ordinary operations, so the error has a proven bound and the CPU result has fixed bits.
- **Program:** `Evidentc.Ir.Exp.program`, on `|x| ≤ 87`: `t = x·log₂e + 127.5`, `k = trunc(t) - 127`, `r = (x - k·ln2Hi) - k·ln2Lo` with `ln2Hi = 22713/2^15` (so that `k·ln2Hi` is exact for `|k| ≤ 126`, a Cody–Waite split), the Taylor polynomial of degree 7 of `e^r` in Horner's form, and `p · bitcast<f32>(u32(t) << 23)`, which scales by `2^k`. The interval keeps `k + 127` between `1` and `253`, so `2^k` and `e^x` are normal numbers.
- **Bound:** for every finite `x` with `|x| ≤ 87`, the program returns a finite `z` with `|z - e^x| ≤ 6·u·e^x`, `u = 2^-24`, against mathlib's `Real.exp` (`Binary32Real.exp_f32_error`, in `experiments/binary32-real`). The proof covers the reduction (the exactness of `trunc(t) - 127` and of `k·ln2Hi` for each of the 253 values of `k`, decided by the kernel), the rounding of the remaining operations, the Taylor remainder (`Real.exp_bound`) and the rounding of the coefficients; no part of it is assumed.
- **On the GPU:** WGSL may round each operation up or down and may reassociate `(x - k·ln2Hi) - k·ln2Lo` (§ 15.7.5), which would lose the exactness of the reduction; a tolerance of `17·u` against the CPU result is derived by hand, without that reassociation, and is not a theorem (`experiments/exp-f32`).

### `pow` with a real exponent: (c) as a primitive

- **Why (c):** Rust promises nothing. WGSL defines `pow` as `exp2(y * log2(x))`, whose error grows with `|y·log2(x)|` and is undefined for `x < 0`. A primitive `pow` would hide that composition.
- **Instead:** a model writes `exp(y·ln x)` once `exp` and `log` exist as approximations (b), so that each rounding is visible in the IR and in the bound. Powers by a constant natural number stay as the fixed product tree they are today (`Evidentc.Ir.FExpr.pow`).

### `sin` and `cos`: (b), an approximation as IR

- **Why not (a):** Rust promises nothing. WGSL promises only an absolute error of `2^-11` (about `4.9·10^-4`), only on `[-π, π]`. Near a zero of the function that is no relative bound at all, and outside `[-π, π]` there is no bound.
- **Why (b):** a polynomial on a domain the model states, such as `[-π, π]` or a smaller one, has a proven bound from the accuracy of `+` and `*`, on both targets.
- **Needs:** a reduction of a wider argument by multiples of `π/2`, with the truncation and conversion above, and the choice of a quadrant, which a word with a mask and an `f32` `select` would express; the IR has neither yet. Without them, only models whose inputs stay in the polynomial's domain can use it.

### `asin`: (b), an approximation as IR

- **Why not (a):** Rust promises nothing, and WGSL allows an absolute error of `6.81·10^-5`, or more where `atan2`'s 4096 ULP dominate.
- **Why (b):** a polynomial on `|x| ≤ 1/2`, with `asin(x) = π/2 − 2·asin(√((1 − |x|)/2))` near `|x| = 1`, has a proven bound. That reduction needs `sqrt`, which is why `sqrt` comes first.

### `f64`: not in the IR

- **The question:** WGSL has no `f64` at run time (§ 6.2.4), and `AbstractFloat` is binary64 only for expressions evaluated before the shader runs (§ 6.2.1). An `f64` type in the shared IR would have no WGSL lowering. Emulating it would be possible, for example with pairs of `f32` values whose sum is the value. But the error-free transformations behind such pairs depend on the exact order of operations: an implementation may reassociate (§ 15.7.5), which can turn `(a + b) - a` into `b` and destroy TwoSum and any compensated form, whatever the rounding. Some of these transformations also assume round-to-nearest (TwoSum does; Fast2Sum survives directed rounding), while WGSL rounds `+` and `*` up or down and its `fma` may be two roundings (§ 17.5.32). Whether a bound survives that is a research question.
- **Decision:** `f64` is not part of the IR that both targets lower. A model whose intermediate values exceed `f32`'s range or precision is reformulated, for example rescaled into units where the values fit, or computed in a compensated form whose error under WGSL's rounding and reassociation is proven. A Rust-only `f64` path would be a separate IR with a binary64 model of its own, not an extension of this one, and is not planned here.
