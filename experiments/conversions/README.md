# conversions

Conversions between numeric types, with what each one keeps stated and proven: widening and narrowing between fixed-width integers, integers to and from `f32` (IEEE 754 binary32), a fixed-point format to and from both, and the bitcasts between `f32` and `u32`. Each type can have sound semantics on its own and a conversion between two of them still loses information; which information, and on which inputs, depends on the conversion and on the target.

The Lean package `Conversions` depends on Lean core, the shared evidentc library (its binary32 model `Evidentc.Binary32`) and `experiments/overflow-policy` (its policies of `u32` and `i32`), not on mathlib: every statement is in `ℕ` and `ℤ`, a binary32 value read as its signed number of units of `2^-149` (`Evidentc.Binary32.signedUnits`).

## Four kinds of conversion

`Conversions/Kinds.lean` defines four kinds, each a predicate on a function and readings of its inputs and results into `ℕ` or `ℤ`:

| Kind | Predicate | Promise | Examples here |
|---|---|---|---|
| exact | `IsExact` | the result has the value of the input, on every input | zero and sign extension; `i16` and Q7.8 to Q15.16 |
| rounded | `IsRounded` | on a stated domain, the result is within a stated error | integer to `f32`; `f32` to integer (toward zero); Q15.16 to `f32` and back |
| checked | `IsChecked` | `some (g x)` on a stated domain, `none` outside it, for a total exact or rounded `g` | `try_from`; `f32` to `i32` with `none` for NaN, infinities and out of range |
| bitcast | `IsBitcast` | the bits are kept and there is a two-sided inverse; no value is promised | `f32::to_bits`, `bitcast<u32>`; `u32` and `i32` of the same word |

Saturating and wrapping are not kinds: they are policies, total replacements of a value that does not fit, as in `experiments/overflow-policy` (whose definitions the integer policies here equal at 32 bits, `uNarrow_policies_32`, `sNarrow_policies_32`).

## Theorems

**Integers** (`Conversions/Integer.lean`). Zero extension is exact on unsigned integers and sign extension on signed ones, for every pair of widths (`zeroExtend_exact`, `signExtend_exact`; `u8`, `u16` to `u32` and `i8`, `i16` to `i32` in `widening_exact`). Narrowing to `k` bits has three policies on the exact value: wrapping (`a mod 2^k`, `Int.bmod` for signed), saturating (clamped) and checked (`none` outside the range). On words, keeping the low `k` bits is wrapping, the checked function is the checked form of `setWidth k` and fails exactly from `2^k` up, and for `i32` to `i16` exactly outside `[-2^15, 2^15 - 1]` (`uNarrowChecked_spec`, `i32ToI16Checked_spec`). All three give the value wherever it is in range (`uNarrow_agree`, `sNarrow_agree`).

**Integers to `f32`** (`Conversions/Round.lean`, `Conversions/ToFloat.lean`). For `2^23 ≤ p < 2^276` units, `roundMag p 1` of the shared library (round to nearest, ties to even) is the bits `s · 2^23 + m` of the value `m · 2^s`, `s = log2 p - 23`, `2^23 ≤ m ≤ 2^24`, within half of `2^s` of `p`, and equal to `p` exactly when `2^s` divides `p` (`roundMag_one`, with the decoding `units_ofNat_mag`). From it, for every nonzero `u32` and `i32` `n` (`ofU32_spec`, `ofI32_spec`):

- the result is finite, has the sign of `n`, and is within half a unit in the last place (`2^(log2 |n| - 24)`) and within the relative error `2^-24` of `n` (`ofU32_rounded`, `ofI32_rounded`);
- it is exact exactly when the significant bits of `|n|` fit in 24 bits: `|n| = m · 2^e` with `m < 2^24` (`FitsIn24`, `fitsIn24_iff`, `ofU32_exact_iff`). Every `|n| ≤ 2^24` does (`fitsIn24_of_le`); `2^24 + 1` does not (`fitsIn24_boundary`). Exact for `|n| ≤ 2^24` alone would be weaker: `2^31` is exact too.

WGSL lets an inexact conversion take either neighbour, and different instances may choose differently (§ 15.7.6). `wgslOfU32 up` takes the neighbour chosen by an arbitrary function `up`; for every `up` the result is strictly within one unit in the last place, and exact on the same integers (`wgslOfU32_spec`); Rust's round to nearest, ties to even, is one of the choices (`ofU32_eq_wgsl`).

**`f32` to integers** (`Conversions/FloatInt.lean`). Truncation toward zero (`truncScaled`, `truncInt`) satisfies `|t| · 2^e ≤ |x| < (|t| + 1) · 2^e` with the sign of `x`, so it is rounded within one unit (`truncScaled_spec`, `truncScaled_rounded`). The checked conversions to `i32` and `u32` are `none` exactly on a NaN, an infinity, or a truncation out of range (`toI32Checked_none_iff`, `toU32Checked_none_iff`). The models of Rust's `as` (`rustAsI32`, `rustAsU32`) and of WGSL's `i32(x)`, `u32(x)` (`wgslToI32`, `wgslToU32`) both give the truncation wherever the checked conversion succeeds, because every `f32` below `2^31` truncates to at most `2^31 - 128` (`units_div_le`, `rust_wgsl_agree_i32`, `rust_wgsl_agree_u32`); above the range Rust gives `2^31 - 1` and WGSL `2^31 - 128` (`rust_wgsl_above_i32`; `2^32 - 1` and `2^32 - 256` for `u32`). The shared library's `Evidentc.Binary32.toU32`, the IR's conversion, agrees with both wherever it has a value (`toU32_agrees`).

**Bitcasts** (`Conversions/Bitcast.lean`). The model carries an `f32` as its bits, so the bitcasts to and from `u32` keep every pattern and are inverse to each other by definition (`f32_bitcast`); what that means for a target is an assumption (below). A bitcast keeps no value: the word `1` is `1` as `u32` and `2^-149` as `f32` (`bitcast_not_value`), `+0` and `-0` are equal values with different bits, and a NaN has equal bits and is not equal to itself (`feq_not_bits`). The `u32`–`i32` bitcast keeps the value exactly below `2^31` (`u32_i32_bitcast_value`).

**Fixed point** (`Conversions/Fixed.lean`). Q15.16 is an `i32` word `r` of value `r / 2^16`, defined here for the conversions only. The names follow `experiments/fixed-point`, which does not count the sign bit: Q15.16 is its `FixedPoint.Format` signed, of width 32 with 16 fractional bits, and Q7.8 the one of width 16 with 8. That experiment proves arithmetic and rescaling between fixed-point formats on `Int` (`FixedPoint.rescale`, `rescale_widen`), but has no conversion to or from binary32, and importing it would add a second Lake path dependency on another experiment; so this file does not reuse it, and no theorem relates the conversions here to `FixedPoint.rescale`. `i16` and Q7.8 to Q15.16 are exact (`fixOfI16_exact`, `fixOfQ7_8_exact`); `r >> 16` is the floor, within one unit, in the range of `i16` (`fixFloor_spec`); Q15.16 to `f32` is within `2^-24` relative and exact exactly when `|r|` fits in 24 bits (`fixToF32_spec`); `f32` to Q15.16 truncates `x · 2^16`, within `2^-16`, with a checked form (`f32ToFix_rounded`, `f32ToFixChecked_isChecked`). A Q15.16 number or an `i32` whose magnitude fits in 24 bits survives the round trip through `f32` (`fix_roundtrip`, `i32_roundtrip`).

**Boundary values** (`Conversions/Examples.lean`, every statement decided by the kernel with `decide +kernel`):

| Input | Conversion | Result |
|---|---|---|
| `2^24 + 1` | `u32` to `f32` | `2^24` (a tie, to the even significand); `2^24 + 3` gives `2^24 + 4` |
| `u32::MAX`, `2^32 - 128` | `u32` to `f32` | `2^32`, which is not a `u32` |
| `2^31 - 1`, `-2^31` | `i32` to `f32` | `2^31` (not an `i32`); `-2^31` exactly |
| `2^31` | `f32` to `i32` | Rust `2^31 - 1`, WGSL `2^31 - 128`, checked none |
| `-2^31`, `-2^31 - 256` | `f32` to `i32` | `-2^31` in all three; `-2^31`, `-2^31`, none |
| `2^32` | `f32` to `u32` | Rust `u32::MAX`, WGSL `2^32 - 256`, checked none |
| `-1.0`, `-0.5` | `f32` to `u32` | `0`, `0`, none; `0` in all three |
| `-0`, `±2^-149`, `-0.99999994` | `f32` to `i32` | `0` in all three |
| NaN (`7FC00000`, `7F800001`, `FFFFFFFF`) | `f32` to `i32` | Rust `0`; WGSL and checked no value |
| `+∞`, `-∞` | `f32` to `i32` | Rust `2^31 - 1`, `-2^31`; WGSL model and checked no value |
| the six examples of WGSL § 15.7.6 | WGSL model | the values the specification states (`wgsl_spec_examples`) |
| NaN payloads, `-0`, subnormals | bitcast and back | the same bits |

**Negative controls** (also kernel-decided): keeping 16 bits of a `u32` is not exact, and zero extension of the `i16` `-1` gives `65535` (`narrowing_not_exact`, `zeroExtend_i16_wrong`); rounding toward zero and ties to even both give `2^24` for `2^24 + 1`, so that input alone does not tell them apart, while ties away from zero gives `2^24 + 2` there and toward zero gives `2^24 + 2` for `2^24 + 3` where ties to even gives `2^24 + 4` (`rounding_modes_differ`); saturating is not wrapping at a boundary (`70000` to `u16` is `65535` and `4464`; `f32` `2^31` to `i32` is `2^31 - 1` and, wrapped, `-2^31`) (`saturating_not_wrapping`); Rust's `as` is not WGSL's conversion (`rust_not_wgsl`); floor is not truncation (`floor_not_trunc`); a bitcast is not a numeric conversion (`bitcast_not_convert`).

## Targets

What is proven is about the definitions above. Which definitions a target computes is proven nowhere; it is assumed from the documents below, and tested where a run is recorded.

| Conversion | Rust (`as`, `try_from`, `to_bits`) | WGSL | IEEE 754-2019 | Here |
|---|---|---|---|---|
| integer widening | zero or sign extension | no 8- or 16-bit integer types: a narrow value held in a `u32` is masked (`& 0xFFFFu`), and sign-extended with the signed `extractBits` (§ 17.5.25) | — | proven exact; Rust tested on the vectors; WGSL `extractBits` tested on lavapipe |
| integer narrowing | `as` wraps; `try_from` checked; saturation by `min`/`clamp` | `& mask`, `min`, `clamp` on `u32`/`i32` | — | proven per policy; Rust tested |
| `u32`, `i32` to `f32` | round to nearest, ties to even | either neighbour, chosen per instance (§ 15.7.6); `0` gives `+0` | convertFromInt (§ 5.4.1) under the rounding direction | proven: ties to even within half an ulp, every choice within one ulp, exact iff fits in 24 bits; Rust tested; lavapipe observed ties to even |
| `f32` to `i32`, `u32`, in range | truncation | truncation | convertToIntegerTowardZero (§ 5.8) | proven equal in all three models |
| `f32` to integer, out of range | saturates to `MIN`/`MAX` | clamps to `2^31 - 128` / `2^32 - 256`, `-2^31` / `0` (§ 15.7.6) | invalid operation (§ 7.2); value left to the language | models proven to differ; Rust tested; lavapipe observed the WGSL clamp |
| `f32` to integer, NaN | `0` | indeterminate (§ 15.7.6) | invalid operation | Rust tested; lavapipe observed `-2^31` to `i32` and `0` to `u32` |
| `f32` to integer, infinity | saturates | indeterminate under the Finite Math Assumption (§ 15.7.2) | invalid operation | Rust tested; lavapipe observed the clamp of a finite value |
| `f32` to and from `u32` bits | `to_bits`, `from_bits` (a transmutation) | `bitcast` (§ 17.2.1); a subnormal may be flushed and a NaN or infinity indeterminate (§ 15.7.2) | — (the encoding of § 3.4) | holds by definition in the model; Rust tested on NaN payloads and subnormals; lavapipe observed every bit kept |

The WGSL statements are about a model of the text of the WGSL specification (W3C Candidate Recommendation Draft, 28 November 2026), not of an implementation; `wgsl_spec_examples` only checks the model against the specification's own examples. The lavapipe observations are of one driver version on the recorded inputs (`experiments/gpu-conformance/run-conversions.sh`, `records/conversions.json`); another driver may give other values wherever WGSL leaves them open.

## The Rust prototype and the GPU run

`prototype/conversions.rs` writes every conversion with Rust's own operators (`as`, `TryFrom`, `clamp`, `>>`, `f32::to_bits` and `from_bits`), by hand. `vectors_cpu.rs` compares it with `lake exe generate vectors`: 28 functions on 3145 input words (73 boundary words and 3072 pseudo-random ones). Since the vectors are computed from the Lean definitions, this tests the assumption that those definitions are what Rust computes. Nine mutated copies must each fail (a cast through `i64`, an off-by-one bound, zero extension of a signed value, saturation by masking, rounding toward zero, the WGSL clamp at `2^31 - 1`, `/` for `>>`, a bitcast through `+ 0.0`, and `i32` to `f32` through `u32`).

`prototype/conversions.wgsl` writes six of them with WGSL's built-ins; `experiments/gpu-conformance/run-conversions.sh` runs it on lavapipe by hand (not in CI) and records the result, which `check.sh` verifies against the claims. `check.sh` validates the WGSL with naga.

## Claims

| Claim | Status | Evidence |
|---|---|---|
| `kinds_defined` | proven | `IsChecked.none_iff`, `IsExact.isRounded` |
| `integer_widening_exact` | proven | `zeroExtend_exact`, `signExtend_exact`, `widening_exact` |
| `integer_narrowing_policies` | proven | `uNarrow_agree`, `sNarrow_agree`, the word lemmas |
| `int_to_f32_rounded` | proven | `ofU32_spec`, `ofI32_spec`, `ofU32_rounded`, `ofI32_rounded`, `ofU32_exact_iff`, from `roundMag_one` |
| `fits_in_24` | proven | `fitsIn24_iff`, `fitsIn24_of_le`, `fitsIn24_boundary` |
| `wgsl_int_to_f32_any_neighbour` | proven | `wgslOfU32_spec`, `magDir_spec`, `ofU32_eq_wgsl` (about a model of the specification) |
| `f32_to_int_truncation` | proven | `truncScaled_spec`, `toI32Checked_none_iff`, `toU32Checked_none_iff` |
| `f32_to_int_targets` | proven | `rust_wgsl_agree_i32`, `rust_wgsl_above_i32`, the `u32` versions, `toU32_agrees` |
| `bitcast` | proven | `f32_bitcast` (by definition), `bitcast_not_value`, `feq_not_bits`, `u32_i32_bitcast_value` |
| `fixed_point` | proven | `fixOfI16_exact`, `fixFloor_spec`, `fixToF32_spec`, `f32ToFix_rounded`, `fix_roundtrip`, `i32_roundtrip` |
| `boundary_values` | proven | the kernel-decided tables of `Conversions.Examples` |
| `wgsl_model_matches_spec_examples` | proven | `wgsl_spec_examples` |
| `negative_controls` | proven | the controls above |
| `rust_as_semantics` | assumed | the Rust reference, Numeric cast; the documentation of `TryFrom`, `clamp`, `>>`, `to_bits`, `from_bits` |
| `wgsl_conversion_semantics` | assumed | WGSL § 15.7.2, § 15.7.6, § 17.1.2.4, § 17.1.2.5, § 17.1.2.16, § 17.2.1 |
| `ieee_convert_to_integer` | assumed | IEEE 754-2019 § 5.4.1, § 5.8, § 7.2 |
| `bitcast_bits` | assumed | Rust `from_bits`; WGSL § 17.2.1, § 15.7.2 |
| `reference_vectors` | tested | the compiled Lean definitions on the input words |
| `prototype_matches_vectors` | tested | the Rust prototype on every vector line |
| `prototype_mutants` | tested | nine mutated prototypes each fail |
| `gpu_conversions_lavapipe` | tested | `run-conversions.sh` on lavapipe, recorded |
| `gpu_out_of_range_lavapipe` | tested | the same run: the values where WGSL leaves them open, recorded |
| `prototype_proven` | unknown | no theorem is about the Rust or WGSL code |
| `not_covered` | unknown | see below |

Each tested claim states its counts and versions, and `check.sh` verifies them against what it observed and against the committed record of the GPU run (`tested-claims.txt`).

## Not proven

- **The targets.** That rustc's `as` and a WGSL implementation compute the modelled conversions is assumed, and tested on finitely many inputs (Rust on x86_64, one lavapipe driver). No theorem is about the Rust or WGSL prototypes.
- **Other types and formats.** `f16`, `f64`, `u64` and `i64`, fixed-point formats other than Q15.16 and Q7.8 here (rescaling between any two formats and fixed-point arithmetic are in `experiments/fixed-point`, which this experiment does not import; no theorem connects the two).
- **Other rounding.** Integer to `f32` under directed rounding is modelled only as the choices of `magDir` (proven within one ulp, not per direction); `f32` to integer other than toward zero; the inexact flag of IEEE 754's convertToIntegerExact.
- **The IR.** The evidentc IR has only `u32` to `f32` and `f32` to `u32`; it is not extended, and `toU32_agrees` only relates the latter to the models here.

## Running

```sh
bash experiments/conversions/check.sh
bash experiments/gpu-conformance/run-conversions.sh   # by hand: needs lavapipe, after check.sh
```

`check.sh` needs Lean (elan; the toolchain in `lean-toolchain`), Python 3, rustc 1.97.1 (for example `RUSTUP_TOOLCHAIN=1.97.1`, the version the tested claims name) and naga-cli 30.0.2. It builds evident-std, the shared library and this package (every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), checks the axioms (`propext`, `Classical.choice` and `Quot.sound` only; no `native_decide`), generates the vectors and the manifest, checks the prototype and its mutants, validates the WGSL, and verifies the tested claims. Generated files go to `out/` and `.lake/`, which are not committed.
