# binary-format

One model of binary floating-point arithmetic for every valid format, in Lean, and a proof that its binary32 instance is the arithmetic of the shared library's `Evidentc.Binary32`.

A format is a precision, an exponent range and an exponent field width (`BinaryFormat.Format`); `binary16`, `binary32` and `binary64` are three values of that type. Values, rounding in four directions, the interchange encoding, and addition, subtraction, multiplication, division and conversion between formats are defined once, for an arbitrary format, and their theorems are proven once. The model modules (`Format`, `Round`, `Encoding`, `Ops`, `Laws`) depend on Lean core only: no mathlib, and no import of evidentc. The comparison with `Evidentc.Binary32` (`Agree`), the examples (`Examples`) and the program that prints the vectors and the claims (`Main.lean`, with `Evidentc.Claim`) import the shared library.

This is a study of format semantics. Whether a target computes a format's semantics (WGSL's accuracy rules, flushed subnormals, contraction, an `f16` that is an optional extension) is a separate question and nothing here answers it.

## The model

| Part | Definition | Where |
|---|---|---|
| format | `Format`: `prec`, `emin`, `emax`, `ebits`; radix 2 | `BinaryFormat/Format.lean` |
| value | `Val`: `nan`, `inf neg`, `fin neg m e` of magnitude `m · 2^e` units | same |
| unit | `2^(emin - prec + 1)`, the smallest positive value (`Format.qmin`, `unitNum`, `unitDen`) | same |
| value of the format | `Canonical F`: `m < 2^prec`, `e ≤ emax - emin`, and `m ≥ 2^(prec-1)` unless `e = 0` | same |
| rounding direction | `Mode`: `nearestEven`, `towardZero`, `towardNegative`, `towardPositive` | same |
| rounding | `round F mode neg p q`: the value that `±p / q` units rounds to | same |
| encoding | `decode F`, `encode F` on patterns below `2^width`, `width = ebits + prec` | same |
| operations | `add`, `sub`, `mul`, `div`, `convert F G`, each the exact result rounded | `BinaryFormat/Ops.lean` |

Magnitudes are natural numbers of units and an exact result is a fraction `p / q` of units, so every statement is in `ℕ`, with inequalities between fractions multiplied out. The exponent range enters twice: `emax - emin` bounds the exponent, and `emin` fixes what a unit is worth, which the product, the quotient and every comparison between formats depend on.

### Compared with `Evidentc.Binary32`

| | `Evidentc.Binary32` (shared library) | `BinaryFormat` at `binary32` |
|---|---|---|
| carrier | bit patterns, `BitVec 32` | `Val`; patterns through `decode` and `encode` |
| parameters | none: 23, 149, 255 and `0x7F800000` are written in the definitions | `prec = 24`, `emin = -126`, `emax = 127`, `ebits = 8` |
| finite value | `units x`, a number of units of `2^-149` | `fin neg m e`, `m · 2^e` units of `2^qmin` |
| subnormals | exponent field `0` in `units`; share the spacing of the smallest binade in `roundMag` | `e = 0` with `m < 2^(prec-1)`; the same spacing |
| signed zero | two patterns; `roundSum` gives the sign of a zero sum for round to nearest | `fin neg 0 0`; the sign of a zero sum per direction (IEEE 754 § 6.3) |
| infinities | `inf neg`, the pattern `infMag` with a sign | `Val.inf neg` |
| NaN | every NaN pattern is a NaN operand; every NaN result is `0x7FC00000` | one `Val.nan`; encoded as the positive quiet NaN; `decode` forgets sign and payload |
| rounding | `roundMag`: round to nearest, ties to even, returning magnitude bits `s · 2^23 + m`, overflow by `min` with `infMag` | `round`: four directions, a significand and an exponent, renormalisation and overflow by the exponent |
| other rounding | `addWith rnd` for an arbitrary function `rnd`, with `KeepsRepresentable` for exact results | the three directed directions, with their side and overflow results |
| operations | `add`, `sub`, `mul`, `div`, `sqrt`, `trunc`, `toU32`, `ofBits`, `ofU32`, `ofDecimal` | `add`, `sub`, `mul`, `div`, `convert`, `roundRat` |

### Compared with the Fortran numeric model and with Flocq

What this section says of the Fortran standard and of Flocq is written from memory and was not checked against those sources in this experiment (claim `external_sources`, assumed). No theorem or test depends on it.

The Fortran numeric model describes a real kind by `RADIX`, `DIGITS`, `MINEXPONENT` and `MAXEXPONENT`, for model numbers `s · b^e · 0.f₁…f_p`; it has no subnormals, infinities, NaNs or signed zero. Because its fraction is in `[1/b, 1)`, its exponents are one more than IEEE 754's: for binary32, `MINEXPONENT` is `-125` and `MAXEXPONENT` is `128`, where IEEE 754 has `emin = -126` and `emax = 127`. Read as `emin` and `emax`, the Fortran numbers are the format `offByOne` of the negative controls below, which is valid and is not binary32.

Flocq describes a format by a radix and a function from the magnitude of a number to the exponent of its last digit, defines rounding on real numbers, and proves its theorems for every such format; its `FLT` format takes the precision and the exponent of the smallest quantum (`-149` for binary32, `Format.qmin` here), and its `IEEE754.Binary` has a value type with zeros, infinities, NaNs and finite values with a proof of boundedness, close to `Val` with `Canonical`. This package follows that shape with the radix fixed at 2, rounding defined on fractions of natural numbers instead of real numbers, and the exponent function fixed to that of `FLT`.

| For binary32 | precision | smallest exponent | largest exponent |
|---|---|---|---|
| IEEE 754, this package | `prec = 24` | `emin = -126` | `emax = 127` |
| Fortran numeric model | `DIGITS = 24` | `MINEXPONENT = -125` | `MAXEXPONENT = 128` |
| Flocq `FLT` | `prec = 24` | `emin = -149` (the quantum) | unbounded in `FLT`; `emax = 128` in `IEEE754.Binary` |

## Theorems for every valid format

Proven once (`BinaryFormat/Round.lean`, for every `Format` with at least one significand bit, which every valid format has; `BinaryFormat/Encoding.lean`, for every valid format). A format is valid (`Format.Valid`) when it has at least two significand bits and `emax - emin + 3 = 2^ebits`, which forces `emin < emax`:

- **The result is a value of the format** (`round_canonical`), and so is the result of every operation (`add_canonical`, `sub_canonical`, `mul_canonical`, `div_canonical`, `convert_canonical`).
- **Overflow.** Unless the value rounded with an unbounded exponent (`roundUnits`) is at least `2^(emax+1)`, the result is that value (`round_of_not_overflows`); otherwise it is the infinity or the largest finite value that the direction prescribes (`round_of_overflows`).
- **Error.** `roundUnits` is within half a unit in the last place of `p / q` under round to nearest, ties to even (`roundUnits_nearest`), strictly within one unit in every direction (`roundUnits_within`), and on the prescribed side in the directed ones (`roundUnits_towardZero`, `roundUnits_towardNegative`, `roundUnits_towardPositive`). The unit in the last place is `2^(ulpExp F p q)` units, that of the binade of `p / q`.
- **Ties to even.** When `p / q` is exactly halfway between two neighbours, round to nearest gives the even significand (`roundSig_tie_even`), also in the finite result after renormalisation (`round_tie_even`, for at least two significand bits). With the half-unit bound, which leaves no choice elsewhere, this determines the rounded value.
- **Exact representability.** A value of the format rounds to itself in every direction (`round_exact`), and a result equals `p / q` exactly when `p / q` is a value of the format (`round_exact_iff`).
- **Rounding is a function of the value**: `(p · a) / (q · a)` rounds as `p / q` (`round_mul_right`).
- **Monotonicity.** For a fixed sign and direction, the magnitude of the result does not decrease when `p / q` increases, overflow included (`roundUnits_mono`, `round_mono`).
- **Negation.** Rounding `-x` in a direction is the negation of rounding `x` in the opposite direction (`round_neg`).
- **Encoding.** A decoded pattern is a value of the format (`decode_canonical`); a value of the format comes back from its encoding (`decode_encode`); a pattern that is not a NaN comes back from its value (`encode_decode`).

`Laws F` (`BinaryFormat/Laws.lean`) is these statements, with the closure of conversion into `F`, as one proposition about `F`, and `laws` proves it for every valid format. `binary16_laws`, `binary32_laws` and `binary64_laws` are `laws` applied to the format: the only new fact about each is that it is valid, which the kernel decides.

```lean
theorem binary16_laws : Laws binary16 := laws binary16 (by decide)
theorem binary64_laws : Laws binary64 := laws binary64 (by decide)
```

## Agreement with `Evidentc.Binary32`

`BinaryFormat/Agree.lean`, with `dec x = decode binary32 x.toNat` and `enc v = BitVec.ofNat 32 (encode binary32 v)`:

| Theorem | Statement | Domain |
|---|---|---|
| `dec_cases` | `x` is a NaN in both models, or an infinity in both with the same sign, or finite in both with the same sign, the same units and zero in both or neither | every `x : BitVec 32` |
| `binary32_unit` | a unit is `1 / 2^149` | — |
| `enc_dec` | `enc (dec x) = x` | every `x` that is not a NaN |
| `dec_neg` | `dec (Binary32.neg x) = (dec x).neg` | every `x` |
| `ofRat_agrees` | `enc (round binary32 .nearestEven neg p q) = Binary32.ofRat neg p q` | every `neg`, `p`, `q` |
| `add_agrees` | `enc (add binary32 .nearestEven (dec x) (dec y)) = Binary32.add x y` | every `x`, `y` |
| `sub_agrees`, `mul_agrees`, `div_agrees` | the same for `sub`, `mul`, `div` | every `x`, `y` |

The four operation theorems are equalities of bit patterns on all `2^64` pairs, NaN operands, infinities, both zeros and subnormals included; both models return `0x7FC00000` for a NaN result. `ofRat_agrees` holds for `q = 0` too, where both models compute the same thing from Lean's division by zero. `Binary32.ofU32` and `Binary32.ofDecimal` are `ofRat` of a fraction, so the theorem covers them.

The domain stops there. `Evidentc.Binary32` has only round to nearest, ties to even, so nothing is said about the other directions; its `sqrt`, `trunc`, `toU32` and `ofBits` have no generic counterpart here; and its operations for an arbitrary rounding function (`addWith rnd`) are not related to the generic ones.

## Boundary values and negative controls

`BinaryFormat/Examples.lean`, every statement decided by the kernel (`decide +kernel`):

- `binary16_boundaries`, `binary32_boundaries`, `binary64_boundaries`: the patterns of `1`, `1/3`, `0.1`, ties to even, the largest finite value, the overflow threshold, the smallest subnormal and half of it;
- `directed_examples`, `zero_sum_sign`, `convert_examples`: the directed directions on `±1/3`, overflow and underflow; the sign of an exact zero sum in each of the four directions; `1/3` converted between the formats;
- `coarse_examples`: the format `⟨3, 4, 5, 2⟩`, whose unit is `4` where the three standard formats have a unit below `1`: the rounding of `1`, `4` and `16`, a product, a quotient and the conversions to and from binary16, which would differ if the worth of a unit stood on the other side of a fraction;
- `emin_off_by_one`: the format `⟨24, -125, 128, 8⟩` is valid and decodes the subnormal pattern `0x00000001` to one unit of `2^-148`, not `2^-149`; its product of that pattern with the pattern of `2.0` is `0x00000004` where `Evidentc.Binary32.mul` gives `0x00000002`; and `⟨24, -125, 127, 8⟩` is not a valid format;
- `binary16_differs_from_binary32`: `1 + 2^-20` is exact in binary32 and rounds to `1` in binary16; `65520` is finite in binary32 and overflows in binary16;
- `encoding_hypotheses_needed`: a NaN with a payload, a representation that is not canonical and a 33-bit pattern do not come back through the encoding;
- `directions_differ`: at the tie `2^24 + 3`, `towardZero` does not give the pattern of `Binary32.ofRat` and `nearestEven` does.

## Test against Rust

`lake exe generate vectors` prints 50366 lines from the compiled definitions, round to nearest, ties to even: `add`, `sub`, `mul`, `div` at the three formats on every ordered pair of 46 boundary patterns and on 1500 pseudo-random pairs per format; the six conversions between the formats, with the midpoints between neighbours of the narrower format for the narrowing ones; and `u64` to binary64 and binary32. `vectors_cpu.rs` compares each line with Rust: `f64` and `f32` for binary64 and binary32, and a binary16 reference written on bits, because `f16` is not a stable type in Rust 1.97.1: rustc rejects it with error E0658, which `check.sh` checks. A line `OUT` is the bit pattern of the result, or `nan` for the model's one NaN (the positive quiet NaN of the format). The comparison is bit equality up to NaN, the equality of `scripts/f32_results.rs` (at binary32 that module itself, at binary16 and binary64 the same rule at their width): the same bits where neither result is a NaN, and a NaN of any sign and payload where the model gives its NaN, because Rust does not fix the bits of a NaN result. A NaN against a value is a mismatch in either order. `vectors_cpu.rs` reports, per width, the results compared, those NaN in both and, of those, how many have other bits than the model's NaN; A line whose `OUT` is not `nan` or exactly as many lowercase hex digits as the format has is rejected. `check.sh` checks the equality at each width on three changed copies of the vectors (a NaN for another NaN passes, a NaN against +0 and +0 against a NaN each fail with exactly one mismatched result). At binary32 and binary64 most NaN results have other bits than the model's NaN (x86 gives the negative quiet NaN, for example `ffc00000` for 0/0), so plain bit equality does not hold there; at binary16 none do, by construction, because the binary16 reference narrows every NaN to `0x7E00`.

The binary16 reference widens both operands to `f64` exactly, applies the `f64` operation and narrows with a hand-written round to nearest, ties to even. A sum, difference or product of two binary16 values is exact in `f64` (their significands have 11 bits and their exponents span 40), so only the narrowing rounds. A quotient is rounded twice. The argument that this is harmless, which is not a theorem here: with `x = a · 2^i` and `y = b · 2^l`, `a, b < 2^11`, and a rounding boundary of binary16 `M = k · 2^j`, `k < 2^12`, the difference `x / y - M` is `(a · 2^i - k · b · 2^(j+l)) / y`; if it is not zero its numerator is a nonzero multiple of the smaller power of two, which makes `|x / y - M|` at least about `2^-24 · |x / y|`, far more than the `2^-53 · |x / y|` by which the `f64` rounding moves the quotient; and if it is zero, the quotient is `M`, which `f64` holds exactly.

Two negative controls show that the comparison can fail: the vectors of four deliberately wrong models (the three directed directions in place of ties to even, and the formats with `emin` and `emax` one too large) each fail `vectors_cpu.rs`; and six mutated copies of `vectors_cpu.rs` (ties away, truncation, a wrong subnormal threshold, subnormals read as normal, division through `f32`, `u64` through `i64`) each fail on the vectors.

Rust has no control of the rounding direction, so the directed directions are not tested against any target.

## Reuse of existing formalizations

| Source | License | What it has | Used here |
|---|---|---|---|
| Lean core `Float`, `Float32` | Apache-2.0 (not read in this experiment) | opaque `@[extern]` operations | no: nothing can be proven of them |
| Batteries `Batteries/Lean/Float.lean` | Apache-2.0 (read by a reviewer in a pinned copy) | helpers for the 64-bit `Float` | no: not a rounding model |
| mathlib `Mathlib/Data/FP/Basic.lean` | Apache-2.0 (read by a reviewer in a pinned copy) | `FP.FloatCfg` (precision and `emax`), `FP.Float`, `FP.RMode.NE`; the operations are `unsafe`, and there is no encoding | no; `prec`, `emin`, `emax` are named alike |
| Flocq (Coq) | GNU LGPL, version 3 (the head of the file `COPYING` of its repository, read for this experiment; the per-file notices were not read) | from memory, not checked: generic formats over any radix, rounding on reals, `IEEE754.Binary` and `IEEE754.Bits` | no code or proof is ported; the structure (`FLT`, a value type with a boundedness predicate) and the names follow it |
| `Evidentc/Target/Binary32.lean` | this repository | binary32 on bit patterns | compared with, in `Agree.lean`; the kernel-evaluable base-2 logarithm is written again here so that the model modules need no import |
| `experiments/conversions` | this repository | `roundMag_one`, `magDir_spec`: `roundMag p 1` and any choice of neighbour, for `2^23 ≤ p < 2^276` | no: binary32 only, denominator 1, normal range only |
| `experiments/runtime-interval` | this repository | `down`, `up`: directed rounding of binary32 on bits, proven sound over `ℝ` with mathlib | no: binary32 only and needs mathlib; not compared with `towardNegative` and `towardPositive` here |
| `experiments/binary32-real` | this repository | the standard model `fl(x) = x(1 + δ)` for binary32 over `ℝ`, with mathlib | no; `neg_toNat` here follows its proof of the same name |
| `experiments/two-sum` | this repository | error-free transformations on binary32 bit patterns | no |

What the first three rows say the libraries contain is taken from the header of `Evidentc/Target/Binary32.lean`, which records that search; it was not repeated here. Other Lean 4 floating-point formalizations were not evaluated, and no lemma of an existing experiment is reused. The question whether rounding and error lemmas can be reused without mathlib in the lightweight core is therefore answered in part only: such lemmas can be proven without mathlib, as the next paragraph says, and nothing existing was found to reuse among the sources in the table.

The rounding and error lemmas of this package need no mathlib: they are stated in `ℕ` and proven with Lean core's `omega` and lemmas on `Nat`. What needs mathlib is a statement over `ℝ`, such as a relative error bound `x(1 + δ)`; `experiments/binary32-real` has those for binary32, and they are not generalised here.

## What replacing the shared model would take

Nothing in `Evidentc/` or `std/` is changed. To make `Evidentc.Binary32` an instance of this model:

1. **A placement decision.** The five model modules are the unit `binary-format/model` (`governance/units/binary-format/model.json`), to be assessed for the destination `evidentc-core` under the placement policy and approved by a maintainer; an experiment cannot be a dependency of evidentc. The package as a whole has the same destination: it has no generated code, so it is not a model kernel.
2. **A carrier.** The IR, the lowerings and their theorems are stated for `Binary32Ops (BitVec 32)` and `Binary32.rne`. Either `Binary32.add` and its siblings are redefined as `enc (add binary32 .nearestEven (dec x) (dec y))`, with `add_agrees` and its siblings turning every existing theorem into one about the new definition, or they stay and the agreement theorems move with the generic model.
3. **The missing operations**: `sqrt`, `trunc`, `toU32` and `ofBits` for every format, and `ofU32` and `ofDecimal` as `roundRat`.
4. **The exactness theorems.** `Binary32.mulWith_eq_of_exact` and its siblings are stated for every rounding function that keeps representable values; `round_exact` gives the same for the four directions, not for an arbitrary function. `Binary32.div_eq_mul_of_isReciprocal` would follow from `round_mul_right`.
5. **The dependants.** `experiments/binary32-real`, `conversions`, `runtime-interval`, `two-sum` and others prove theorems about `units`, `roundMag` and `ofRat`; they keep working only if those names stay, or are transported through `dec_cases` and `ofRat_agrees`.
6. **Kernel evaluation.** `Binary32.example5_relErr` and the `#guard` tests against the build machine evaluate the bit-level definitions; the generic ones evaluate through `decode` and `encode`, which the examples here show the kernel can do, at a cost that was not measured.

## Claims

| Claim | Status | Evidence |
|---|---|---|
| `format_parameters` | proven | the definitions; `laws` |
| `generic_rounding` | proven | `round_canonical`, `round_of_not_overflows`, `round_of_overflows`, `roundUnits_nearest`, `roundSig_tie_even`, `round_tie_even`, `roundUnits_within`, the three directed ones, `round_exact`, `round_exact_iff`, `round_mul_right`, `roundUnits_mono`, `round_mono`, `round_neg` |
| `generic_encoding` | proven | `fields_pack`, `pack_fields`, `decode_canonical`, `decode_encode`, `encode_decode` |
| `generic_operations` | proven | the definitions; the five `_canonical` theorems (closure only) |
| `instances_without_new_proof` | proven | `laws`, `binary16_laws`, `binary32_laws`, `binary64_laws` |
| `binary32_decoding_agrees` | proven | `dec_cases`, `binary32_unit`, `enc_dec`, `dec_neg` |
| `binary32_rounding_agrees` | proven | `ofRat_agrees`, `encode_round` |
| `binary32_operations_agree` | proven | `add_agrees`, `sub_agrees`, `mul_agrees`, `div_agrees` |
| `boundary_values` | proven | the kernel-decided tables of `BinaryFormat.Examples` |
| `negative_controls` | proven | `emin_off_by_one`, `binary16_differs_from_binary32`, `encoding_hypotheses_needed`, `directions_differ` |
| `ieee_754_reading` | assumed | IEEE 754-2019 § 3.3, § 3.4, § 3.6, § 4.3, § 5.4, § 6.1 to § 6.3, § 7.2 to § 7.4 |
| `rust_float_semantics` | assumed | the Rust reference and the documentation of `f32` and `f64` |
| `binary16_reference` | assumed | `half_to_f64`, `f64_to_half`; the argument above |
| `external_sources` | assumed | the Fortran numeric model and Flocq, from memory; Flocq's `COPYING` read |
| `reference_vectors` | tested | the compiled Lean definitions on the inputs |
| `rust_matches_vectors` | tested | Rust on every vector line |
| `model_mutants` | tested | four wrong models each fail |
| `reference_mutants` | tested | six mutated references each fail |
| `directed_rounding_on_targets` | unknown | no target here has a rounding direction control |
| `target_fidelity` | unknown | outside this package |
| `not_covered` | unknown | see below |

Each tested claim states its counts and versions, and `check.sh` verifies them against what it observed (`tested-claims.txt`).

## Not proven

- **Other radices.** The radix is 2. A radix parameter, as in Flocq and in the Fortran model, and the decimal formats are not modelled.
- **That the definitions are IEEE 754.** They are a reading of the standard, proven equal to the shared library's model at binary32 and tested against Rust; neither is a proof of conformance.
- **Signed monotonicity as one statement.** `round_mono` is about magnitudes of one sign; the statement over signed values follows on paper with `round_neg` and is not written.
- **Error bounds per operation, and bounds over `ℝ`.** Each operation is the exact result rounded, by definition, so the rounding theorems apply to it; no theorem states the bound per operation, and none is a relative error bound.
- **The directed directions on a target**, and against `experiments/runtime-interval`'s `down` and `up`.
- **Other operations and data**: square root, fused multiply-add, remainder, comparisons, conversions to and from integers and decimal text as operations; exception flags (underflow and inexact included); NaN payloads and signalling NaNs; round to nearest with ties away from zero; formats that are not interchange-style, such as the x87 80-bit format.
- **The binary16 reference.** That rounding a quotient twice is harmless is argued, not proven.
- **Target fidelity and the IR.** Nothing here is about a target, and the evidentc IR still refers to `Evidentc.Binary32`.

## Running

```sh
bash experiments/binary-format/check.sh
```

`check.sh` needs Lean (elan; the toolchain in `lean-toolchain`), Python 3 and rustc 1.97.1 (for example `RUSTUP_TOOLCHAIN=1.97.1`, the version the tested claims name). It builds evident-std, the shared library and this package (every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), checks that the model modules import nothing outside the package and that rustc rejects `f16`, checks the axioms (`propext`, `Classical.choice` and `Quot.sound` only; `native_decide` is not used), generates the vectors and the manifest, runs the comparison with Rust and its two negative controls, and verifies the tested claims. Generated files go to `out/` and `.lake/`, which are not committed.
