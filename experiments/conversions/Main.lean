import Conversions
import Evidentc.Claim

/-!
Generator of the test vectors and of the manifest of the conversions experiment.

`vectors` prints one line per function and input word: `NAME IN OUT`, the input as eight
hexadecimal digits and the output as eight hexadecimal digits (an `i32` or `i16` result as its
two's complement bits sign-extended to 32 bits, a `u16` or `u8` result zero-extended, an `f32`
result as its bits), or `none` where a checked conversion fails or the WGSL model gives no value.
Each output is computed from the definitions of `Conversions` (compiled Lean): the Rust `as`
models `rustAsI32`, `rustAsU32` and `f32ToFixSaturating`, the checked conversions, the WGSL
models `wgslToI32` and `wgslToU32`, `Evidentc.Binary32.ofU32` and `ofI32`, and the integer and
fixed-point conversions. Functions whose input is narrower than 32 bits read the low bits of the
word. The hand-written Rust prototype is compared with these lines by `vectors_cpu.rs`.

Usage: `lake exe generate (vectors | manifest)`.

The theorems named in the manifest are listed in `Axioms.lean`; `check.sh` fails if a proven
claim names a theorem that is not there.
-/

open Conversions Evidentc Evidentc.Binary32 OverflowPolicy

/-- Eight hexadecimal digits. -/
def hex8 (n : Nat) : String :=
  let s := String.mk (Nat.toDigits 16 n)
  "".pushn '0' (8 - s.length) ++ s

/-- The output column: the 32-bit word of `v`, or `none`. -/
def outText : Option Int → String
  | some v => hex8 (BitVec.ofInt 32 v).toNat
  | none => "none"

/-- The functions of the vectors, each from a 32-bit word to an optional integer whose 32-bit
word is the expected output. -/
def fns : List (String × (BitVec 32 → Option Int)) := [
  ("u8_to_u32", fun w => some ((w.setWidth 8).setWidth 32 : BitVec 32).toNat),
  ("u16_to_u32", fun w => some ((w.setWidth 16).setWidth 32 : BitVec 32).toNat),
  ("i8_to_i32", fun w => some ((w.setWidth 8).signExtend 32 : BitVec 32).toInt),
  ("i16_to_i32", fun w => some ((w.setWidth 16).signExtend 32 : BitVec 32).toInt),
  ("u32_to_u16_wrapping", fun w => some (uNarrowWrapping 16 w).toNat),
  ("u32_to_u16_saturating", fun w => some (uNarrowSaturating 16 w).toNat),
  ("u32_to_u16_checked", fun w => (uNarrowChecked 16 w).map fun v => (v.toNat : Int)),
  ("u32_to_u8_wrapping", fun w => some (uNarrowWrapping 8 w).toNat),
  ("u32_to_u8_saturating", fun w => some (uNarrowSaturating 8 w).toNat),
  ("u32_to_u8_checked", fun w => (uNarrowChecked 8 w).map fun v => (v.toNat : Int)),
  ("i32_to_i16_wrapping", fun w => some (i32ToI16Wrapping w).toInt),
  ("i32_to_i16_saturating", fun w => some (i32ToI16Saturating w).toInt),
  ("i32_to_i16_checked", fun w => (i32ToI16Checked w).map BitVec.toInt),
  ("u32_to_f32", fun w => some (ofU32 w).toNat),
  ("i32_to_f32", fun w => some (ofI32 w).toNat),
  ("f32_to_i32_as", fun x => some (rustAsI32 x)),
  ("f32_to_u32_as", fun x => some (rustAsU32 x)),
  ("f32_to_i32_checked", toI32Checked),
  ("f32_to_u32_checked", toU32Checked),
  ("f32_to_i32_wgsl", wgslToI32),
  ("f32_to_u32_wgsl", fun x => (wgslToU32 x).map fun v => (v : Int)),
  ("f32_bits_roundtrip", fun w => some (f32ToBits (f32FromBits w)).toNat),
  ("i16_to_fix", fun w => some (fixOfI16 (w.setWidth 16)).toInt),
  ("q7_8_to_fix", fun w => some (fixOfQ7_8 (w.setWidth 16)).toInt),
  ("fix_floor", fun r => some (fixFloor r)),
  ("fix_to_f32", fun r => some (fixToF32 r).toNat),
  ("f32_to_fix_checked", f32ToFixChecked),
  ("f32_to_fix_saturating", fun x => some (f32ToFixSaturating x))]

/-- Boundary words: the ends of `u8`, `i8`, `u16`, `i16`, `u32` and `i32` and their neighbours,
`2^24` and its neighbours, and binary32 patterns: both zeros, the smallest and largest
subnormals, the smallest normal, `±0.5`, `±1`, values just below `1` and `2`, `±3.9`, the steps
`±2^-16` and `2^-17` of Q15.16, `2^15` and its neighbours, `2^24`, `2^31` and `2^32` and their
neighbours, `±1e20`, the largest finite values, both infinities, signalling and quiet NaNs and
NaNs with every payload bit set, of both signs. -/
def edges : List (BitVec 32) :=
  [0x00000000, 0x00000001, 0x00000002, 0x0000007F, 0x00000080, 0x000000FF, 0x00000100,
   0x00007FFF, 0x00008000, 0x0000FFFF, 0x00010000, 0x00011170, 0x00FFFFFF, 0x01000000,
   0x01000001, 0x01000002, 0x01000003, 0x7FFFFF7F, 0x7FFFFFC0, 0x7FFFFFFF, 0x80000000,
   0x80000001, 0xFEFFFFFF, 0xFF000000, 0xFFFF8000, 0xFFFF7FFF, 0xFFFFFF7F, 0xFFFFFF80,
   0xFFFFFFFE, 0xFFFFFFFF,
   0x007FFFFF, 0x807FFFFF, 0x00800000, 0x3F000000, 0xBF000000, 0x3F800000, 0xBF800000,
   0x3F7FFFFF, 0x3FFFFFFF, 0xBF7FFFFF, 0x4079999A, 0xC079999A, 0x37800000, 0xB7800000,
   0x37000000, 0x47000000, 0x46FFFFFF, 0xC7000000, 0xC7000001, 0x4B800000, 0x4B7FFFFF,
   0x4EFFFFFF, 0x4F000000, 0x4F000001, 0xCEFFFFFF, 0xCF000000, 0xCF000001, 0x4F7FFFFF,
   0x4F800000, 0xCF800000, 0x5F000000, 0x60AD78EC, 0xE0AD78EC, 0x7F7FFFFF, 0xFF7FFFFF,
   0x7F800000, 0xFF800000, 0x7F800001, 0xFF800001, 0x7FBFFFFF, 0x7FC00000, 0x7FC00001,
   0xFFC00000]

/-- SplitMix64 on natural numbers below `2^64`: the next state and the output. -/
def splitmix64 (s : Nat) : Nat × Nat :=
  let s := (s + 0x9E3779B97F4A7C15) % 2 ^ 64
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9 % 2 ^ 64
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB % 2 ^ 64
  (s, z ^^^ (z >>> 31))

/-- The number of pseudo-random words after the edges. -/
def generatedCount : Nat := 3072

/-- Pseudo-random words from a SplitMix64 sequence with a fixed seed (used only to spread the
inputs): two in three are the low 32 bits of a draw; one in three is a binary32 pattern with a
random sign and significand and a biased exponent in `[123, 162]` (magnitudes from `2^-4` to
below `2^36`, where the conversions to integers and to Q15.16 change behaviour). -/
def generated : List (BitVec 32) :=
  let rec go : Nat → Nat → List (BitVec 32)
    | 0, _ => []
    | n + 1, s =>
      let (s, r) := splitmix64 s
      let lo := r % 2 ^ 32
      let w := if n % 3 == 0 then
          (lo &&& 0x807FFFFF) ||| ((123 + (r >>> 40) % 40) <<< 23)
        else lo
      BitVec.ofNat 32 w :: go n s
  go generatedCount 0x434F4E56

/-- Every input word, the edges first. -/
def inputs : List (BitVec 32) := edges ++ generated

/-- The number of vector lines. -/
def vectorCount : Nat := fns.length * inputs.length

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @IsChecked.none_iff
example := @IsExact.isRounded
example := @zeroExtend_exact
example := @signExtend_exact
example := @widening_exact
example := @uNarrow_agree
example := @sNarrow_agree
example := @uNarrow_policies_32
example := @sNarrow_policies_32
example := @uNarrowWrapping_toNat
example := @uNarrowSaturating_toNat
example := @uNarrowChecked_spec
example := @uNarrowChecked_toNat
example := @i32ToI16Wrapping_toInt
example := @i32ToI16Saturating_toInt
example := @i32ToI16Checked_spec
example := @units_ofNat_mag
example := @units_signed
example := @isFinite_signed
example := @binade
example := @roundMag_one
example := @magDir_spec
example := @roundMag_eq_magDir
example := @log2_mul_pow
example := @mod_scaled_iff
example := @ofRat_scaled
example := @fitsIn24_iff
example := @fitsIn24_of_le
example := @ofU32_spec
example := @ofU32_zero
example := @ofU32_rounded
example := @ofU32_exact_iff
example := @ofI32_spec
example := @ofI32_rounded
example := @wgslOfU32_spec
example := @ofU32_eq_wgsl
example := @truncScaled_spec
example := @truncScaled_rounded
example := @toI32Checked_isChecked
example := @not_isFinite_iff
example := @toI32Checked_none_iff
example := @toU32Checked_isChecked
example := @toU32Checked_none_iff
example := @units_div_le
example := @rust_wgsl_agree_i32
example := @rust_wgsl_above_i32
example := @rust_wgsl_agree_u32
example := @rust_wgsl_above_u32
example := @toU32_agrees
example := @f32_bitcast
example := @bitcast_not_value
example := @feq_not_bits
example := @u32_i32_bitcast_value
example := @fixOfI16_exact
example := @fixOfQ7_8_exact
example := @fixFloor_spec
example := @fixFloor_rounded
example := @fixToF32_spec
example := @fixToF32_rounded
example := @f32ToFix_rounded
example := @f32ToFixChecked_isChecked
example := @truncScaled_of_exact
example := @fix_roundtrip
example := @i32_roundtrip
example := @ofU32_boundaries
example := @ofI32_boundaries
example := @fitsIn24_boundary
example := @toI32_boundaries
example := @toI32_exceptional
example := @toU32_boundaries
example := @wgsl_spec_examples
example := @fixed_boundaries
example := @bitcast_boundaries
example := @narrowing_not_exact
example := @zeroExtend_i16_wrong
example := @rounding_modes_differ
example := @saturating_not_wrapping
example := @rust_not_wgsl
example := @floor_not_trunc
example := @bitcast_not_convert

/-- The version of the WGSL specification that the assumptions cite. -/
def wgslSpec : String :=
  "WGSL specification (W3C Candidate Recommendation Draft, 28 November 2026, https://www.w3.org/TR/2026/CRD-WGSL-20261128/)"

def claims : List Claim := [
  ⟨"kinds_defined", .proven, "Conversions.IsExact, Conversions.IsRounded, Conversions.IsChecked, Conversions.IsBitcast (definitions); Conversions.IsChecked.none_iff, Conversions.IsExact.isRounded",
    "four kinds of conversion are defined separately, for arbitrary types and readings into ℕ or ℤ: exact (the reading of the result equals the reading of the input, on every input), rounded (within a stated error on a stated domain), checked (some (g x) on a stated domain and none outside it, for a total conversion g that is exact or rounded) and bitcast (the bits are kept and there is a two-sided inverse). A checked conversion is none exactly outside its domain; an exact conversion is rounded within 0. Saturating and wrapping replacements of a failed conversion are policies, not checked conversions"⟩,
  ⟨"integer_widening_exact", .proven, "Conversions.zeroExtend_exact, Conversions.signExtend_exact, Conversions.widening_exact (Lean core: BitVec.toNat_setWidth, BitVec.toInt_signExtend_of_le)",
    "zero extension from m to n ≥ m bits is exact on unsigned integers (BitVec.toNat), and sign extension is exact on signed integers (BitVec.toInt), for every m ≤ n; in particular u8 and u16 to u32 and i8 and i16 to i32"⟩,
  ⟨"integer_narrowing_policies", .proven, "Conversions.uNarrow_agree, Conversions.sNarrow_agree, Conversions.uNarrowWrapping_toNat, Conversions.uNarrowSaturating_toNat, Conversions.uNarrowChecked_spec, Conversions.uNarrowChecked_toNat, Conversions.i32ToI16Wrapping_toInt, Conversions.i32ToI16Saturating_toInt, Conversions.i32ToI16Checked_spec, Conversions.uNarrow_policies_32, Conversions.sNarrow_policies_32",
    "narrowing to k bits has three policies on the exact value: wrapping (modulo 2^k, Int.bmod for signed), saturating (clamped to the range) and checked (none outside the range); at k = 32 they are the policies of experiments/overflow-policy applied to a sum. On words: keeping the low k bits of an unsigned word of any width is wrapping, and the saturating word function is saturating; the checked word function is the checked form of setWidth k on the words below 2^k, where setWidth keeps the value, and none exactly from 2^k up; for i32 to i16, keeping the low 16 bits is signed wrapping, the saturating function clamps to [-2^15, 2^15 - 1], and the checked function is none exactly outside that range. The three policies give the value wherever it is in the range"⟩,
  ⟨"int_to_f32_rounded", .proven, "Conversions.ofU32_spec, Conversions.ofU32_rounded, Conversions.ofU32_exact_iff, Conversions.ofU32_zero, Conversions.ofI32_spec, Conversions.ofI32_rounded, from Conversions.ofRat_scaled, Conversions.roundMag_one, Conversions.units_ofNat_mag, Conversions.units_signed, Conversions.isFinite_signed, Conversions.binade, Conversions.log2_mul_pow, Conversions.mod_scaled_iff",
    "u32 to f32 (Evidentc.Binary32.ofU32) and i32 to f32 (Conversions.ofI32, the magnitude rounded with the sign; 0 gives +0), both round to nearest, ties to even, give for every nonzero input a finite value with the input's sign, within half a unit in the last place (2^(log2 |n| - 24)) and within the relative error 2^-24 of the integer, and equal to it exactly when |n| fits in 24 bits; u32 0 gives +0. The general lemma: for a ≥ 1, k ≥ 23 and a * 2^k < 2^276 units of 2^-149, Evidentc.Binary32.ofRat gives the bits s * 2^23 + m of m * 2^s units with s = log2 (a * 2^k) - 23 and 2^23 ≤ m ≤ 2^24, within half of 2^s, exact exactly when 2^s divides a * 2^k. Lean core and evidentc only, statements in ℕ and ℤ"⟩,
  ⟨"fits_in_24", .proven, "Conversions.fitsIn24_iff, Conversions.fitsIn24_of_le, Conversions.fitsIn24_boundary (decide +kernel)",
    "an integer a fits in 24 bits (a = m * 2^e with m < 2^24, Conversions.FitsIn24) exactly when a % 2^(log2 a - 23) = 0, the test of the theorems of int_to_f32_rounded; every a ≤ 2^24 does; 2^24 + 1 does not and 2^24 + 2 does"⟩,
  ⟨"wgsl_int_to_f32_any_neighbour", .proven, "Conversions.wgslOfU32_spec, Conversions.magDir_spec, Conversions.roundMag_eq_magDir, Conversions.ofU32_eq_wgsl",
    "Conversions.wgslOfU32 up, the conversion of u32 to f32 that takes the neighbour chosen by an arbitrary function up when the value is inexact (the latitude WGSL § 15.7.6 gives: either neighbour, possibly differently per instance), gives for every choice and every nonzero n a finite positive value strictly within one unit in the last place of n, and n itself exactly when n fits in 24 bits; round to nearest, ties to even (Rust's as, Evidentc.Binary32.ofU32) is one of the choices. This is a theorem about a model of the specification's text (assumption wgsl_conversion_semantics), not about an implementation"⟩,
  ⟨"f32_to_int_truncation", .proven, "Conversions.truncScaled_spec, Conversions.truncScaled_rounded, Conversions.toI32Checked_isChecked, Conversions.toI32Checked_none_iff, Conversions.toU32Checked_isChecked, Conversions.toU32Checked_none_iff, Conversions.not_isFinite_iff",
    "truncation toward zero of a finite binary32 value at the scale 2^e (Conversions.truncScaled; e = 149 is the integer part) gives t with |t| * 2^e ≤ |x| < (|t| + 1) * 2^e in units of 2^-149, of the sign of x unless 0, so it is rounded within 2^e - 1 units (less than one unit of the result). The checked conversions to i32 and u32 are the checked forms of the truncation on the finite values whose truncation is in range, and are none exactly on a NaN, an infinity, or a finite value out of range (to u32: a truncation that is negative or at least 2^32; -0.5 truncates to 0 and succeeds)"⟩,
  ⟨"f32_to_int_targets", .proven, "Conversions.rust_wgsl_agree_i32, Conversions.rust_wgsl_above_i32, Conversions.rust_wgsl_agree_u32, Conversions.rust_wgsl_above_u32, Conversions.toU32_agrees, Conversions.units_div_le",
    "in the models of Rust's as (Conversions.rustAsI32, rustAsU32: NaN gives 0, out of range and the infinities saturate) and of WGSL's i32(x), u32(x) (Conversions.wgslToI32, wgslToU32: clamp to the integers of the type that are binary32 values, then truncate; no value for a NaN or an infinity), both give the truncation wherever the checked conversion succeeds, because every binary32 value below 2^31 (2^32) truncates to at most 2^31 - 128 (2^32 - 256). Above the range Rust gives 2^31 - 1 (2^32 - 1) and WGSL 2^31 - 128 (2^32 - 256). Evidentc.Binary32.toU32, the IR's conversion, agrees with both models wherever it has a value"⟩,
  ⟨"bitcast", .proven, "Conversions.f32_bitcast (rfl in the model), Conversions.bitcast_not_value, Conversions.feq_not_bits (decide +kernel), Conversions.u32_i32_bitcast_value",
    "the bitcasts between f32 and u32 keep the bits of every pattern (both zeros, subnormals, infinities, every NaN payload) and are inverse to each other; in this model, which carries an f32 as its bits, this holds by definition, and what it says about a target is the assumption bitcast_bits. A bitcast keeps no value: the word 1 is 1 as u32 and 2^-149 as f32, so the bitcast is not exact for these readings; +0 and -0 are equal values (IEEE 754 § 5.11) with different bits, and a NaN has equal bits and is not equal to itself. The u32-i32 bitcast keeps the value exactly below 2^31"⟩,
  ⟨"fixed_point", .proven, "Conversions.fixOfI16_exact, Conversions.fixOfQ7_8_exact, Conversions.fixFloor_spec, Conversions.fixFloor_rounded, Conversions.fixToF32_spec, Conversions.fixToF32_rounded, Conversions.f32ToFix_rounded, Conversions.f32ToFixChecked_isChecked, Conversions.truncScaled_of_exact, Conversions.fix_roundtrip, Conversions.i32_roundtrip",
    "for Q15.16 (an i32 word r of value r / 2^16, defined in this experiment): i16 and Q7.8 to Q15.16 are exact; Q15.16 to an integer by r >> 16 is the floor, within one unit, and in the range of i16; Q15.16 to f32 (round to nearest, ties to even) is within the relative error 2^-24 and exact exactly when |r| fits in 24 bits; f32 to Q15.16 truncates x * 2^16 toward zero, within 2^-16, and its checked form is none exactly on NaN, the infinities and out of the i32 range. A Q15.16 number, and an i32, whose magnitude fits in 24 bits comes back unchanged through f32"⟩,
  ⟨"boundary_values", .proven, "Conversions.ofU32_boundaries, Conversions.ofI32_boundaries, Conversions.toI32_boundaries, Conversions.toI32_exceptional, Conversions.toU32_boundaries, Conversions.fixed_boundaries, Conversions.bitcast_boundaries (decide +kernel)",
    "the values at the boundaries, decided by the kernel: u32 2^24 + 1 to f32 is 2^24, 2^24 + 3 is 2^24 + 4, 2^32 - 128 and u32::MAX are 2^32; i32 2^31 - 1 to f32 is 2^31 and -2^31 is exact; f32 2^31 to i32 is 2^31 - 1 in Rust, 2^31 - 128 in WGSL and none checked, -2^31 is exact in all three, -2^31 - 256 saturates; -0, ±2^-149 and -0.99999994 give 0; every NaN tested (quiet, signalling, all payload bits set) gives 0 in Rust and no value in WGSL and checked; ±∞ saturate in Rust; f32 2^32 to u32 is u32::MAX in Rust and 2^32 - 256 in WGSL; -1.0 to u32 is none checked and 0 otherwise; the Q15.16 and bitcast boundaries of Conversions.Examples"⟩,
  ⟨"wgsl_model_matches_spec_examples", .proven, "Conversions.wgsl_spec_examples (decide +kernel)",
    "the WGSL model gives the six values of the examples in WGSL § 15.7.6 (3.9f, -1f and 1e20f to u32; -3.9f, 1e20f and -1e20f to i32) on the binary32 values of those literals, which are the round-to-nearest values of the decimals (Evidentc.Binary32.ofDecimal). This checks the model against the specification's own examples, not against an implementation"⟩,
  ⟨"negative_controls", .proven, "Conversions.narrowing_not_exact, Conversions.zeroExtend_i16_wrong, Conversions.rounding_modes_differ, Conversions.saturating_not_wrapping, Conversions.rust_not_wgsl, Conversions.floor_not_trunc, Conversions.bitcast_not_convert, Conversions.bitcast_not_value (decide +kernel)",
    "keeping 16 bits of a u32 is not exact (0x10000 becomes 0), and zero extension of the i16 -1 gives 65535; rounding toward zero and ties to even both give 2^24 for 2^24 + 1 (a tie), ties away from zero gives 2^24 + 2, and at 2^24 + 3 toward zero gives 2^24 + 2 where ties to even gives 2^24 + 4; saturating is not wrapping (70000 to u16 is 65535 and 4464; f32 2^31 to i32 is 2^31 - 1 and, wrapped, -2^31; -40000 to i16 is -32768 and 25536); Rust's as differs from WGSL at 2^31 and 2^32; floor (r >> 16) of the Q15.16 -0.5 is -1 and truncation 0; u32 1 converted is 1.0 and bitcast is 2^-149"⟩,
  ⟨"rust_as_semantics", .assumed, "the Rust reference (Rust 1.97.1), Type cast expressions, Numeric cast (int to int: truncation, sign extension, zero extension; int to float: round to nearest, ties to even; float to int: round toward zero, NaN to 0, saturation including the infinities); the documentation of TryFrom for the integer types, i32::clamp and the arithmetic shift >> of i32, f32::to_bits and f32::from_bits",
    "the Lean models of Rust's conversions (BitVec.setWidth and BitVec.signExtend for as between integers, Evidentc.Binary32.ofU32 and Conversions.ofI32 for as f32, Conversions.rustAsI32, rustAsU32 and f32ToFixSaturating for as i32 and as u32) are what rustc's as computes; the prototype compares them on the vectors (prototype_matches_vectors), which is a test on finitely many inputs. f32ToFixSaturating also assumes that x * 65536.0 is exact or overflows to an infinity of the sign of x"⟩,
  ⟨"wgsl_conversion_semantics", .assumed, s!"{wgslSpec}: § 15.7.6 Floating Point Conversion, § 15.7.2 Differences from IEEE-754 (the Finite Math Assumption, flushing to zero), § 17.1.2.4 f32, § 17.1.2.5 i32, § 17.1.2.16 u32, § 17.2.1 bitcast",
    "the WGSL models are of the specification's text: float to integer conversion of a NaN is an indeterminate value (the model gives none); a finite value is clamped to the integers of the type that are also binary32 values and truncated toward zero (so 1e20f to i32 is 2147483520 and to u32 4294967040); an infinity at run time may be assumed absent (Finite Math Assumption), so the model gives none; integer to float conversion of an inexact value is either neighbour, and different instances may choose differently; integer zero converts to +0; bitcast reinterprets bits, but a subnormal result may be flushed to zero and an infinity or a NaN may give an indeterminate value. Whether an implementation follows the text is not proven here"⟩,
  ⟨"ieee_convert_to_integer", .assumed, "IEEE 754-2019 § 5.8 (convertToIntegerTowardZero, convertToIntegerExactTowardZero), § 7.2 (invalid operation), § 5.4.1 (convertFromInt)",
    "the checked conversions are IEEE 754's convertToIntegerTowardZero with the invalid operation exception (NaN, infinity, out of range) read as none; IEEE 754 leaves the value delivered on invalid to the language, which is where Rust (saturation, NaN to 0) and WGSL (clamp to representable integers, NaN indeterminate) differ. The inexact exception of convertToIntegerExactTowardZero, and every rounding direction other than toward zero for float to integer, are not modelled"⟩,
  ⟨"bitcast_bits", .assumed, s!"the Rust standard library documentation of f32::from_bits and f32::to_bits (a transmutation, with a caveat on the signalling bit of a NaN); {wgslSpec} § 17.2.1 and § 15.7.2",
    "the targets keep every bit of an f32 through a bitcast to u32 and back: in Rust on the platforms tested (vectors include signalling NaNs, negative NaNs and subnormals), in WGSL only for patterns that are not subnormal, infinite or NaN (WGSL may flush a subnormal result to zero and gives an indeterminate value for an infinity or a NaN under the Finite Math Assumption)"⟩,
  ⟨"reference_vectors", .tested, "`generate vectors` (compiled Lean, the definitions of Conversions)",
    s!"{vectorCount} vector lines: {fns.length} functions on {inputs.length} input words each ({edges.length} boundary words, {generatedCount} pseudo-random). Values computed from the definitions that the theorems are about; the vectors are not a further proof"⟩,
  ⟨"prototype_matches_vectors", .tested, "prototype/conversions.rs (hand-written, not generated) through vectors_cpu.rs, with rustc 1.97.1 on x86_64 Linux",
    s!"the prototype, written with Rust's as, try_from, clamp, >> and f32::to_bits/from_bits, gives the output of every one of the {vectorCount} vector lines (0 mismatched). This tests the assumption rust_as_semantics on these inputs, including every boundary value of boundary_values"⟩,
  ⟨"prototype_mutants", .tested, "check.sh: mutated copies of prototype/conversions.rs, each compiled with rustc 1.97.1 on x86_64 Linux and run through vectors_cpu.rs",
    "9 mutated copies each fail vectors_cpu.rs: f32 to i32 through i64 (wrapping instead of saturating), the checked upper bound with <= instead of <, i16 to i32 by zero extension, u16 saturation by masking (wrapping), u32 to f32 rounded toward zero, WGSL's clamp at 2^31 - 1 instead of 2^31 - 128, the Q15.16 floor by / instead of >>, the f32 bitcast through an addition of 0.0, and i32 to f32 through u32"⟩,
  ⟨"gpu_conversions_lavapipe", .tested, "experiments/gpu-conformance/run-conversions.sh (run by hand, not in CI), recorded in experiments/gpu-conformance/records/conversions.json (run of 2026-12-03): prototype/conversions.wgsl (hand-written, not generated) against prototype/conversions.rs",
    "on Mesa lavapipe (mesa-vulkan-drivers 25.2.8-0ubuntu0.24.04.5, adapter \"llvmpipe (LLVM 20.1.2, 256 bits)\", a CPU Vulkan driver) through wgpu 30.0.2, against prototype/conversions.rs compiled by rustc 1.97.1 (release profile) on x86_64 Linux: on 3145 vector words and 4194304 pseudo-random words, the six WGSL functions (i32(x) and u32(x) of an f32, f32(n) of a u32 and an i32, the f32 bitcast round trip, the signed extractBits of 16 bits) gave 0 mismatched words where WGSL determines the value; the integer to f32 conversions gave round to nearest, ties to even, on every word (0, 0, 0 and 0 other neighbours), and the bitcast round trip kept every bit, subnormals and NaN payloads included (0 and 0 differences). An observation of one driver on these inputs; WGSL allows the other neighbour, flushing and indeterminate values, and no theorem is about the WGSL code"⟩,
  ⟨"gpu_out_of_range_lavapipe", .tested, "experiments/gpu-conformance/run-conversions.sh (run by hand, not in CI), recorded in experiments/gpu-conformance/records/conversions.json (run of 2026-12-03), same driver and inputs as gpu_conversions_lavapipe",
    "where WGSL leaves the value open, lavapipe gave, for f32 to i32: +∞ gives 7fffff80 (2^31 - 128, as a finite value above the range is clamped), -∞ gives 80000000, and the NaNs 7fc00000, 7f800001, 7fffffff and ffffffff give 80000000, 80000000, 80000000 and 80000000 (-2^31, where Rust's as gives 0); for f32 to u32: +∞ gives ffffff00, -∞ gives 00000000, and the NaNs give 00000000, 00000000, 00000000 and 00000000. Above the range, 2^31 (4f000000) to i32 gives 7fffff80 and 2^32 (4f800000) to u32 gives ffffff00, the values of the WGSL model. Of the 10900 non-finite pseudo-random words, 0 gave Rust's as value for i32 and 10900 for u32. This is what one driver version did, not a property of WGSL, and Rust's as and this driver disagree on NaN and +∞ to i32"⟩,
  ⟨"prototype_proven", .unknown, "none: prototype/conversions.rs is written by hand, not lowered from the model",
    "no theorem is about the Rust code; it is checked only by the tests above"⟩,
  ⟨"not_covered", .unknown, "none",
    "not proven or not attempted: f16, f64, u64 and i64 and conversions through them; fixed-point formats other than Q15.16 and Q7.8 (rescaling and fixed-point arithmetic are in experiments/fixed-point, not imported here, and no theorem connects the two); conversions under a rounding direction other than those named; the inexact flag of IEEE 754; conversion of decimal text other than the literals of wgsl_spec_examples; the behaviour of WGSL implementations other than the one lavapipe run of gpu_conversions_lavapipe (the WGSL statements are about a model of the specification); the IR of evidentc, which has u32 to f32 and f32 to u32 only, is not extended"⟩
]

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "exact, rounded, checked and bitcast conversions between fixed-width integers, binary32 and the fixed-point format Q15.16, with the conversions of Rust's as, of the WGSL specification and of IEEE 754 convertToIntegerTowardZero kept apart"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors"] =>
    for (name, f) in fns do
      for w in inputs do
        IO.println s!"{name} {hex8 w.toNat} {outText (f w)}"
    pure 0
  | ["manifest"] => IO.println manifest; pure 0
  | _ =>
    IO.eprintln "usage: generate (vectors | manifest)"
    pure 2
