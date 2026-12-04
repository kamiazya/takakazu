import Evidentc.Target.Binary32

/-!
# The `f32` comparison `x < y` on bit patterns, and the interface that adds it

The binary32 interface of the evidentc library (`Evidentc.Binary32Ops`) has no comparison. This
experiment adds one, here, without changing the library: `CmpOps F` is a `Binary32Ops F` with a
comparison `lt`, and `CmpOps.rne` is `Evidentc.Binary32.rne` with `F32Cmp.lt`, IEEE 754
compareQuietLess on bit patterns. It is incubating in this experiment; it would move into the
library only through `docs/placement-policy.md` (a separate pull request with an assessment and
a maintainer's approval).

This module depends on Lean core and evidentc only.
-/

namespace PosterizeF32

open Evidentc Evidentc.Binary32

/-- A binary32 interface with the comparison `x < y` (in `CmpOps.rne`: `F32Cmp.lt`, IEEE 754
compareQuietLess, false when either operand is a NaN, and false on two zeros of either sign). -/
structure CmpOps (F : Type) extends Binary32Ops F where
  lt : F → F → Bool

namespace F32Cmp

/-! ## Comparison

`x < y` rounds nothing, so it is defined once, on bit patterns. -/

/-- `x < y` (IEEE 754 § 5.11 compareQuietLess): false when either operand is a NaN (the two are
unordered), and otherwise the order of the values, in which `-0` and `+0` are equal, so
`lt (zero a) (zero b)` is false for both signs (`F32Cmp.lt_zero_zero`), and `-∞` is below and
`+∞` above every finite value (`F32Cmp.lt_inf_of_isFinite`, `F32Cmp.neg_inf_lt_of_isFinite`).
The order is that of `Evidentc.Binary32.signedUnits`, which extends to the infinities: the units
of `±∞` by the formula for normal values, `2^23 * 2^254`, exceed those of every finite value
(`F32Cmp.units_lt_units_inf`).

Assumed, not proven: Rust's `<` on `f32` computes it on every pair of bit patterns (the standard
library of Rust 1.97.1 documents `PartialOrd for f32` as the IEEE 754 partial order, under which
a NaN is unordered and the two zeros are equal); the #guard tests below compare it with the
build machine's `<` on `Float32` only. WGSL's `<` on `f32` (§ 8.9 Comparison Expressions) is the
comparison of the values; under the Finite Math Assumption (§ 15.7.2) a NaN or an infinite
operand may be an indeterminate value, the sign of a zero may be ignored, which does not change
a comparison, and a subnormal operand may be flushed to zero, which can (`-1e-45 < 0` and
`0 < 1e-45` are true, and false once the subnormal is flushed). -/
def lt (x y : BitVec 32) : Bool :=
  !isNaN x && !isNaN y && decide (signedUnits x < signedUnits y)

theorem lt_of_isNaN_left {x : BitVec 32} (h : isNaN x = true) (y : BitVec 32) : lt x y = false := by
  simp [lt, h]

theorem lt_of_isNaN_right (x : BitVec 32) {y : BitVec 32} (h : isNaN y = true) :
    lt x y = false := by
  simp [lt, h]

/-- Two zeros are equal, whatever their signs: neither is below the other. -/
theorem lt_zero_zero (a b : Bool) : lt (zero a) (zero b) = false := by
  cases a <;> cases b <;> decide

/-- The units of `±∞`, by the formula for normal values, exceed those of every finite value. -/
theorem units_lt_units_inf {x : BitVec 32} (h : isFinite x = true) (neg : Bool) :
    units x < units (inf neg) := by
  have hinf : units (inf neg) = 2 ^ 23 * 2 ^ 254 := by cases neg <;> decide
  rw [hinf]
  have he : expField x < 256 := Nat.mod_lt _ (by decide)
  have hf : fracField x < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have h255 : expField x ≠ 255 := by simpa [isFinite] using h
  unfold units
  split
  · exact Nat.lt_of_lt_of_le hf (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 254))
  · have hp : 2 ^ (expField x - 1) ≤ 2 ^ 253 := Nat.pow_le_pow_right (by decide) (by omega)
    calc (2 ^ 23 + fracField x) * 2 ^ (expField x - 1) ≤ (2 ^ 24 - 1) * 2 ^ 253 :=
          Nat.mul_le_mul (by omega) hp
      _ < 2 ^ 23 * 2 ^ 254 := by decide

/-- `<` is transitive. -/
theorem lt_trans {x y z : BitVec 32} (h₁ : lt x y = true) (h₂ : lt y z = true) : lt x z = true := by
  simp only [lt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h₁ h₂ ⊢
  exact ⟨⟨h₁.1.1, h₂.1.2⟩, Int.lt_trans h₁.2 h₂.2⟩

/-- Every finite value is below `+∞`. -/
theorem lt_inf_of_isFinite {x : BitVec 32} (h : isFinite x = true) : lt x (inf false) = true := by
  have hu := units_lt_units_inf h false
  have hs : signBit (inf false) = false := by decide
  have hn : isNaN (inf false) = false := by decide
  simp only [lt, signedUnits, not_isNaN_of_isFinite h, hn, hs, Bool.not_false, Bool.true_and,
    decide_eq_true_eq, Bool.false_eq_true, if_false]
  split <;> omega

/-- `-∞` is below every finite value. -/
theorem neg_inf_lt_of_isFinite {x : BitVec 32} (h : isFinite x = true) : lt (inf true) x = true := by
  have hu := units_lt_units_inf h true
  have hs : signBit (inf true) = true := by decide
  have hn : isNaN (inf true) = false := by decide
  simp only [lt, signedUnits, not_isNaN_of_isFinite h, hn, hs, Bool.not_false, Bool.true_and,
    decide_eq_true_eq, if_true]
  split <;> omega

/-- Test inputs, a copy of the private list of the tests of `Evidentc.Target.Binary32`: special
values and edge cases, and a deterministic pseudo-random sequence (xorshift32) of bit patterns,
half of them with the exponent field near the middle. -/
def testInputs : List (BitVec 32) :=
  let special : List (BitVec 32) := [0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007FFFFF,
    0x00800000, 0x3F800000, 0xBF800000, 0x3F800001, 0x40400000, 0x7F7FFFFF, 0xFF7FFFFF,
    0x7F800000, 0xFF800000, 0x7FC00000, 0x33800000, 0x4B800000, 0x4B7FFFFF, 0x3EAAAAAB]
  let step (s : BitVec 32) : BitVec 32 :=
    let s := s ^^^ (s <<< 13)
    let s := s ^^^ (s >>> 17)
    s ^^^ (s <<< 5)
  let rec go : Nat → BitVec 32 → List (BitVec 32)
    | 0, _ => []
    | n + 1, s =>
      let t := step s
      let v := if n % 2 = 0 then t else (t &&& 0x80FFFFFF) ||| 0x3C000000
      v :: go n t
  special ++ go 400 0x9E3779B9

-- Comparison: special values (unordered NaN, equal zeros, infinities, subnormals), and
-- agreement with the build machine's `<` on binary32 (`Float32.decLt`) on every ordered pair of
-- the test inputs, 175,561 pairs. A test on these inputs, not a proof.
#guard testInputs.length = 419
#guard lt 0x80000000 0x00000000 = false && lt 0x00000000 0x80000000 = false
#guard lt 0x7FC00000 0x3F800000 = false && lt 0x3F800000 0x7FC00000 = false
#guard lt 0x7FC00000 0x7FC00000 = false && lt 0xFFC00001 0x7F800000 = false
#guard lt 0xFF800000 0x7F800000 && lt 0xFF800000 0xFF7FFFFF && lt 0x7F7FFFFF 0x7F800000
#guard lt 0x7F800000 0x7F800000 = false && lt 0xFF800000 0xFF800000 = false
#guard lt 0xBF800000 0x3F800000 && lt 0x80000001 0x00000000 && lt 0x00000000 0x00000001
#guard lt 0x007FFFFF 0x00800000 && lt 0x3F800000 0x3F800001 && lt 0xBF800001 0xBF800000
#guard testInputs.all fun x => testInputs.all fun y =>
  lt x y == decide (Float32.ofBits (UInt32.ofNat x.toNat) < Float32.ofBits (UInt32.ofNat y.toNat))

end F32Cmp

/-- `Evidentc.Binary32.rne` with the comparison `F32Cmp.lt`. -/
def CmpOps.rne : CmpOps (BitVec 32) := { Binary32.rne with lt := F32Cmp.lt }

end PosterizeF32
