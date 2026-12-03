import Evidentc.Target.Binary32
import TwoSum.Round

/-!
# From the bit-level binary32 model to the integer grid

`Evidentc.Binary32.add` and `Evidentc.Binary32.sub` (round to nearest, ties to even, on bit
patterns) read on finite operands as the integer rounding `TwoSum.rn` of the exact sum in units
of `2^-149` (`add_rn`, `sub_rn`), as long as the result is finite; and an exact sum that lies on
the grid and does not exceed the largest finite value gives a finite result equal to it
(`add_exact`, `sub_exact`). Every finite value lies on the grid (`finite_rep`).

Searched before writing (AGENTS.md): `experiments/binary32-real` (`Binary32Real.signed_spec`,
`Binary32Real.neg_toNat`, `Binary32Real.expField_neg`) proves the decoding of rounded bits and
the effect of negation, but over mathlib; this experiment depends on Lean core and evidentc
only, so the decoding lemmas below are restated in Lean core (`signed_toNat` and `neg_toNat`
follow those proofs).

This module depends on Lean core and evidentc only.
-/

namespace TwoSum

open Evidentc Evidentc.Binary32

/-! ## Decoding -/

theorem signed_toNat (neg : Bool) (mag : Nat) (h : mag < 2 ^ 31) :
    (signed neg mag).toNat = if neg then 2 ^ 31 + mag else mag := by
  unfold signed
  split <;> simp only [BitVec.toNat_ofNat] <;> omega

/-- The bits `s · 2^23 + m` below those of infinity, with `m ≤ 2^24` and `2^23 ≤ m` unless
`s = 0`, are a finite value of `m · 2^s` units with the sign `neg`. -/
theorem decode (neg : Bool) (s m : Nat) (hm : m ≤ 2 ^ 24) (hlow : 0 < s → 2 ^ 23 ≤ m)
    (hlt : s * 2 ^ 23 + m < infMag) :
    isFinite (signed neg (s * 2 ^ 23 + m)) = true ∧
      units (signed neg (s * 2 ^ 23 + m)) = m * 2 ^ s ∧
      signBit (signed neg (s * 2 ^ 23 + m)) = neg := by
  have hinf : infMag = 255 * 2 ^ 23 := rfl
  have ht := signed_toNat neg (s * 2 ^ 23 + m) (by omega)
  have hE : expField (signed neg (s * 2 ^ 23 + m)) = (s * 2 ^ 23 + m) / 2 ^ 23 := by
    unfold expField; rw [ht]; split <;> omega
  have hF : fracField (signed neg (s * 2 ^ 23 + m)) = (s * 2 ^ 23 + m) % 2 ^ 23 := by
    unfold fracField; rw [ht]; split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [isFinite, hE, bne_iff_ne, ne_eq]; omega
  · unfold units
    rw [hE, hF]
    rcases Nat.lt_or_ge m (2 ^ 23) with h | h
    · have hs : s = 0 := by
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · exact h0
        · have := hlow h0; omega
      subst hs
      rw [if_pos (by omega)]
      simp only [Nat.pow_zero, Nat.mul_one]
      omega
    · rcases Nat.lt_or_ge m (2 ^ 24) with h' | h'
      · have e1 : (s * 2 ^ 23 + m) / 2 ^ 23 = s + 1 := by omega
        have e2 : (s * 2 ^ 23 + m) % 2 ^ 23 = m - 2 ^ 23 := by omega
        rw [e1, e2, if_neg (by omega), show 2 ^ 23 + (m - 2 ^ 23) = m by omega]
        simp
      · have hm' : m = 2 ^ 24 := by omega
        subst hm'
        have e1 : (s * 2 ^ 23 + 2 ^ 24) / 2 ^ 23 = s + 2 := by omega
        have e2 : (s * 2 ^ 23 + 2 ^ 24) % 2 ^ 23 = 0 := by omega
        rw [e1, e2, if_neg (by omega), show s + 2 - 1 = s + 1 by omega, Nat.pow_succ]
        omega
  · unfold signBit; rw [ht]; cases neg <;> simp <;> omega

theorem isFinite_signed_infMag (neg : Bool) : isFinite (signed neg infMag) = false := by
  cases neg <;> decide

theorem rnQuot_bounds (n : Nat) : rnQuot n ≤ 2 ^ 24 ∧ (0 < ulpExp n → 2 ^ 23 ≤ rnQuot n) := by
  have hd : 0 < 2 ^ ulpExp n := Nat.two_pow_pos _
  have hlt := lt_pow_ulpExp n
  have hq : n / 2 ^ ulpExp n < 2 ^ 24 := by
    rw [Nat.div_lt_iff_lt_mul hd, ← Nat.pow_add, Nat.add_comm]; exact hlt
  have hq' : 0 < ulpExp n → 2 ^ 23 ≤ n / 2 ^ ulpExp n := fun h => by
    rw [Nat.le_div_iff_mul_le hd, ← Nat.pow_add, Nat.add_comm]; exact pow_ulpExp_le h
  unfold rnQuot; dsimp only
  split <;> omega

/-- `Binary32.roundMag n 1` (an integer number of units) is `ulpExp n · 2^23 + rnQuot n`,
or the bits of infinity. -/
theorem roundMag_one (n : Nat) : roundMag n 1 = min (ulpExp n * 2 ^ 23 + rnQuot n) infMag := by
  unfold roundMag rnQuot ulpExp
  simp only [Nat.div_one, Nat.one_mul, log2_eq]

/-- A finite `ofRat neg n 1` is `rnNat n` units with the sign `neg`. -/
theorem ofRat_one (neg : Bool) (n : Nat) (hf : isFinite (ofRat neg n 1) = true) :
    signedUnits (ofRat neg n 1) = if neg then -((rnNat n : Nat) : Int) else (rnNat n : Int) := by
  obtain ⟨hb, hlow⟩ := rnQuot_bounds n
  unfold ofRat at *
  rw [roundMag_one] at *
  by_cases h : ulpExp n * 2 ^ 23 + rnQuot n < infMag
  · rw [Nat.min_eq_left (Nat.le_of_lt h)]
    obtain ⟨-, hu, hs⟩ := decode neg (ulpExp n) (rnQuot n) hb hlow h
    unfold signedUnits
    rw [hu, hs, rnNat]
  · rw [Nat.min_eq_right (by omega), isFinite_signed_infMag] at hf
    cases hf

/-- A grid value up to the largest finite value rounds to a finite value. -/
theorem ofRat_one_finite (neg : Bool) (n : Nat) (hr : Rep n) (hb : n ≤ maxUnits) :
    isFinite (ofRat neg n 1) = true := by
  obtain ⟨hq, hlow⟩ := rnQuot_bounds n
  have hrn : rnNat n = n := by have := rnNat_near n n hr; omega
  have hmax : maxUnits = (2 ^ 24 - 1) * 2 ^ 253 := rfl
  have hs : ulpExp n ≤ 253 := ulpExp_le_of_lt (by omega)
  have hlt : ulpExp n * 2 ^ 23 + rnQuot n < infMag := by
    have hinf : infMag = 255 * 2 ^ 23 := rfl
    rcases Nat.lt_or_ge (ulpExp n) 253 with h | h
    · omega
    · have h253 : ulpExp n = 253 := by omega
      unfold rnNat at hrn
      rw [h253] at hrn
      have : rnQuot n ≤ 2 ^ 24 - 1 :=
        Nat.le_of_mul_le_mul_right (by rw [hrn]; omega) (Nat.two_pow_pos 253)
      omega
  unfold ofRat
  rw [roundMag_one, Nat.min_eq_left (Nat.le_of_lt hlt)]
  exact (decode neg _ _ hq hlow hlt).1

/-- Every finite value lies on the grid, at most `maxUnits` in magnitude. -/
theorem finite_rep {x : BitVec 32} (hx : isFinite x = true) :
    RepI (signedUnits x) ∧ (signedUnits x).natAbs ≤ maxUnits := by
  have habs : (signedUnits x).natAbs = units x := by unfold signedUnits; split <;> simp
  unfold RepI
  rw [habs]
  have hE : expField x < 256 := by unfold expField; omega
  simp only [isFinite, bne_iff_ne, ne_eq] at hx
  have hT : fracField x < 2 ^ 23 := by unfold fracField; omega
  have hmax : maxUnits = (2 ^ 24 - 1) * 2 ^ 253 := rfl
  unfold units
  split
  · exact ⟨rep_of_lt (by omega), by omega⟩
  · refine ⟨rep_of_dvd (k := expField x - 1) (Nat.dvd_mul_left _ _) ?_, ?_⟩
    · rw [Nat.pow_add, Nat.mul_comm (2 ^ (expField x - 1))]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    · rw [hmax]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## Negation -/

theorem neg_toNat (x : BitVec 32) : (neg x).toNat = (x.toNat + 2 ^ 31) % 2 ^ 32 := by
  unfold neg
  rw [BitVec.toNat_xor]
  have hx := x.isLt
  obtain ⟨b, a, ha, hb, hxe⟩ : ∃ b a, a < 2 ^ 31 ∧ b < 2 ∧ x.toNat = 2 ^ 31 * b + a :=
    ⟨x.toNat / 2 ^ 31, x.toNat % 2 ^ 31, Nat.mod_lt _ (by decide), by omega, by omega⟩
  have hr : (x.toNat + 2 ^ 31) % 2 ^ 32 = 2 ^ 31 * (1 - b) + a := by omega
  rw [hr, hxe]
  apply Nat.eq_of_testBit_eq
  intro i
  have hc : BitVec.toNat (2147483648 : BitVec 32) = 2 ^ 31 := by decide
  rw [hc, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow]
  split
  · have : ¬ 31 = i := by omega
    simp [this]
  · rcases Nat.lt_or_ge 31 i with h | h
    · have hi : i - 31 ≠ 0 := by omega
      have h31 : ¬ 31 = i := by omega
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
        simp [Nat.testBit, hi, h31, Nat.shiftRight_eq_div_pow] <;>
        rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow hi)] <;> simp
    · have : i = 31 := by omega
      subst this; rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp

theorem expField_neg (x : BitVec 32) : expField (neg x) = expField x := by
  have := x.isLt; unfold expField; rw [neg_toNat]; omega

theorem isFinite_neg (x : BitVec 32) : isFinite (neg x) = isFinite x := by
  simp only [isFinite, expField_neg]

theorem signedUnits_neg (x : BitVec 32) : signedUnits (neg x) = -signedUnits x := by
  have := x.isLt
  have hu : units (neg x) = units x := by
    have he := expField_neg x
    have hf : fracField (neg x) = fracField x := by unfold fracField; rw [neg_toNat]; omega
    unfold units; rw [he, hf]
  have hs : signBit (neg x) = !signBit x := by
    unfold signBit; rw [neg_toNat]
    by_cases h : 2 ^ 31 ≤ x.toNat
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
  unfold signedUnits
  rw [hu, hs]
  cases signBit x <;> simp

/-! ## Addition and subtraction -/

theorem add_eq {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true) :
    add x y = roundSum ofRat (signedUnits x + signedUnits y) (signBit x && signBit y) := by
  simp [add, addWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
    not_isInf_of_isFinite hx, not_isInf_of_isFinite hy]

theorem signedUnits_zero (b : Bool) : signedUnits (zero b) = 0 := by cases b <;> decide

theorem isFinite_zero (b : Bool) : isFinite (zero b) = true := by cases b <;> decide

/-- **A finite sum is the rounded exact sum.** -/
theorem add_rn {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true)
    (hs : isFinite (add x y) = true) : signedUnits (add x y) = rn (signedUnits x + signedUnits y) := by
  rw [add_eq hx hy] at *
  unfold roundSum at *
  split
  · rename_i h; rw [h, signedUnits_zero, rn_zero]
  · rename_i h
    rw [if_neg h] at hs
    rw [ofRat_one _ _ hs]
    unfold rn
    by_cases hn : signedUnits x + signedUnits y < 0
    · simp [hn]
    · simp [hn]

/-- **An exact sum is computed exactly**: if the exact sum lies on the grid and does not
exceed the largest finite value, the result is finite and equal to it. -/
theorem add_exact {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true)
    (hr : RepI (signedUnits x + signedUnits y)) (hb : (signedUnits x + signedUnits y).natAbs ≤ maxUnits) :
    isFinite (add x y) = true ∧ signedUnits (add x y) = signedUnits x + signedUnits y := by
  have hf : isFinite (add x y) = true := by
    rw [add_eq hx hy]
    unfold roundSum
    split
    · exact isFinite_zero _
    · exact ofRat_one_finite _ _ hr hb
  exact ⟨hf, by rw [add_rn hx hy hf, rn_of_rep hr]⟩

theorem sub_eq (x y : BitVec 32) : sub x y = add x (neg y) := rfl

theorem sub_rn {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true)
    (hs : isFinite (sub x y) = true) : signedUnits (sub x y) = rn (signedUnits x - signedUnits y) := by
  rw [sub_eq] at *
  rw [add_rn hx (by rw [isFinite_neg]; exact hy) hs, signedUnits_neg, Int.sub_eq_add_neg]

theorem sub_exact {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true)
    (hr : RepI (signedUnits x - signedUnits y)) (hb : (signedUnits x - signedUnits y).natAbs ≤ maxUnits) :
    isFinite (sub x y) = true ∧ signedUnits (sub x y) = signedUnits x - signedUnits y := by
  rw [sub_eq]
  have e : signedUnits x - signedUnits y = signedUnits x + signedUnits (neg y) := by
    rw [signedUnits_neg]; omega
  rw [e] at hr hb ⊢
  exact add_exact hx (by rw [isFinite_neg]; exact hy) hr hb

end TwoSum
