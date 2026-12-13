import TwoSum.Algorithms

/-!
# TwoProd with a fused multiply-add

`fma x y z` is IEEE 754 fusedMultiplyAdd (§ 5.4.1) with round-to-nearest-even on bit patterns:
`x · y + z` computed exactly and rounded once (`Binary32.ofRat`), with the special values of
§ 7.2 and the zero signs of § 6.3. The shared library's model (`Evidentc.Binary32`) has no
fused multiply-add, and the shared IR has none, so it is defined here, for this experiment only.

`twoProdErr a b = fma a b (−(a · b))` is the error term of TwoProd with a fused multiply-add.
`twoProd_exact`: for finite `a`, `b` with a finite product `p = a · b` and
`ulpExp |a| + ulpExp |b| ≥ 149` (in units of `2^-149`; for normal operands with unbiased
exponents `ea`, `eb` this is `ea + eb ≥ −103`, the condition `ea + eb ≥ emin + p − 1` of the
literature, so that the exact product is a multiple of the spacing of its own error), the
error term is finite and `a · b = p + e` exactly. Without the exponent condition the error of
the product may lie below the smallest subnormal and is lost (`needs_exponent`); with `fma`
computed as a rounded product followed by a rounded sum (contraction undone, or an `fma` that
is not fused), the error term is `0` (`unfused_breaks`); a product that overflows has no error
term (`prod_overflow_breaks`).

Searched before writing (AGENTS.md): Lean core, Batteries and mathlib v4.19.0 have no fused
multiply-add model; Flocq (Coq) proves the representability of the error of a product
(`Mult_error.mult_error_FLT`, with the same exponent condition). Rust's `f32::mul_add` is a
fused multiply-add (one rounding, Rust standard library documentation); the shared IR has no
operation for it, so no code is generated for TwoProd here.

This module depends on Lean core and evidentc only.
-/

set_option exponentiation.threshold 512

namespace TwoSum

open Evidentc Evidentc.Binary32

/-- `x · y + z` rounded once to nearest, ties to even (IEEE 754 fusedMultiplyAdd): a NaN if an
operand is a NaN, for `∞ · 0`, and for `∞ − ∞`; an exact zero is `−0` when the signs of `x`
and `y` differ and `z` is `−0` (the sum of two negative zeros, § 6.3), else `+0`. -/
def fma (x y z : BitVec 32) : BitVec 32 :=
  if isNaN x || isNaN y || isNaN z then nan
  else if isInf x || isInf y then
    (if isZero x || isZero y then nan
     else if isInf z && signBit z != (signBit x != signBit y) then nan
     else inf (signBit x != signBit y))
  else if isInf z then z
  else
    let t := signedUnits x * signedUnits y + signedUnits z * ((2 ^ 149 : Nat) : Int)
    if t = 0 then zero ((signBit x != signBit y) && signBit z)
    else ofRat (decide (t < 0)) t.natAbs (2 ^ 149)

/-- TwoProd's error term with a fused multiply-add: `fma(a, b, −(a · b))`. -/
def twoProdErr (a b : BitVec 32) : BitVec 32 := fma a b (neg (mul a b))

/-- The same with the fused multiply-add replaced by a rounded product and a rounded sum. -/
def twoProdUnfused (a b : BitVec 32) : BitVec 32 := add (mul a b) (neg (mul a b))

theorem ofRat_scaled (neg : Bool) (n : Nat) : ofRat neg (n * 2 ^ 149) (2 ^ 149) = ofRat neg n 1 := by
  unfold ofRat
  have := roundMag_mul_right n 1 (2 ^ 149) (Nat.two_pow_pos 149)
  rw [Nat.one_mul] at this
  rw [this]

/-- The signed product of two finite values, with its sign. -/
theorem signedUnits_mul (a b : BitVec 32) :
    signedUnits a * signedUnits b =
      if (signBit a != signBit b) then -((units a * units b : Nat) : Int) else ((units a * units b : Nat) : Int) := by
  unfold signedUnits
  cases signBit a <;> cases signBit b <;> simp [Int.neg_mul, Int.mul_neg]

/-- A finite rounded product, when the exact product is an integer number `X` of units. -/
theorem mul_rn {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true) (X : Int)
    (hX : signedUnits a * signedUnits b = X * ((2 ^ 149 : Nat) : Int))
    (hp : isFinite (mul a b) = true) : signedUnits (mul a b) = rn X := by
  have hs := signedUnits_mul a b
  have hn : units a * units b = X.natAbs * 2 ^ 149 := by
    have := congrArg Int.natAbs hX
    rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_signedUnits, natAbs_signedUnits, Int.natAbs_natCast] at this
    exact this
  have e : mul a b = ofRat (signBit a != signBit b) X.natAbs 1 := by
    have e0 : mul a b = ofRat (signBit a != signBit b) (units a * units b) (2 ^ 149) := by
      simp only [mul, mulWith, not_isNaN_of_isFinite ha, not_isNaN_of_isFinite hb,
        not_isInf_of_isFinite ha, not_isInf_of_isFinite hb, Bool.or_self, Bool.false_eq_true,
        if_false]
    rw [e0, hn, ofRat_scaled]
  rw [e] at hp ⊢
  rw [ofRat_one _ _ hp]
  unfold rn
  by_cases h0 : X = 0
  · subst h0; simp [rnNat_zero]
  · have hpos : 0 < units a * units b := by
      rw [hn]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos 149)
    rw [hs] at hX
    by_cases hsg : (signBit a != signBit b) = true
    · rw [if_pos hsg] at hX
      rw [if_pos hsg, if_pos (by omega)]
    · rw [if_neg hsg] at hX
      rw [if_neg hsg, if_neg (by omega)]

/-- A fused multiply-add with an integer exact product `X` units is the rounding of `X + z`. -/
theorem fma_eq {a b c : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true)
    (hc : isFinite c = true) (X : Int) (hX : signedUnits a * signedUnits b = X * ((2 ^ 149 : Nat) : Int)) :
    fma a b c = roundSum ofRat (X + signedUnits c) ((signBit a != signBit b) && signBit c) := by
  have e1 : signedUnits a * signedUnits b + signedUnits c * ((2 ^ 149 : Nat) : Int) =
      (X + signedUnits c) * ((2 ^ 149 : Nat) : Int) := by rw [hX, Int.add_mul]
  have e2 : (X * ((2 ^ 149 : Nat) : Int) + signedUnits c * ((2 ^ 149 : Nat) : Int)).natAbs =
      (X + signedUnits c).natAbs * 2 ^ 149 := by
    rw [← Int.add_mul, Int.natAbs_mul, Int.natAbs_natCast]
  simp only [fma, not_isNaN_of_isFinite ha, not_isNaN_of_isFinite hb, not_isNaN_of_isFinite hc,
    not_isInf_of_isFinite ha, not_isInf_of_isFinite hb, not_isInf_of_isFinite hc, Bool.or_false,
    Bool.false_eq_true, if_false, hX, roundSum]
  rw [e2, ofRat_scaled]
  have hp : (0 : Int) < ((2 ^ 149 : Nat) : Int) := by have := Nat.two_pow_pos 149; omega
  by_cases h : X + signedUnits c = 0
  · rw [if_pos h, if_pos (by rw [← Int.add_mul, h, Int.zero_mul])]
  · rw [if_neg h, if_neg (by rw [← Int.add_mul]; exact Int.mul_ne_zero h (by omega))]
    congr 1
    rw [decide_eq_decide]
    omega

/-- A magnitude whose rounding is finite is below `2^277` units. -/
theorem lt_of_rnNat_le {n : Nat} (h : rnNat n ≤ maxUnits) : n < 2 ^ 277 := by
  have hmax : maxUnits = (2 ^ 24 - 1) * 2 ^ 253 := rfl
  have hr : Rep (2 ^ 277) := rep_of_dvd (k := 254) (Nat.pow_dvd_pow 2 (by decide)) (by omega)
  have := rnNat_near n (2 ^ 277) hr
  omega

/-- **The error of a product lies on the grid** when the exponents are large enough: for grid
values `A`, `B` with `E A + E B ≥ 149` and the exact product `A · B = X · 2^149`, the error
`X − rn X` lies on the grid; when `rn X` does not overflow, it is at most `2^252` units. -/
theorem prod_err_rep {A B X : Int} (hA : RepI A) (hB : RepI B) (hk : 149 ≤ E A + E B)
    (hX : A * B = X * ((2 ^ 149 : Nat) : Int)) (hfin : rnNat X.natAbs ≤ maxUnits) :
    RepI (X - rn X) ∧ (X - rn X).natAbs ≤ maxUnits := by
  have hn : A.natAbs * B.natAbs = X.natAbs * 2 ^ 149 := by
    have := congrArg Int.natAbs hX
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this
  have hK : E A + E B = (E A + E B - 149) + 149 := by omega
  generalize E A + E B - 149 = K at hK
  -- `2^K` divides `X`.
  have hdX : Dvd2 K X := by
    rw [dvd2_iff]
    have h1 : 2 ^ (E A + E B) ∣ A.natAbs * B.natAbs := by
      rw [Nat.pow_add]; exact Nat.mul_dvd_mul (dvd2_iff.1 (dvd2_of_repI hA)) (dvd2_iff.1 (dvd2_of_repI hB))
    rw [hK, Nat.pow_add, hn] at h1
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos 149) h1
  -- `|X| < 2^(K + 48)`, so the spacing at `X` is at most `2^(K + 24)`.
  have hlt : X.natAbs < 2 ^ (K + 24 + 24) := by
    have h1 : A.natAbs * B.natAbs < 2 ^ (E A + 24) * 2 ^ (E B + 24) :=
      Nat.mul_lt_mul_of_lt_of_lt (lt_E A) (lt_E B)
    rw [← Nat.pow_add, show E A + 24 + (E B + 24) = (K + 24 + 24) + 149 by omega, Nat.pow_add, hn] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  have hEX : E X ≤ K + 24 := ulpExp_le_of_lt hlt
  have h277 := lt_of_rnNat_le hfin
  have hE253 : E X ≤ 253 := ulpExp_le_of_lt (by omega)
  have herr := two_mul_err X
  have hp1 : 2 ^ E X ≤ 2 ^ 253 := Nat.pow_le_pow_right (by decide) hE253
  have hmax : maxUnits = (2 ^ 24 - 1) * 2 ^ 253 := rfl
  refine ⟨?_, by omega⟩
  by_cases h : E X ≤ K
  · rw [rn_of_rep (repI_of_dvd2 (hdX.mono h) (lt_E X)), show X - X = 0 by omega]
    exact repI_zero
  · apply repI_of_dvd2 (hdX.sub ((dvd2_rn X).mono (by omega)))
    have : 2 ^ E X ≤ 2 ^ (K + 24) := Nat.pow_le_pow_right (by decide) hEX
    have e : 2 ^ (K + 24) = 2 * 2 ^ (K + 23) := by
      rw [show K + 24 = (K + 23) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have := Nat.two_pow_pos (K + 23)
    omega

/-- **TwoProd with a fused multiply-add is error-free** under its hypotheses: for finite `a`,
`b` with a finite product `p = a · b` and `ulpExp |a| + ulpExp |b| ≥ 149`, the error term `e`
is finite and `a · b = p + e` exactly (in units of `2^-149`, the exact product is
`signedUnits a · signedUnits b / 2^149`). -/
theorem twoProd_exact {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true)
    (hk : 149 ≤ ulpExp (units a) + ulpExp (units b)) (hp : isFinite (mul a b) = true) :
    isFinite (twoProdErr a b) = true ∧
      signedUnits a * signedUnits b =
        (signedUnits (mul a b) + signedUnits (twoProdErr a b)) * ((2 ^ 149 : Nat) : Int) := by
  have hA := finite_rep ha
  have hB := finite_rep hb
  have hk' : 149 ≤ E (signedUnits a) + E (signedUnits b) := by
    unfold E; rw [natAbs_signedUnits, natAbs_signedUnits]; exact hk
  -- The exact product is an integer number `X` of units.
  have hd : ((2 ^ 149 : Nat) : Int) ∣ signedUnits a * signedUnits b := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul]
    have h1 : 2 ^ (E (signedUnits a) + E (signedUnits b)) ∣
        (signedUnits a).natAbs * (signedUnits b).natAbs := by
      rw [Nat.pow_add]
      exact Nat.mul_dvd_mul (dvd2_iff.1 (dvd2_of_repI hA.1)) (dvd2_iff.1 (dvd2_of_repI hB.1))
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk') h1
  obtain ⟨X, hX0⟩ := hd
  have hX : signedUnits a * signedUnits b = X * ((2 ^ 149 : Nat) : Int) := by
    rw [hX0, Int.mul_comm]
  have hpX := mul_rn ha hb X hX hp
  have hpr := finite_rep hp
  rw [hpX] at hpr
  obtain ⟨he1, he2⟩ := prod_err_rep hA.1 hB.1 hk' hX (by rw [← natAbs_rn]; exact hpr.2)
  have hn : isFinite (neg (mul a b)) = true := by rw [isFinite_neg]; exact hp
  have hsum : X + signedUnits (neg (mul a b)) = X - rn X := by rw [signedUnits_neg, hpX]; omega
  have hfe : isFinite (twoProdErr a b) = true ∧ signedUnits (twoProdErr a b) = X - rn X := by
    unfold twoProdErr
    rw [fma_eq ha hb hn X hX, hsum]
    unfold roundSum
    split
    · rename_i h0; rw [h0]; exact ⟨isFinite_zero _, signedUnits_zero _⟩
    · rename_i h0
      have hf := ofRat_one_finite (decide (X - rn X < 0)) _ he1 he2
      refine ⟨hf, ?_⟩
      rw [ofRat_one _ _ hf]
      have hr : rnNat (X - rn X).natAbs = (X - rn X).natAbs := by
        have := natAbs_rn (X - rn X); rw [rn_of_rep he1] at this; omega
      rw [hr]
      by_cases hneg : X - rn X < 0 <;> simp [hneg] <;> omega
  refine ⟨hfe.1, ?_⟩
  rw [hfe.2, hX, hpX]
  congr 1
  omega

/-- The exact relation of TwoProd, decidable: finite `p` and `e`, and `a · b = p + e`. -/
def HoldsProd (e a b : BitVec 32) : Bool :=
  isFinite (mul a b) && isFinite e &&
    (signedUnits a * signedUnits b == (signedUnits (mul a b) + signedUnits e) * ((2 ^ 149 : Nat) : Int))

/-- Without the exponent condition: `a = b = (1 + 2^-23)·2^-70`, whose product
`(1 + 2^-22 + 2^-46)·2^-140` has an error below the smallest subnormal; the fused multiply-add
returns `0`, and the relation fails. -/
theorem needs_exponent :
    ulpExp (units 0x1C800001) + ulpExp (units 0x1C800001) < 149 ∧
      isFinite (mul 0x1C800001 0x1C800001) = true ∧
      HoldsProd (twoProdErr 0x1C800001 0x1C800001) 0x1C800001 0x1C800001 = false := by
  have h : ulpExp (units 0x1C800001) ≤ 56 := ulpExp_le_of_lt (by decide +kernel)
  refine ⟨by omega, ?_⟩
  decide +kernel

/-- An unfused multiply-add: `a = b = 1 + 2^-23` has the product error `2^-46`; the error
term computed as a rounded product and a rounded sum is `0`. The fused one is exact. -/
theorem unfused_breaks :
    HoldsProd (twoProdUnfused 0x3F800001 0x3F800001) 0x3F800001 0x3F800001 = false ∧
      HoldsProd (twoProdErr 0x3F800001 0x3F800001) 0x3F800001 0x3F800001 = true ∧
      twoProdErr 0x3F800001 0x3F800001 = 0x28800000 := by
  decide +kernel

/-- An overflowing product (`2^64 · 2^64`): no finite error term. -/
theorem prod_overflow_breaks :
    isFinite (mul 0x5F800000 0x5F800000) = false ∧ isFinite (twoProdErr 0x5F800000 0x5F800000) = false := by
  decide +kernel

end TwoSum
