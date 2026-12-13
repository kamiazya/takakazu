import Binary32Real.Full

/-!
# Exact operations, truncation, conversion to `u32` and bit cast over ℝ

The real values of the operations of `Evidentc.Binary32` that round nothing:

* an exact operation (`Binary32.mulExact`, `Binary32.addExact`, `Binary32.subExact`, whose
  exact result is a finite binary32 value) gives that result exactly (`mul_exact`, `add_exact`,
  `sub_exact`), from the general `ofRat_exactRat`;
* `Binary32.trunc` and `Binary32.toU32` of a finite positive `x` are `⌊x⌋`, as a binary32 value
  and as a `u32` word (`trunc_of_pos`, `toU32_of_pos`, `toReal_ofRat_nat`, `floor_units`);
* the word `n << 23`, for a biased exponent `1 ≤ n ≤ 254`, read by `Binary32.ofBits`, is `2^n`
  divided by `2^127` (`ofBits_shift`).

`Binary32.mulExact` and its siblings are decided by the kernel on concrete operands, so a model
can prove that given operations are exact by `decide`, and get their real values here.

Searched before writing (AGENTS.md): as for `Binary32Real.Basic`; mathlib v4.19.0 has no
binary32 encoding, and `Nat.floor` and `Int.floor` (`Mathlib/Algebra/Order/Floor.lean`) are
used for `⌊x⌋`.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace Binary32Real

open Evidentc Evidentc.Binary32

/-- A positive value has the sign bit clear. -/
theorem signBit_of_pos (x : BitVec 32) (h : 0 < toReal x) : signBit x = false := by
  cases hb : signBit x
  · rfl
  · exfalso
    have : toReal x ≤ 0 := by
      rw [toReal_eq, hb]; unfold sgn
      simp only [if_true, neg_one_mul, Left.neg_nonpos_iff]
      positivity
    linarith

/-- With the sign bit clear, the value is its units times `2^-149`. -/
theorem toReal_of_signBit (x : BitVec 32) (h : signBit x = false) :
    toReal x = (units x : ℝ) / 2 ^ 149 := by
  rw [toReal_eq, h]; simp [sgn]

/-- The bits `signed neg b`, for `b < 2^31`, have the sign `neg` and the units of `b`. -/
theorem signed_units (neg : Bool) (b : ℕ) (hb : b < 2 ^ 31) :
    units (signed neg b) = units (BitVec.ofNat 32 b) ∧ signBit (signed neg b) = neg ∧
      expField (signed neg b) = b / 2 ^ 23 % 2 ^ 8 := by
  have ht := signed_toNat neg b hb
  have hb' : (BitVec.ofNat 32 b).toNat = b := by
    rw [BitVec.toNat_ofNat]; omega
  have hE : expField (signed neg b) = expField (BitVec.ofNat 32 b) := by
    unfold expField; rw [ht, hb']; split <;> omega
  have hF : fracField (signed neg b) = fracField (BitVec.ofNat 32 b) := by
    unfold fracField; rw [ht, hb']; split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · unfold units; rw [hE, hF]
  · unfold signBit; rw [ht]; split <;> simp_all
  · rw [hE]; unfold expField; rw [hb']

/-- **An exact `ofRat`**: when `p / q` units is a finite binary32 value (`exactRat`), `ofRat`
gives it, with its sign. -/
theorem ofRat_exactRat (neg : Bool) (p q : ℕ) (hq : 0 < q) (h : exactRat p q = true) :
    isFinite (ofRat neg p q) = true ∧
      toReal (ofRat neg p q) = sgn neg * ((p : ℝ) / q / 2 ^ 149) := by
  simp only [exactRat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hlt, hu⟩ := h
  have hb : roundMag p q < 2 ^ 31 := by simp only [infMag] at hlt; omega
  obtain ⟨hu', hs, hE⟩ := signed_units neg (roundMag p q) hb
  have hz : ofRat neg p q = signed neg (roundMag p q) := rfl
  rw [hz]
  refine ⟨?_, ?_⟩
  · simp only [isFinite, hE, bne_iff_ne, ne_eq]
    simp only [infMag] at hlt
    omega
  · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have huR : (units (BitVec.ofNat 32 (roundMag p q)) : ℝ) * q = p := by exact_mod_cast hu
    rw [toReal_eq, hs, hu', ← huR]
    field_simp

/-- **An exact `*`**: when `mulExact x y`, `x * y` is finite and is the exact product. -/
theorem mul_exact (x y : BitVec 32) (h : mulExact x y = true) :
    isFinite (mul x y) = true ∧ toReal (mul x y) = toReal x * toReal y := by
  simp only [mulExact, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, hs⟩ := h
  have e : mul x y = ofRat (signBit x != signBit y) (units x * units y) (2 ^ 149) := by
    simp [mul, mulWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
      not_isInf_of_isFinite hx, not_isInf_of_isFinite hy]
  obtain ⟨hf, hv⟩ := ofRat_exactRat (signBit x != signBit y) _ _ (by positivity) hs
  rw [e]
  refine ⟨hf, ?_⟩
  rw [hv, toReal_eq, toReal_eq]; unfold sgn
  cases signBit x <;> cases signBit y <;> simp <;> ring

/-- **An exact `+`**: when `addExact x y`, `x + y` is finite and is the exact sum. -/
theorem add_exact (x y : BitVec 32) (h : addExact x y = true) :
    isFinite (add x y) = true ∧ toReal (add x y) = toReal x + toReal y := by
  simp only [addExact, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, hs⟩ := h
  set S := signedUnits x + signedUnits y with hS
  have hsum : toReal x + toReal y = (S : ℝ) / 2 ^ 149 := by
    unfold toReal; rw [hS]; push_cast; ring
  by_cases hS0 : S = 0
  · have e : add x y = zero (signBit x && signBit y) := by
      simp only [add, addWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
        not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, Bool.false_or, Bool.false_eq_true,
        if_false, roundSum, ← hS, if_pos hS0]
    rw [e, hsum, hS0, toReal_zero]
    exact ⟨isFinite_zero _, by simp⟩
  · rw [if_neg hS0] at hs
    have e : add x y = ofRat (decide (S < 0)) S.natAbs 1 := by
      simp only [add, addWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
        not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, Bool.false_or, Bool.false_eq_true,
        if_false, roundSum, ← hS, if_neg hS0]
    obtain ⟨hf, hv⟩ := ofRat_exactRat (decide (S < 0)) _ _ (by norm_num) hs
    rw [e]
    refine ⟨hf, ?_⟩
    rw [hv, hsum, Nat.cast_natAbs]; unfold sgn
    by_cases hneg : S < 0
    · simp [hneg, abs_of_neg hneg]; ring
    · simp [hneg, abs_of_nonneg (not_lt.1 hneg)]

/-- **An exact `-`**: when `subExact x y`, `x - y` is finite and is the exact difference. -/
theorem sub_exact (x y : BitVec 32) (h : subExact x y = true) :
    isFinite (sub x y) = true ∧ toReal (sub x y) = toReal x - toReal y := by
  have e : sub x y = add x (neg y) := rfl
  obtain ⟨hf, hv⟩ := add_exact x (neg y) h
  rw [e]
  exact ⟨hf, by rw [hv, toReal_neg]; ring⟩

/-- For a finite `x ≥ +0`, `trunc x` is the integer `⌊units x / 2^149⌋` (`floor_units`), with
the sign bit clear. -/
theorem trunc_of_pos (x : BitVec 32) (hx : isFinite x = true) (hs : signBit x = false) :
    trunc x = ofRat false (units x / 2 ^ 149 * 2 ^ 149) 1 := by
  simp [trunc, not_isNaN_of_isFinite hx, not_isInf_of_isFinite hx, hs]

/-- For a finite `x ≥ +0` below `2^32`, `toU32 x` is the same integer as a `u32` word. -/
theorem toU32_of_pos (x : BitVec 32) (hx : isFinite x = true) (hs : signBit x = false)
    (hlt : units x < 2 ^ 181) : toU32 x = some (BitVec.ofNat 32 (units x / 2 ^ 149)) := by
  unfold toU32
  rw [if_neg (by simp [hx]), if_neg (by simp [hs]), if_pos hlt]

/-- The integer `n` in `[1, 2^24)`, as a binary32 value: exactly `n`. -/
theorem toReal_ofRat_nat (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 2 ^ 24) :
    isFinite (ofRat false (n * 2 ^ 149) 1) = true ∧ toReal (ofRat false (n * 2 ^ 149) 1) = n := by
  obtain ⟨hf, -, hv⟩ := ofRat_exact false (n * 2 ^ 149) 1 (by norm_num)
    (by nlinarith [Nat.one_le_two_pow (n := 149)])
    (by rw [show 2 ^ 173 * 1 = 2 ^ 24 * 2 ^ 149 by norm_num]
        exact Nat.mul_lt_mul_of_pos_right h2 (by positivity))
    (by simp)
  refine ⟨hf, ?_⟩
  rw [hv]; unfold sgn
  have : (2 : ℝ) ^ 149 ≠ 0 := by positivity
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, div_one]
  field_simp

/-- `units x / 2^149` is `⌊x⌋` for `x ≥ 0`: it is at most `x`, and `x` is below its successor. -/
theorem floor_units (x : BitVec 32) (hs : signBit x = false) :
    ((units x / 2 ^ 149 : ℕ) : ℝ) ≤ toReal x ∧ toReal x < (units x / 2 ^ 149 : ℕ) + 1 := by
  rw [toReal_of_signBit x hs]
  have h1 := Nat.div_mul_le_self (units x) (2 ^ 149)
  have h2 := Nat.lt_div_mul_add (a := units x) (b := 2 ^ 149) (by positivity)
  have p : (0 : ℝ) < 2 ^ 149 := by positivity
  constructor
  · rw [le_div_iff₀ p]; exact_mod_cast h1
  · rw [div_lt_iff₀ p]
    have : ((units x : ℕ) : ℝ) < ((units x / 2 ^ 149 * 2 ^ 149 + 2 ^ 149 : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at this; linarith

/-- The word `n << 23`, for `1 ≤ n ≤ 254`, is a normal number: `ofBits` reads it, and its value
is `2^n / 2^127` (biased exponent `n`, trailing significand `0`). -/
theorem ofBits_shift (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 254) :
    ofBits (BitVec.ofNat 32 n <<< 23) = some (BitVec.ofNat 32 n <<< 23) ∧
      isFinite (BitVec.ofNat 32 n <<< 23) = true ∧
      toReal (BitVec.ofNat 32 n <<< 23) = 2 ^ n / 2 ^ 127 := by
  have ht : (BitVec.ofNat 32 n <<< 23).toNat = n * 2 ^ 23 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
    exact Nat.mod_eq_of_lt (by omega)
  have hE : expField (BitVec.ofNat 32 n <<< 23) = n := by unfold expField; rw [ht]; omega
  have hF : fracField (BitVec.ofNat 32 n <<< 23) = 0 := by unfold fracField; rw [ht]; omega
  have hs : signBit (BitVec.ofNat 32 n <<< 23) = false := by
    unfold signBit; rw [ht]; simp only [decide_eq_false_iff_not, not_le]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [ofBits, isNormal, hE, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
    rw [if_pos (by omega)]
  · simp only [isFinite, hE, bne_iff_ne, ne_eq]; omega
  · rw [toReal_of_signBit _ hs]
    unfold units
    rw [hE, hF, if_neg (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, add_zero]
    push_cast
    field_simp
    ring

end Binary32Real
