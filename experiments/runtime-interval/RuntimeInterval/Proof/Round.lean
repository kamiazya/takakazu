import RuntimeInterval.Defs
import Binary32Real.Basic
import Binary32Real.Convert

/-!
# Directed rounding bounds the exact value

`down` (rounding toward `-∞`) gives a value at most the exact one, or `-∞`; `up` (rounding toward
`+∞`) gives a value at least the exact one, or `+∞` (`down_loOk`, `up_hiOk`). The bounds are
stated with `LoOk` and `HiOk`, the two halves of membership in an interval: `LoOk lo x` says that
`lo` is a lower bound of the real number `x` (`lo = -∞`, or `lo` is finite and at most `x`).

Bit patterns are read as real numbers by `Binary32Real.toReal` (experiments/binary32-real).

Searched before writing (AGENTS.md): Lean core v4.19.0, `Evidentc.Binary32` and
`Binary32Real` have rounding to nearest only; mathlib v4.19.0 has `Int.floor` and `Int.ceil`
(rounding to integers, `Mathlib/Algebra/Order/Floor.lean`) and no rounding to a floating point
format in a direction (`Mathlib/Data/FP/Basic.lean` has unsafe definitions only). The proofs
below use the core `Nat.log2` lemmas, as `Binary32Real.roundMag_spec` does.
-/

set_option exponentiation.threshold 512

namespace RuntimeInterval

open Evidentc Evidentc.Binary32 Binary32Real

/-- `lo` bounds `x` from below: `lo = -∞`, or `lo` is finite and `toReal lo ≤ x`. -/
def LoOk (lo : BitVec 32) (x : ℝ) : Prop := lo = negInf ∨ (isFinite lo = true ∧ toReal lo ≤ x)

/-- `hi` bounds `x` from above: `hi = +∞`, or `hi` is finite and `x ≤ toReal hi`. -/
def HiOk (hi : BitVec 32) (x : ℝ) : Prop := hi = posInf ∨ (isFinite hi = true ∧ x ≤ toReal hi)

theorem LoOk.mono {lo : BitVec 32} {s t : ℝ} (h : LoOk lo s) (hst : s ≤ t) : LoOk lo t := by
  rcases h with h | ⟨hf, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hf, le_trans h hst⟩

theorem HiOk.mono {hi : BitVec 32} {s t : ℝ} (h : HiOk hi s) (hts : t ≤ s) : HiOk hi t := by
  rcases h with h | ⟨hf, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hf, le_trans hts h⟩

/-! ## The encoding of a magnitude -/

/-- The bits `s · 2^23 + m`, below the bits of `+∞`, with `m ≤ 2^24` and either `s = 0` or
`2^23 ≤ m`, have the magnitude `m · 2^s` units. -/
theorem units_enc (s m : ℕ) (hm : m ≤ 2 ^ 24) (hs : s = 0 ∨ 2 ^ 23 ≤ m)
    (hlt : s * 2 ^ 23 + m < infMag) : units (BitVec.ofNat 32 (s * 2 ^ 23 + m)) = m * 2 ^ s := by
  simp only [infMag] at hlt
  have ht : (BitVec.ofNat 32 (s * 2 ^ 23 + m)).toNat = s * 2 ^ 23 + m := by
    rw [BitVec.toNat_ofNat]; omega
  unfold units expField fracField
  rw [ht]
  rcases Nat.lt_or_ge m (2 ^ 23) with h1 | h1
  · have hs0 : s = 0 := by omega
    subst hs0
    have e1 : (0 * 2 ^ 23 + m) / 2 ^ 23 % 2 ^ 8 = 0 := by omega
    rw [e1, if_pos rfl]; omega
  · rcases Nat.lt_or_ge m (2 ^ 24) with h2 | h2
    · have e1 : (s * 2 ^ 23 + m) / 2 ^ 23 % 2 ^ 8 = s + 1 := by omega
      have e2 : (s * 2 ^ 23 + m) % 2 ^ 23 = m - 2 ^ 23 := by omega
      rw [e1, e2, if_neg (by omega), show 2 ^ 23 + (m - 2 ^ 23) = m by omega]
      simp
    · have hm' : m = 2 ^ 24 := by omega
      subst hm'
      have e1 : (s * 2 ^ 23 + 2 ^ 24) / 2 ^ 23 % 2 ^ 8 = s + 2 := by omega
      have e2 : (s * 2 ^ 23 + 2 ^ 24) % 2 ^ 23 = 0 := by omega
      rw [e1, e2, if_neg (by omega), show s + 2 - 1 = s + 1 by omega, pow_succ]
      ring

/-- The spacing exponent and the truncated and rounded-up quotients of `p / q` units by the
spacing: both quotients are at most `2^24`, at least `2^23` unless `s = 0`, and they bracket
`p`. -/
theorem quot_spec (p q : ℕ) (hq : 0 < q) :
    let s := shift p q
    let d := q * 2 ^ s
    p / d < 2 ^ 24 ∧ (s = 0 ∨ 2 ^ 23 ≤ p / d) ∧ (p / d) * d ≤ p ∧
      (p + d - 1) / d ≤ 2 ^ 24 ∧ p / d ≤ (p + d - 1) / d ∧ p ≤ (p + d - 1) / d * d := by
  intro s d
  have hd : 0 < d := Nat.mul_pos hq (Nat.two_pow_pos _)
  have hdiv : p / d = p / q / 2 ^ s := by
    show p / (q * 2 ^ s) = _
    rw [Nat.div_div_eq_div_mul]
  have hs_def : s = log2 (p / q) - 23 := rfl
  rw [log2_eq] at hs_def
  have hlo : p / d < 2 ^ 24 ∧ (s = 0 ∨ 2 ^ 23 ≤ p / d) := by
    rw [hdiv]
    rcases Nat.lt_or_ge (p / q) (2 ^ 24) with h | h
    · have hL : (p / q).log2 ≤ 23 := by
        rcases Nat.eq_zero_or_pos (p / q) with h0 | h0
        · rw [h0]; simp
        · exact Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).2 h)
      have hs0 : s = 0 := by omega
      rw [hs0]; simp only [pow_zero, Nat.div_one]
      refine ⟨h, ?_⟩; simp
    · have hN0 : p / q ≠ 0 := by omega
      have hL1 : 24 ≤ (p / q).log2 := (Nat.le_log2 hN0).2 h
      have hLlo : 2 ^ (p / q).log2 ≤ p / q := Nat.log2_self_le hN0
      have hLhi : p / q < 2 ^ ((p / q).log2 + 1) := Nat.lt_log2_self
      have hLs : (p / q).log2 = s + 23 := by omega
      rw [hLs] at hLlo hLhi
      have h2s : 0 < 2 ^ s := Nat.two_pow_pos s
      constructor
      · apply (Nat.div_lt_iff_lt_mul h2s).2
        rw [show s + 23 + 1 = 24 + s by omega, pow_add] at hLhi
        exact hLhi
      · right
        apply (Nat.le_div_iff_mul_le h2s).2
        rw [show s + 23 = 23 + s by omega, pow_add] at hLlo
        exact hLlo
  obtain ⟨h1, h2⟩ := hlo
  have h3 : (p / d) * d ≤ p := Nat.div_mul_le_self p d
  have h4 : p < (p / d + 1) * d := by
    have := Nat.lt_div_mul_add (a := p) hd
    rw [Nat.add_mul, one_mul]; exact this
  have hc1 : p ≤ (p + d - 1) / d * d := by
    have := Nat.lt_div_mul_add (a := p + d - 1) hd
    omega
  have hc2 : (p + d - 1) / d ≤ p / d + 1 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hd).2
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul]
    have := Nat.lt_div_mul_add (a := p) hd
    omega
  have hc3 : p / d ≤ (p + d - 1) / d := Nat.div_le_div_right (by omega)
  have hc4 : (p + d - 1) / d ≤ 2 ^ 24 := by omega
  exact ⟨h1, h2, h3, hc4, hc3, hc1⟩

/-- The largest finite magnitude is `maxUnits` units, below `2^277`. -/
theorem units_maxMag : units (BitVec.ofNat 32 maxMag) = maxUnits := by decide

theorem maxUnits_lt : maxUnits < 2 ^ 23 * 2 ^ 254 := by unfold maxUnits; norm_num

/-- Rounding toward zero: a finite magnitude, at most `p / q` units. -/
theorem magDown_spec (p q : ℕ) (hq : 0 < q) :
    magDown p q ≤ maxMag ∧ units (BitVec.ofNat 32 (magDown p q)) * q ≤ p := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := quot_spec p q hq
  set s := shift p q
  set d := q * 2 ^ s
  have hmd : magDown p q = min (s * 2 ^ 23 + p / d) maxMag := rfl
  refine ⟨by rw [hmd]; exact min_le_right _ _, ?_⟩
  rcases le_or_lt (s * 2 ^ 23 + p / d) maxMag with hle | hgt
  · rw [hmd, min_eq_left hle, units_enc s (p / d) (by omega) h2 (by simp only [maxMag] at hle; simp only [infMag]; omega)]
    calc p / d * 2 ^ s * q = p / d * d := by rw [show d = q * 2 ^ s from rfl]; ring
      _ ≤ p := h3
  · rw [hmd, min_eq_right hgt.le, units_maxMag]
    simp only [maxMag] at hgt
    have hs : 254 ≤ s := by rcases h2 with h2 | h2 <;> omega
    have hs0 : 2 ^ 23 ≤ p / d := by rcases h2 with h2 | h2 <;> omega
    have hpow : 2 ^ 254 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    have hm : maxUnits ≤ p / d * 2 ^ s :=
      le_trans maxUnits_lt.le (Nat.mul_le_mul hs0 hpow)
    calc maxUnits * q ≤ p / d * 2 ^ s * q := Nat.mul_le_mul_right q hm
      _ = p / d * d := by rw [show d = q * 2 ^ s from rfl]; ring
      _ ≤ p := h3

/-- Rounding away from zero: `+∞`'s magnitude, or a finite one at least `p / q` units. -/
theorem magUp_spec (p q : ℕ) (hq : 0 < q) :
    magUp p q ≤ infMag ∧ (magUp p q < infMag → p ≤ units (BitVec.ofNat 32 (magUp p q)) * q) := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := quot_spec p q hq
  set s := shift p q
  set d := q * 2 ^ s
  have hmu : magUp p q = min (s * 2 ^ 23 + (p + d - 1) / d) infMag := rfl
  refine ⟨by rw [hmu]; exact min_le_right _ _, fun hlt => ?_⟩
  have hle : s * 2 ^ 23 + (p + d - 1) / d < infMag := by
    rw [hmu] at hlt; exact lt_of_le_of_lt (le_of_eq (min_eq_left (by
      by_contra h; push_neg at h; rw [min_eq_right h.le] at hlt; exact lt_irrefl _ hlt)).symm) hlt
  rw [hmu, min_eq_left hle.le, units_enc s _ h4 (by rcases h2 with h2 | h2 <;> omega) hle]
  calc p ≤ (p + d - 1) / d * d := h6
    _ = (p + d - 1) / d * 2 ^ s * q := by rw [show d = q * 2 ^ s from rfl]; ring

/-! ## Signed values -/

theorem ratio_le {u p q : ℝ} (hq : 0 < q) (h : u * q ≤ p) : u / 2 ^ 149 ≤ p / q / 2 ^ 149 := by
  gcongr; rw [le_div_iff₀ hq]; exact h

theorem le_ratio {u p q : ℝ} (hq : 0 < q) (h : p ≤ u * q) : p / q / 2 ^ 149 ≤ u / 2 ^ 149 := by
  gcongr; rw [div_le_iff₀ hq]; exact h

theorem signed_finite (neg : Bool) (b : ℕ) (hb : b < infMag) :
    isFinite (signed neg b) = true ∧
      toReal (signed neg b) = sgn neg * (units (BitVec.ofNat 32 b) / 2 ^ 149) := by
  simp only [infMag] at hb
  obtain ⟨hu, hs, hE⟩ := signed_units neg b (by omega)
  refine ⟨?_, ?_⟩
  · simp only [isFinite, hE, bne_iff_ne, ne_eq]; omega
  · rw [toReal_eq, hu, hs]

theorem sgn_false : sgn false = 1 := rfl
theorem sgn_true : sgn true = -1 := rfl

/-- **Rounding toward `-∞` bounds the exact value from below**: `down neg p q` is `-∞` or a
finite value at most `±p / q` units. -/
theorem down_loOk (neg : Bool) (p q : ℕ) (hq : 0 < q) :
    LoOk (down neg p q) (sgn neg * ((p : ℝ) / q / 2 ^ 149)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  cases neg
  · obtain ⟨hle, hu⟩ := magDown_spec p q hq
    obtain ⟨hf, hv⟩ := signed_finite false (magDown p q) (by simp only [maxMag] at hle; simp only [infMag]; omega)
    refine Or.inr ⟨hf, ?_⟩
    simp only [down, Bool.false_eq_true, if_false]
    rw [hv, sgn_false, one_mul, one_mul]
    exact ratio_le hq' (by exact_mod_cast hu)
  · obtain ⟨hle, hu⟩ := magUp_spec p q hq
    simp only [down, if_true]
    rcases Nat.lt_or_ge (magUp p q) infMag with hlt | hge
    · obtain ⟨hf, hv⟩ := signed_finite true (magUp p q) hlt
      refine Or.inr ⟨hf, ?_⟩
      rw [hv, sgn_true]
      have : (p : ℝ) ≤ units (BitVec.ofNat 32 (magUp p q)) * q := by exact_mod_cast hu hlt
      have h2 := le_ratio hq' this
      linarith
    · left
      rw [show magUp p q = infMag by omega]
      rfl

/-- **Rounding toward `+∞` bounds the exact value from above**: `up neg p q` is `+∞` or a finite
value at least `±p / q` units. -/
theorem up_hiOk (neg : Bool) (p q : ℕ) (hq : 0 < q) :
    HiOk (up neg p q) (sgn neg * ((p : ℝ) / q / 2 ^ 149)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  cases neg
  · obtain ⟨hle, hu⟩ := magUp_spec p q hq
    simp only [up, Bool.false_eq_true, if_false]
    rcases Nat.lt_or_ge (magUp p q) infMag with hlt | hge
    · obtain ⟨hf, hv⟩ := signed_finite false (magUp p q) hlt
      refine Or.inr ⟨hf, ?_⟩
      rw [hv, sgn_false, one_mul, one_mul]
      exact le_ratio hq' (by exact_mod_cast hu hlt)
    · left
      rw [show magUp p q = infMag by omega]
      rfl
  · obtain ⟨hle, hu⟩ := magDown_spec p q hq
    obtain ⟨hf, hv⟩ := signed_finite true (magDown p q) (by simp only [maxMag] at hle; simp only [infMag]; omega)
    refine Or.inr ⟨hf, ?_⟩
    simp only [up, if_true]
    rw [hv, sgn_true]
    have : (units (BitVec.ofNat 32 (magDown p q)) : ℝ) * q ≤ p := by exact_mod_cast hu
    have h2 := ratio_le hq' this
    linarith

/-! ## Negation -/

theorem bneg_neg (x : BitVec 32) : Binary32.neg (Binary32.neg x) = x := by
  unfold Binary32.neg; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem neg_signed (neg : Bool) (m : ℕ) (hm : m < 2 ^ 31) :
    Binary32.neg (signed neg m) = signed (!neg) m := by
  apply BitVec.eq_of_toNat_eq
  rw [neg_toNat, signed_toNat _ _ hm, signed_toNat _ _ hm]
  cases neg <;> simp <;> omega

/-- `up` is `down` reflected: `up neg p q = -(down (!neg) p q)`, so an upper bound computed as
the negation of a lower bound of the negated value is the value rounded toward `+∞`. -/
theorem up_eq_neg_down (neg : Bool) (p q : ℕ) (hq : 0 < q) :
    up neg p q = Binary32.neg (down (!neg) p q) := by
  obtain ⟨hd, -⟩ := magDown_spec p q hq
  obtain ⟨hu, -⟩ := magUp_spec p q hq
  simp only [maxMag, infMag] at hd hu
  cases neg <;> simp only [up, down, Bool.not_false, Bool.not_true, if_true,
    Bool.false_eq_true, if_false] <;> rw [neg_signed _ _ (by omega)] <;> rfl

theorem neg_negInf : Binary32.neg negInf = posInf := by decide
theorem neg_posInf : Binary32.neg posInf = negInf := by decide

theorem neg_eq_iff {x y : BitVec 32} : Binary32.neg x = y ↔ x = Binary32.neg y := by
  constructor
  · intro h; rw [← h, bneg_neg]
  · intro h; rw [h, bneg_neg]

theorem loOk_neg_iff (e : BitVec 32) (t : ℝ) : LoOk (Binary32.neg e) t ↔ HiOk e (-t) := by
  unfold LoOk HiOk
  rw [neg_eq_iff, neg_negInf, isFinite_neg, toReal_neg]
  constructor
  · rintro (h | ⟨hf, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hf, by linarith⟩
  · rintro (h | ⟨hf, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hf, by linarith⟩

theorem hiOk_neg_iff (e : BitVec 32) (t : ℝ) : HiOk (Binary32.neg e) t ↔ LoOk e (-t) := by
  have := loOk_neg_iff (Binary32.neg e) (-t)
  rw [bneg_neg, neg_neg] at this
  exact this.symm

/-! ## Zero -/

theorem units_zero_iff (x : BitVec 32) : units x = 0 ↔ isZero x = true := by
  have hx := x.isLt
  unfold units isZero expField fracField
  simp only [beq_iff_eq]
  constructor
  · intro h
    split at h
    · omega
    · exfalso
      have : 0 < (2 ^ 23 + x.toNat % 2 ^ 23) * 2 ^ (x.toNat / 2 ^ 23 % 2 ^ 8 - 1) := by positivity
      omega
  · intro h
    rw [if_pos (by omega)]; omega

theorem isFinite_of_isZero {x : BitVec 32} (h : isZero x = true) : isFinite x = true := by
  have hx := x.isLt
  simp only [isZero, beq_iff_eq] at h
  simp only [isFinite, expField, bne_iff_ne, ne_eq]; omega

theorem toReal_of_isZero {x : BitVec 32} (h : isZero x = true) : toReal x = 0 := by
  have hu := (units_zero_iff x).2 h
  rw [toReal_eq, hu]; simp

theorem isZero_of_toReal {x : BitVec 32} (h : toReal x = 0) :
    isZero x = true := by
  apply (units_zero_iff x).1
  rw [toReal_eq] at h
  unfold sgn at h
  have : (units x : ℝ) / 2 ^ 149 = 0 := by split at h <;> linarith
  have : (units x : ℝ) = 0 := by
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exfalso; have : (0 : ℝ) < 2 ^ 149 := by positivity
      linarith
  exact_mod_cast this

theorem zero_finite (b : Bool) : isFinite (zero b) = true ∧ toReal (zero b) = 0 := by
  cases b <;> exact ⟨by decide, by rw [toReal_of_isZero (by decide)]⟩

theorem loOk_zero (b : Bool) {t : ℝ} (h : 0 ≤ t) : LoOk (zero b) t :=
  Or.inr ⟨(zero_finite b).1, by rw [(zero_finite b).2]; exact h⟩

theorem loOk_canon_iff (x : BitVec 32) (t : ℝ) : LoOk (canon x) t ↔ LoOk x t := by
  unfold canon
  split
  · rename_i h
    have hx : x ≠ negInf := by intro e; rw [e] at h; exact absurd h (by decide)
    have hz : zero false ≠ negInf := by decide
    unfold LoOk
    rw [toReal_of_isZero h, (zero_finite false).2]
    simp only [hx, hz, false_or, isFinite_of_isZero h, (zero_finite false).1, true_and]
  · exact Iff.rfl

theorem hiOk_canon_iff (x : BitVec 32) (t : ℝ) : HiOk (canon x) t ↔ HiOk x t := by
  unfold canon
  split
  · rename_i h
    have hx : x ≠ posInf := by intro e; rw [e] at h; exact absurd h (by decide)
    have hz : zero false ≠ posInf := by decide
    unfold HiOk
    rw [toReal_of_isZero h, (zero_finite false).2]
    simp only [hx, hz, false_or, isFinite_of_isZero h, (zero_finite false).1, true_and]
  · exact Iff.rfl

end RuntimeInterval
