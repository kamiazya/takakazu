import Float32ModelBridge.Encoding

/-!
# Rounding: core's `roundWithAccuracy` and the repository's `roundMag`

Core rounds a mantissa and exponent by shifting an extended mantissa (round and sticky bits) to
the target exponent, rounding to nearest even, and shifting once more when the rounding carries.
The repository divides a rational number of units of `2^-149` at the spacing `2^s` and compares
the remainder with half of it. `pack_roundWithAccuracy_exact` proves that the two give the same
bits for every exact value `m · 2^e` (`m > 0`) whose exponent is at most core's target exponent:
the subnormals, the normal values, the carry into the next binade, overflow to infinity and
underflow to zero included. Inexact inputs (the accuracies `inexact` that division and square root
pass in) are not covered here.
-/

namespace Float32ModelBridge

open Evidentc Evidentc.Binary32
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (Sign ExtendedMantissa Accuracy)

/-- `m / 2^k` rounded to nearest, ties to even, in the repository's form (`roundMag`). -/
def rne (m k : Nat) : Nat :=
  if 2 ^ k < 2 * (m % 2 ^ k) ∨ (2 * (m % 2 ^ k) = 2 ^ k ∧ m / 2 ^ k % 2 = 1) then m / 2 ^ k + 1
  else m / 2 ^ k

theorem shiftRight_zero (em : ExtendedMantissa) : em >>> (0 : Nat) = em := rfl

theorem shiftRight_succ (em : ExtendedMantissa) (k : Nat) :
    em >>> (k + 1) = ExtendedMantissa.shiftRightOne (em >>> k) := rfl

/-- `k + 1` shifts of an extended mantissa: the quotient, the bit below it and the sticky
bit of the rest. -/
theorem shiftRight_succ_eq (m : Nat) (rb st : Bool) (k : Nat) :
    (⟨m, rb, st⟩ : ExtendedMantissa) >>> (k + 1) =
      ⟨m / 2 ^ (k + 1), m / 2 ^ k % 2 != 0, m % 2 ^ k != 0 || rb || st⟩ := by
  induction k with
  | zero => simp [shiftRight_succ, shiftRight_zero, ExtendedMantissa.shiftRightOne, Nat.mod_one]
  | succ k ih =>
    rw [shiftRight_succ, ih]
    simp only [ExtendedMantissa.shiftRightOne, ExtendedMantissa.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    · rw [Nat.mod_pow_succ]
      have h2 := Nat.two_pow_pos k
      cases hb : m / 2 ^ k % 2 with
      | zero => simp
      | succ c =>
        have : c = 0 := by omega
        subst this
        have : 2 ^ k * 1 ≠ 0 := by omega
        simp

theorem bne_zero_iff (n : Nat) : (n != 0) = decide (n ≠ 0) := by
  cases h : n <;> simp

/-- Shifting an exact mantissa by `k` and rounding is `rne m k`. -/
theorem roundedMantissa_shift (m k : Nat) :
    ((⟨m, false, false⟩ : ExtendedMantissa) >>> k).roundedMantissa = rne m k := by
  cases k with
  | zero =>
    simp [shiftRight_zero, ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
      Accuracy.roundToNearestEven, rne, Nat.mod_one]
  | succ k =>
    rw [shiftRight_succ_eq]
    have hp := Nat.two_pow_pos k
    have hmod : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * (m / 2 ^ k % 2) := Nat.mod_pow_succ
    have hlt := Nat.mod_lt m hp
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have e1 : m / 2 ^ (k + 1) = m / 2 ^ k / 2 := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    unfold rne
    rw [e1, hmod, hpow]
    generalize m / 2 ^ k = Q
    generalize m % 2 ^ k = r at hlt ⊢
    generalize 2 ^ k = P at hp hlt ⊢
    simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, bne_zero_iff,
      Bool.or_false]
    rcases Nat.mod_two_eq_zero_or_one Q with hb | hb <;>
      by_cases hr : r = 0 <;> simp [hb, hr, Accuracy.roundToNearestEven] <;> (try split) <;> omega

theorem targetExponent_eq (T : Int) :
    Format.binary32.targetExponent T = max (T - 24) (-149) := by
  simp [Format.targetExponent, Format.mantissaBits, Format.minExponent]

theorem totalExponent_eq (m : Nat) (e : Int) :
    Float.Model.totalExponent m e = (m.log2 : Int) + 1 + e := rfl

theorem shift_mantissa (em : ExtendedMantissa) (k : Nat) :
    (em >>> k).mantissa = em.mantissa / 2 ^ k := by
  induction k with
  | zero => simp [shiftRight_zero]
  | succ k ih =>
    rw [shiftRight_succ]
    simp only [ExtendedMantissa.shiftRightOne, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- The second stage of core's `roundWithAccuracy`: the rounded mantissa `R` at exponent `t`,
shifted once more if rounding carried it to 25 bits. -/
def finish (s : Sign) (R : Nat) (t : Int) : UnpackedFloat :=
  let (em, e₂) := UnpackedFloat.shiftToTargetExponent Format.binary32 R t .exact
  if h : em.mantissa = 0 then .zero s else .finite s em.mantissa e₂ (Nat.pos_of_ne_zero h)

theorem roundWithAccuracy_eq (s : Sign) (m : Nat) (e : Int) (acc : Accuracy) :
    UnpackedFloat.roundWithAccuracy Format.binary32 s m e acc =
      finish s (UnpackedFloat.shiftToTargetExponent Format.binary32 m e acc).1.roundedMantissa
        (UnpackedFloat.shiftToTargetExponent Format.binary32 m e acc).2 := rfl

theorem shiftToTargetExponent_eq (m : Nat) (e : Int) (acc : Accuracy) :
    UnpackedFloat.shiftToTargetExponent Format.binary32 m e acc =
      (ExtendedMantissa.ofMantissaAndAccuracy m acc >>> (max ((m.log2 : Int) + e - 23) (-149) - e).toNat,
        e + ((max ((m.log2 : Int) + e - 23) (-149) - e).toNat : Int)) := by
  simp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent,
    targetExponent_eq, totalExponent_eq]
  have : (m.log2 : Int) + 1 + e - 24 = m.log2 + e - 23 := by omega
  rw [this]

theorem carry_arith (b : Bool) (u : Nat) (hu : u ≤ 252) :
    (if b = true then 1 else 0) * 2 ^ 31 + (u + 2) * 2 ^ 23 + 0 =
      (if b = true then 1 else 0) * 2 ^ 31 + min (u * 2 ^ 23 + 2 ^ 24) infMag := by
  unfold infMag
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- Packing the second stage: the repository's magnitude bits `t' * 2^23 + R`, with `t' = t + 149`,
or `+∞`'s on overflow. -/
theorem pack_finish (b : Bool) (R : Nat) (t : Int) (ht : -149 ≤ t) (hR : R ≤ 2 ^ 24)
    (hn : -149 < t → 2 ^ 23 ≤ R) :
    UnpackedFloat.pack Format.binary32 (finish (sgn b) R t) =
      signed b (min ((t + 149).toNat * 2 ^ 23 + R) infMag) := by
  unfold finish
  rw [shiftToTargetExponent_eq]
  simp only [shift_mantissa, ExtendedMantissa.ofMantissaAndAccuracy]
  have hmin : min ((t + 149).toNat * 2 ^ 23 + R) infMag < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [signed_toNat _ _ hmin]
  rcases Nat.lt_or_ge R (2 ^ 24) with hlt | hge
  · -- no carry: the second shift is by zero
    have hsh : (max ((R.log2 : Int) + t - 23) (-149) - t).toNat = 0 := by
      have : R.log2 ≤ 23 := by
        rcases Nat.eq_zero_or_pos R with h0 | hpos
        · simp [h0]
        · exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).2 hlt)
      omega
    simp only [hsh, Nat.pow_zero, Nat.div_one, Int.natCast_zero, Int.add_zero]
    by_cases h0 : R = 0
    · have : t = -149 := by
        rcases Int.lt_or_eq_of_le ht with h | h
        · have := hn h; omega
        · exact h.symm
      subst h0; subst this
      simp only [dite_true]
      cases b <;> simp [toNat_packComponents, UnpackedFloat.pack, UnpackedFloat.packedZero, toNat_sgn]
    · simp only [h0, dite_false, UnpackedFloat.pack]
      have hinf : ∀ s : Sign, (UnpackedFloat.packedInfinity Format.binary32 s).toNat =
          s.toBitVec.toNat * 2 ^ 31 + 255 * 2 ^ 23 := by
        intro s; cases s <;> decide
      have hlog : 2 ^ 23 ≤ R → R.log2 = 23 := fun h => (Nat.log2_eq_iff h0).2 ⟨h, hlt⟩
      have hlog' : R < 2 ^ 23 → R.log2 < 23 := fun h => (Nat.log2_lt h0).2 h
      simp only [Format.exponentBias, Format.mantissaBits]
      have hbias : (t + ((2 ^ (8 - 1) - 1 : Nat) : Int) + ((23 : Nat) : Int)).toNat = (t + 150).toNat := by
        have : ((2 ^ (8 - 1) - 1 : Nat) : Int) = 127 := rfl
        omega
      simp only [hbias]
      by_cases hov : 2 ^ 8 ≤ (t + 150).toNat + 1
      · rw [ite_eq_left hov, hinf, toNat_sgn]
        have : 2 ^ 23 ≤ R := hn (by omega)
        cases b <;> simp [infMag] <;> omega
      · rw [ite_eq_right hov]
        by_cases hnorm : R.log2 + 1 = 1 + 23
        · rw [ite_eq_left hnorm]
          have : 2 ^ 23 ≤ R := by
            rcases Nat.lt_or_ge R (2 ^ 23) with h | h
            · have := hlog' h; omega
            · exact h
          rw [toNat_packComponents, toNat_sgn]
          simp only [BitVec.toNat_ofNat]
          cases b <;> simp [infMag] <;> omega
        · rw [ite_eq_right hnorm]
          have : R < 2 ^ 23 := by
            rcases Nat.lt_or_ge R (2 ^ 23) with h | h
            · exact h
            · have := hlog h; omega
          have : t = -149 := by
            rcases Int.lt_or_eq_of_le ht with h | h
            · have := hn h; omega
            · exact h.symm
          subst this
          rw [toNat_packComponents, toNat_sgn]
          simp only [BitVec.toNat_ofNat]
          cases b <;> simp [infMag] <;> omega
  · have hR24 : R = 2 ^ 24 := by omega
    have hl : R.log2 = 24 := by rw [hR24]; exact Nat.log2_two_pow
    have hsh : (max ((R.log2 : Int) + t - 23) (-149) - t).toNat = 1 := by
      rw [hl]; omega
    have hm : R / 2 ^ 1 = 2 ^ 23 := by rw [hR24]
    have hl23 : (2 ^ 23 : Nat).log2 = 23 := Nat.log2_two_pow
    have hinf : ∀ s : Sign, (UnpackedFloat.packedInfinity Format.binary32 s).toNat =
        s.toBitVec.toNat * 2 ^ 31 + 255 * 2 ^ 23 := by
      intro s; cases s <;> decide
    simp only [hsh, hm]
    have h23 : ¬ (2 ^ 23 : Nat) = 0 := Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos 23)
    rw [dite_eq_right h23]
    unfold UnpackedFloat.pack
    simp only [Format.exponentBias, Format.mantissaBits, hl23]
    have hbias : (t + ((1 : Nat) : Int) + ((2 ^ (8 - 1) - 1 : Nat) : Int) + ((23 : Nat) : Int)).toNat =
        (t + 151).toNat := by
      have : ((2 ^ (8 - 1) - 1 : Nat) : Int) = 127 := rfl
      omega
    simp only [hbias, ite_true]
    rw [hR24]
    by_cases hov : 2 ^ 8 ≤ (t + 151).toNat + 1
    · rw [ite_eq_left hov, hinf, toNat_sgn]
      have : min ((t + 149).toNat * 2 ^ 23 + 2 ^ 24) infMag = 255 * 2 ^ 23 := by
        unfold infMag; omega
      rw [this]
    · rw [ite_eq_right hov, toNat_packComponents, toNat_sgn, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : (2 ^ 23 : Nat) % 2 ^ 23 = 0 := Nat.mod_self _
      have h2 : (t + 151).toNat % 2 ^ 8 = (t + 151).toNat := by omega
      have hu : (t + 151).toNat = (t + 149).toNat + 2 := by omega
      have hu' : (t + 149).toNat ≤ 252 := by omega
      rewrite [h1, h2, hu]
      generalize (t + 149).toNat = u at hu' ⊢
      exact carry_arith b u hu'

theorem log2_mul_pow (m a : Nat) (hm : 0 < m) : (m * 2 ^ a).log2 = m.log2 + a := by
  have h1 := Nat.log2_self_le (Nat.pos_iff_ne_zero.1 hm)
  have h2 := @Nat.lt_log2_self m
  have hp := Nat.two_pow_pos a
  refine (Nat.log2_eq_iff (Nat.pos_iff_ne_zero.1 (Nat.mul_pos hm hp))).2 ⟨?_, ?_⟩
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h1
  · rw [show m.log2 + a + 1 = m.log2 + 1 + a by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right h2 hp

theorem log2_div_pow (n c : Nat) (h : 2 ^ c ≤ n) : (n / 2 ^ c).log2 = n.log2 - c := by
  have hn : n ≠ 0 := by have := Nat.two_pow_pos c; omega
  have hc : c ≤ n.log2 := (Nat.le_log2 hn).2 h
  have h1 := Nat.log2_self_le hn
  have h2 := @Nat.lt_log2_self n
  have hp := Nat.two_pow_pos c
  have hq : n / 2 ^ c ≠ 0 := by
    have : 1 ≤ n / 2 ^ c := (Nat.le_div_iff_mul_le hp).2 (by omega)
    omega
  refine (Nat.log2_eq_iff hq).2 ⟨?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le hp).2
    rw [← Nat.pow_add, Nat.sub_add_cancel hc]; exact h1
  · apply (Nat.div_lt_iff_lt_mul hp).2
    rw [← Nat.pow_add, show n.log2 - c + 1 + c = n.log2 + 1 by omega]; exact h2

/-- The scaled rounding decision is the unscaled one. -/
theorem rne_scale (m k a : Nat) :
    (if 2 ^ k * 2 ^ a < 2 * (m * 2 ^ a % (2 ^ k * 2 ^ a)) ∨
        (2 * (m * 2 ^ a % (2 ^ k * 2 ^ a)) = 2 ^ k * 2 ^ a ∧ m * 2 ^ a / (2 ^ k * 2 ^ a) % 2 = 1)
      then m * 2 ^ a / (2 ^ k * 2 ^ a) + 1 else m * 2 ^ a / (2 ^ k * 2 ^ a)) = rne m k := by
  have ha := Nat.two_pow_pos a
  rw [Nat.mul_div_mul_right _ _ ha, Nat.mul_mod_mul_right]
  have h1 : 2 ^ k * 2 ^ a < 2 * (m % 2 ^ k * 2 ^ a) ↔ 2 ^ k < 2 * (m % 2 ^ k) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right ha
  have h2 : 2 * (m % 2 ^ k * 2 ^ a) = 2 ^ k * 2 ^ a ↔ 2 * (m % 2 ^ k) = 2 ^ k := by
    rw [← Nat.mul_assoc]; exact Nat.mul_right_cancel_iff ha
  simp only [h1, h2, rne]

/-- The repository's rounding of `m · 2^a / 2^b` units, with `a - b = e + 149` and `e` at most the
target exponent `t` of core's rounding: the bits `(t + 149) · 2^23 + rne m (t - e)`, or `+∞`'s. -/
theorem roundMag_pow (m a b : Nat) (e : Int) (hm : 0 < m) (hab : (a : Int) - b = e + 149)
    (he : e ≤ max ((m.log2 : Int) + e - 23) (-149)) :
    roundMag (m * 2 ^ a) (2 ^ b) =
      min ((max ((m.log2 : Int) + e - 23) (-149) + 149).toNat * 2 ^ 23 +
        rne m (max ((m.log2 : Int) + e - 23) (-149) - e).toNat) infMag := by
  unfold roundMag
  rw [log2_eq]
  generalize ht : max ((m.log2 : Int) + e - 23) (-149) = t at he
  have hp := Nat.two_pow_pos a
  -- the shift `s` of the repository is `t + 149`
  have hs : (m * 2 ^ a / 2 ^ b).log2 - 23 = (t + 149).toNat := by
    by_cases hc : 2 ^ b ≤ m * 2 ^ a
    · rw [log2_div_pow _ _ hc, log2_mul_pow _ _ hm]; omega
    · have h0 : m * 2 ^ a / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      have hL : m.log2 + a < b := by
        have := Nat.log2_self_le (Nat.pos_iff_ne_zero.1 hm)
        have h3 : 2 ^ (m.log2 + a) < 2 ^ b := by
          rw [Nat.pow_add]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ this) (by omega)
        exact (Nat.pow_lt_pow_iff_right (by decide)).1 h3
      rw [h0]; simp; omega
  simp only [hs]
  have hk : b + (t + 149).toNat = (t - e).toNat + a := by omega
  rw [← Nat.pow_add, hk, Nat.pow_add]
  rw [rne_scale]

theorem rne_le (m k : Nat) : m / 2 ^ k ≤ rne m k ∧ rne m k ≤ m / 2 ^ k + 1 := by
  unfold rne; split <;> omega

/-- The bounds of the rounded mantissa: at most `2^24`, and at least `2^23` above the subnormal
range. -/
theorem rne_bounds (m : Nat) (e : Int) (hm : 0 < m)
    (he : e ≤ max ((m.log2 : Int) + e - 23) (-149)) :
    rne m (max ((m.log2 : Int) + e - 23) (-149) - e).toNat ≤ 2 ^ 24 ∧
      (-149 < max ((m.log2 : Int) + e - 23) (-149) →
        2 ^ 23 ≤ rne m (max ((m.log2 : Int) + e - 23) (-149) - e).toNat) := by
  generalize ht : max ((m.log2 : Int) + e - 23) (-149) = t at he
  have h1 := Nat.log2_self_le (Nat.pos_iff_ne_zero.1 hm)
  have h2 := @Nat.lt_log2_self m
  have hr := rne_le m (t - e).toNat
  have hk := Nat.two_pow_pos (t - e).toNat
  constructor
  · have : m / 2 ^ (t - e).toNat < 2 ^ 24 := by
      apply (Nat.div_lt_iff_lt_mul hk).2
      rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  · intro hlt
    have hkL : (t - e).toNat + 23 = m.log2 := by omega
    have : 2 ^ 23 ≤ m / 2 ^ (t - e).toNat := by
      apply (Nat.le_div_iff_mul_le hk).2
      rw [← Nat.pow_add, Nat.add_comm, hkL]; exact h1
    omega

/-- **Core's rounding agrees with the repository's** for an exact value `m · 2^e` with `m > 0`,
when `e` is at most the target exponent of core's rounding (the mantissa needs no left shift),
whatever the sign. -/
theorem pack_roundWithAccuracy_exact (b : Bool) (m : Nat) (e : Int) (hm : 0 < m)
    (he : e ≤ max ((m.log2 : Int) + e - 23) (-149)) :
    UnpackedFloat.pack Format.binary32
        (UnpackedFloat.roundWithAccuracy Format.binary32 (sgn b) m e .exact) =
      ofRat b (m * 2 ^ (e + 149).toNat) (2 ^ (-(e + 149)).toNat) := by
  rw [roundWithAccuracy_eq, shiftToTargetExponent_eq]
  simp only [ExtendedMantissa.ofMantissaAndAccuracy]
  rw [roundedMantissa_shift]
  have hb := rne_bounds m e hm he
  have hte : e + (((max ((m.log2 : Int) + e - 23) (-149) - e).toNat : Nat) : Int) =
      max ((m.log2 : Int) + e - 23) (-149) := by omega
  rw [hte, pack_finish b _ _ (by omega) hb.1 hb.2, ofRat,
    roundMag_pow m _ _ e hm (by omega) he]

end Float32ModelBridge
