import TwoSum.Programs

/-!
# Veltkamp's splitting on the binary32 model

`TwoSum.splitHi` is Veltkamp's splitting with the constant `4097 = 2^12 + 1`: `c = 4097 · a`,
`ah = c − (c − a)`, and `al = a − ah` (`TwoSum.Programs`). `veltkamp_exact`: on
`Evidentc.Binary32.rne` (round to nearest, ties to even, gradual underflow), for a finite `a`
with `4097 · |a| ≤ MAX` in units of `2^-149` (no overflow of `4097 · a`; the other operations
of the split cannot overflow then), `ah` and `al` are finite, `ah + al = a` exactly,
`ah = k · 2^f` for some `f` with `|k| ≤ 2^12` (at most 12 significant bits), and
`al = m · 2^ulpExp|a|` (a multiple of the spacing of `a`) with `|m| ≤ 2^11`: at most 11
significant bits and a sign. The 24 bits of `a` are split into 12 bits and 11 bits and the
sign of `al`, as in the literature for an even precision (Boldo 2006). No bound below is
needed: the split is exact on subnormals too.

The proof is on the integer grid of `TwoSum.Round` (`veltkamp_nonneg`, `veltkamp_grid`): with
`c = rn (4097 a)` and `d = rn (c − a)`, `d ≤ c ≤ 2 d`, so `c − d` is exact by Sterbenz's lemma
(`TwoSum.small_rep`); `al = d − (c − a)` is the rounding error of `c − a` (`TwoSum.err_rep`),
at most half the spacing of `c − a`, which is at most `2^12` times the spacing of `a` unless
`c − a = 2^36` times it, in which case `al = 0`. The file also has the facts about inexact
operations with a finite result (`add_finite`, `sub_finite`, `mul_finite`, `mul_exact`) that
`TwoSum.Dekker` uses.

Searched before writing (AGENTS.md): Lean core, Batteries and mathlib v4.19.0 have no
Veltkamp splitting or Dekker product. Flocq (Coq) proves both for generic formats (its `Pff`
layer, after S. Boldo, "Pitfalls of a full floating-point proof: example on the formal proof of
the Veltkamp/Dekker algorithms", IJCAR 2006); this file proves the instance for the binary32
model of the shared library, in Lean core only.

This module depends on Lean core and evidentc only.
-/

set_option exponentiation.threshold 512

namespace TwoSum

open Evidentc Evidentc.Binary32

/-! ## The grid -/

theorem repI_of_dvd2_le {z : Int} {k : Nat} (hd : Dvd2 k z) (hl : z.natAbs ≤ 2 ^ k * 2 ^ 24) :
    RepI z := by
  rw [← Nat.pow_add] at hl
  rcases Nat.lt_or_ge z.natAbs (2 ^ (k + 24)) with h | h
  · exact repI_of_dvd2 hd h
  · have he : z.natAbs = 2 ^ (k + 24) := by omega
    unfold RepI; rw [he]
    have hlt : 2 ^ (k + 24) < 2 ^ (k + 1 + 24) := Nat.pow_lt_pow_of_lt (by decide) (by omega)
    exact rep_of_dvd (k := k + 1) (Nat.pow_dvd_pow 2 (by omega)) hlt

/-- A rounded value is a grid value. -/
theorem repI_rn (z : Int) : RepI (rn z) := by
  apply repI_of_dvd2_le (dvd2_rn z)
  rw [natAbs_rn]
  unfold rnNat E
  have := Nat.mul_le_mul_right (2 ^ ulpExp z.natAbs) (rnQuot_bounds z.natAbs).1
  rw [Nat.mul_comm (2 ^ 24)] at this
  exact this

theorem rn_le_of_le {z r : Int} (hr : RepI r) (h : z ≤ r) : rn z ≤ r := by
  have := rn_near z r hr; omega

theorem le_rn_of_le {z r : Int} (hr : RepI r) (h : r ≤ z) : r ≤ rn z := by
  have := rn_near z r hr; omega

/-- The rounding of `z` and its spacing `2^E z`, as linear facts. -/
theorem rn_facts (z : Int) :
    2 * (z - rn z).natAbs ≤ 2 ^ E z ∧ z.natAbs < 2 ^ E z * 2 ^ 24 ∧
      (2 ^ E z = 1 ∨ 2 ^ E z * 2 ^ 23 ≤ z.natAbs) ∧ 0 < 2 ^ E z := by
  refine ⟨two_mul_err z, by rw [← Nat.pow_add]; exact lt_E z, ?_, Nat.two_pow_pos _⟩
  by_cases h : E z = 0
  · left; rw [h]
  · right; rw [← Nat.pow_add]; exact pow_ulpExp_le (Nat.pos_of_ne_zero h)

/-- A multiple of `2^k` below `(m + 1) · 2^k` is at most `m · 2^k`. -/
theorem le_of_dvd2_lt {z : Int} {k m : Nat} (hd : Dvd2 k z) (h : z.natAbs < (m + 1) * 2 ^ k) :
    z.natAbs ≤ m * 2 ^ k := by
  obtain ⟨j, hj⟩ := dvd2_iff.1 hd
  rw [hj, Nat.mul_comm] at h ⊢
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h))

theorem dvd2_neg {k : Nat} {z : Int} : Dvd2 k (-z) ↔ Dvd2 k z := by
  unfold Dvd2; exact Int.dvd_neg

theorem E_neg (z : Int) : E (-z) = E z := by unfold E; rw [Int.natAbs_neg]

theorem rep_maxUnits : RepI (maxUnits : Int) :=
  rep_of_dvd (k := 253) (Nat.dvd_mul_left _ _) (by decide)

/-- A value up to the largest finite value in magnitude rounds to at most it. -/
theorem natAbs_rn_le {z : Int} (h : z.natAbs ≤ maxUnits) : (rn z).natAbs ≤ maxUnits := by
  have := rnNat_near z.natAbs maxUnits rep_maxUnits
  rw [natAbs_rn]
  generalize maxUnits = K at *
  omega

/-! ## Finite results of inexact operations -/

/-- A rounding to at most the largest finite value is finite. -/
theorem ofRat_one_finite_of_le (neg : Bool) (n : Nat) (hb : rnNat n ≤ maxUnits) :
    isFinite (ofRat neg n 1) = true := by
  obtain ⟨hq, hlow⟩ := rnQuot_bounds n
  have hmax : maxUnits = (2 ^ 24 - 1) * 2 ^ 253 := rfl
  have hinf : infMag = 255 * 2 ^ 23 := rfl
  have hlt : ulpExp n * 2 ^ 23 + rnQuot n < infMag := by
    unfold rnNat at hb
    rcases Nat.lt_or_ge (ulpExp n) 253 with h | h
    · omega
    · rcases Nat.lt_or_ge (ulpExp n) 254 with h' | h'
      · have h253 : ulpExp n = 253 := by omega
        rw [h253] at hb
        have : rnQuot n ≤ 2 ^ 24 - 1 :=
          Nat.le_of_mul_le_mul_right (by rw [← hmax]; exact hb) (Nat.two_pow_pos 253)
        omega
      · have h1 := hlow (by omega)
        have h2 : 2 ^ 254 ≤ 2 ^ ulpExp n := Nat.pow_le_pow_right (by decide) h'
        have := Nat.mul_le_mul h1 h2
        omega
  unfold ofRat
  rw [roundMag_one, Nat.min_eq_left (Nat.le_of_lt hlt)]
  exact (decode neg _ _ hq hlow hlt).1

theorem add_finite {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true)
    (hb : (rn (signedUnits x + signedUnits y)).natAbs ≤ maxUnits) : isFinite (add x y) = true := by
  rw [add_eq hx hy]
  unfold roundSum
  split
  · exact isFinite_zero _
  · rw [natAbs_rn] at hb; exact ofRat_one_finite_of_le _ _ hb

theorem sub_finite {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true)
    (hb : (rn (signedUnits x - signedUnits y)).natAbs ≤ maxUnits) : isFinite (sub x y) = true := by
  rw [sub_eq]
  apply add_finite hx (by rw [isFinite_neg]; exact hy)
  rw [signedUnits_neg, ← Int.sub_eq_add_neg]; exact hb

/-- The product of two finite values whose exact product is `X` units. -/
theorem mul_eq_ofRat {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true) (X : Int)
    (hX : signedUnits a * signedUnits b = X * ((2 ^ 149 : Nat) : Int)) :
    mul a b = ofRat (signBit a != signBit b) X.natAbs 1 := by
  have hn : units a * units b = X.natAbs * 2 ^ 149 := by
    have := congrArg Int.natAbs hX
    rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_signedUnits, natAbs_signedUnits, Int.natAbs_natCast] at this
    exact this
  have e0 : mul a b = ofRat (signBit a != signBit b) (units a * units b) (2 ^ 149) := by
    simp only [mul, mulWith, not_isNaN_of_isFinite ha, not_isNaN_of_isFinite hb,
      not_isInf_of_isFinite ha, not_isInf_of_isFinite hb, Bool.or_self, Bool.false_eq_true,
      if_false]
  rw [e0, hn, ofRat_scaled]

theorem mul_finite {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true) (X : Int)
    (hX : signedUnits a * signedUnits b = X * ((2 ^ 149 : Nat) : Int))
    (hm : (rn X).natAbs ≤ maxUnits) : isFinite (mul a b) = true := by
  rw [mul_eq_ofRat ha hb X hX]
  rw [natAbs_rn] at hm
  exact ofRat_one_finite_of_le _ _ hm

/-- **An exact product is computed exactly.** -/
theorem mul_exact {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true) (X : Int)
    (hX : signedUnits a * signedUnits b = X * ((2 ^ 149 : Nat) : Int)) (hr : RepI X)
    (hm : X.natAbs ≤ maxUnits) : isFinite (mul a b) = true ∧ signedUnits (mul a b) = X := by
  have hf := mul_finite ha hb X hX (by rw [rn_of_rep hr]; exact hm)
  exact ⟨hf, by rw [mul_rn ha hb X hX hf, rn_of_rep hr]⟩

/-! ## Veltkamp's splitting on the grid -/

/-- `|4097 A| < 2^37 w` when `|A| ≤ (2^24 − 1) w` and `0 < w`. Stated apart from
`veltkamp_nonneg`, where this step (`omega` in that proof's context, with its many `natAbs`
terms) reached the maximum recursion depth under Lean v4.36, so that `omega` sees only these
hypotheses. -/
theorem natAbs_4097_lt {A : Int} {w : Nat} (hw : 0 < w) (h : A.natAbs ≤ (2 ^ 24 - 1) * w) :
    (4097 * A).natAbs < w * 2 ^ 37 := by
  omega

/-- Veltkamp's split of a nonnegative grid value `A`: with `c = rn (4097 A)` and
`d = rn (c − A)`, the high part `c − d` and the low part `A − (c − d)` are grid values, with
the bounds that Dekker's product uses. -/
theorem veltkamp_nonneg {A : Int} (hA : RepI A) (h0 : 0 ≤ A) :
    RepI (rn (4097 * A) - rn (rn (4097 * A) - A)) ∧
      RepI (A - (rn (4097 * A) - rn (rn (4097 * A) - A))) ∧
      (rn (rn (4097 * A) - A)).natAbs ≤ (rn (4097 * A)).natAbs ∧
      (rn (4097 * A) - rn (rn (4097 * A) - A)).natAbs ≤ (rn (4097 * A)).natAbs ∧
      E A ≤ E (rn (4097 * A) - A) ∧
      Dvd2 (E (rn (4097 * A) - A)) (rn (4097 * A) - rn (rn (4097 * A) - A)) ∧
      (rn (4097 * A) - rn (rn (4097 * A) - A)).natAbs ≤ 2 ^ 12 * 2 ^ E (rn (4097 * A) - A) ∧
      Dvd2 (E A) (A - (rn (4097 * A) - rn (rn (4097 * A) - A))) ∧
      (A - (rn (4097 * A) - rn (rn (4097 * A) - A))).natAbs ≤ 2 ^ 11 * 2 ^ E A ∧
      2 * (A - (rn (4097 * A) - rn (rn (4097 * A) - A))).natAbs ≤ 2 ^ E (rn (4097 * A) - A) ∧
      2 ^ 11 * (A - (rn (4097 * A) - rn (rn (4097 * A) - A))).natAbs ≤ A.natAbs := by
  generalize hc : rn (4097 * A) = c
  generalize hM : c - A = M
  generalize hd : rn M = d
  obtain ⟨n1, n2, n3, n4⟩ := rn_facts (4097 * A)
  obtain ⟨m1, m2, m3, m4⟩ := rn_facts M
  obtain ⟨a1, a2, a3, a4⟩ := rn_facts A
  rw [hc] at n1
  rw [hd] at m1
  generalize hu : 2 ^ E (4097 * A) = u at *
  generalize hv : 2 ^ E M = v at *
  generalize hw : 2 ^ E A = w at *
  have hc0 : 0 ≤ c := by rw [← hc]; exact le_rn_of_le repI_zero (by omega)
  have hcr : RepI c := by rw [← hc]; exact repI_rn _
  have hdr : RepI d := by rw [← hd]; exact repI_rn _
  have hd0 : 0 ≤ d := by rw [← hd]; exact le_rn_of_le repI_zero (by omega)
  have hdc : d ≤ c := by rw [← hd]; exact rn_le_of_le hcr (by omega)
  -- `c ≤ 2 d`, so `c − d` is exact (Sterbenz).
  have h2d : c ≤ 2 * d := by omega
  have hah : RepI (c - d) := by
    have := small_rep hcr (repI_neg.2 hdr) (by omega) (by omega)
    rwa [← Int.sub_eq_add_neg] at this
  -- `A − (c − d) = −((c − A) − rn (c − A))`, the rounding error of `c − A`.
  have hal : RepI (A - (c - d)) := by
    have := (err_rep hcr (repI_neg.2 hA)).1
    rw [← Int.sub_eq_add_neg, hM, hd] at this
    rw [show A - (c - d) = -(M - d) by omega]
    exact repI_neg.2 this
  have hEAM : E A ≤ E M := E_mono (by omega)
  have hEMN : E M ≤ E (4097 * A) := E_mono (by omega)
  have hEAN : E A ≤ E (4097 * A) := E_mono (by omega)
  -- The high part is a multiple of the spacing of `M` and below `4097` times it.
  have hdv : Dvd2 (E M) (c - d) := by
    have h1 := (dvd2_rn (4097 * A)).mono hEMN
    have h2 := dvd2_rn M
    rw [hc] at h1; rw [hd] at h2
    exact h1.sub h2
  have hhi : (c - d).natAbs ≤ 2 ^ 12 * 2 ^ E M := by
    have := le_of_dvd2_lt (m := 4096) hdv (by rw [hv]; omega)
    rw [hv]; omega
  have hdl : Dvd2 (E A) (A - (c - d)) := by
    have h1 := (dvd2_rn (4097 * A)).mono hEAN
    have h2 := (dvd2_rn M).mono hEAM
    rw [hc] at h1; rw [hd] at h2
    exact (dvd2_of_repI hA).sub (h1.sub h2)
  -- The low part is at most `2^11` times the spacing of `A`.
  have hlo : (A - (c - d)).natAbs ≤ 2 ^ 11 * 2 ^ E A := by
    have hAw : A.natAbs ≤ (2 ^ 24 - 1) * 2 ^ E A :=
      le_of_dvd2_lt (dvd2_of_repI hA) (by rw [hw]; omega)
    rw [hw] at hAw
    have hEN : E (4097 * A) ≤ E A + 13 := ulpExp_le_of_lt (by
      rw [show E A + 13 + 24 = E A + 37 by omega, Nat.pow_add, hw]
      exact natAbs_4097_lt a4 hAw)
    have hu13 : u ≤ 2 ^ 13 * w := by
      rw [← hu, ← hw, ← Nat.pow_add, Nat.add_comm 13]; exact Nat.pow_le_pow_right (by decide) hEN
    by_cases hlt : M.natAbs < 2 ^ (E A + 12 + 24)
    · have hv12 : v ≤ 2 ^ 12 * w := by
        rw [← hv, ← hw, ← Nat.pow_add, Nat.add_comm 12]
        exact Nat.pow_le_pow_right (by decide) (ulpExp_le_of_lt hlt)
      omega
    · -- `M = 2^36 · 2^E A`, a grid value: `d = M` and the low part is `0`.
      rw [Nat.pow_add, Nat.pow_add, hw] at hlt
      have hMr : RepI M := by
        apply repI_of_dvd2_le (k := E A + 12)
        · have h1 := (dvd2_rn (4097 * A)).mono hEAN
          rw [hc] at h1
          rw [← hM]
          have h3 : Dvd2 (E A + 12) (2 ^ 36 * 2 ^ E A : Nat) := by
            rw [dvd2_iff, Int.natAbs_natCast, Nat.pow_add]
            exact ⟨2 ^ 24, by rw [Nat.mul_comm, Nat.mul_assoc, ← Nat.pow_add]⟩
          have hMe : M = ((2 ^ 36 * 2 ^ E A : Nat) : Int) := by rw [hw]; omega
          rw [hM, hMe]; exact h3
        · rw [Nat.pow_add, hw]; omega
      have := rn_of_rep hMr
      rw [hd] at this
      omega
  rw [hv] at hhi
  rw [hw] at hlo
  refine ⟨hah, hal, by omega, by omega, hEAM, hdv, hhi, hdl, hlo, by omega, ?_⟩
  omega

/-- `veltkamp_nonneg` for a grid value of either sign (the split is odd). -/
theorem veltkamp_grid {A : Int} (hA : RepI A) :
    RepI (rn (4097 * A) - rn (rn (4097 * A) - A)) ∧
      RepI (A - (rn (4097 * A) - rn (rn (4097 * A) - A))) ∧
      (rn (rn (4097 * A) - A)).natAbs ≤ (rn (4097 * A)).natAbs ∧
      (rn (4097 * A) - rn (rn (4097 * A) - A)).natAbs ≤ (rn (4097 * A)).natAbs ∧
      E A ≤ E (rn (4097 * A) - A) ∧
      Dvd2 (E (rn (4097 * A) - A)) (rn (4097 * A) - rn (rn (4097 * A) - A)) ∧
      (rn (4097 * A) - rn (rn (4097 * A) - A)).natAbs ≤ 2 ^ 12 * 2 ^ E (rn (4097 * A) - A) ∧
      Dvd2 (E A) (A - (rn (4097 * A) - rn (rn (4097 * A) - A))) ∧
      (A - (rn (4097 * A) - rn (rn (4097 * A) - A))).natAbs ≤ 2 ^ 11 * 2 ^ E A ∧
      2 * (A - (rn (4097 * A) - rn (rn (4097 * A) - A))).natAbs ≤ 2 ^ E (rn (4097 * A) - A) ∧
      2 ^ 11 * (A - (rn (4097 * A) - rn (rn (4097 * A) - A))).natAbs ≤ A.natAbs := by
  by_cases h0 : 0 ≤ A
  · exact veltkamp_nonneg hA h0
  · have h := veltkamp_nonneg (repI_neg.2 hA) (by omega)
    have e1 : rn (4097 * -A) = -rn (4097 * A) := by
      rw [show 4097 * -A = -(4097 * A) by omega, rn_neg]
    rw [e1] at h
    have e2 : rn (-rn (4097 * A) - -A) = -rn (rn (4097 * A) - A) := by
      rw [show -rn (4097 * A) - -A = -(rn (4097 * A) - A) by omega, rn_neg]
    rw [e2] at h
    generalize rn (4097 * A) = c at *
    generalize rn (c - A) = d at *
    rw [show -c - -A = -(c - A) by omega, show -c - -d = -(c - d) by omega,
      show -A - -(c - d) = -(A - (c - d)) by omega] at h
    simp only [repI_neg, dvd2_neg, Int.natAbs_neg, E_neg] at h
    exact h

/-! ## Veltkamp's splitting on the bits -/

/-- The constant `4097` of the split. -/
theorem ofDecimal_4097 :
    isFinite (ofDecimal 4097 0) = true ∧ signedUnits (ofDecimal 4097 0) = 4097 * ((2 ^ 149 : Nat) : Int) := by
  decide +kernel

/-- What Dekker's product uses of the split: `ah + al = a`, `ah` a multiple of `2^f` and at
most `2^12` times it, `al` a multiple of the spacing of `a`, at most `2^11` times it, at most
half of `2^f`, and at most `2^-11 |a|`. -/
theorem split_facts {a : BitVec 32} (ha : isFinite a = true) (hs : 4097 * units a ≤ maxUnits) :
    isFinite (splitHi rne a) = true ∧ isFinite (sub a (splitHi rne a)) = true ∧
      signedUnits (splitHi rne a) + signedUnits (sub a (splitHi rne a)) = signedUnits a ∧
      ∃ f, E (signedUnits a) ≤ f ∧ Dvd2 f (signedUnits (splitHi rne a)) ∧
        (signedUnits (splitHi rne a)).natAbs ≤ 2 ^ 12 * 2 ^ f ∧
        Dvd2 (E (signedUnits a)) (signedUnits (sub a (splitHi rne a))) ∧
        (signedUnits (sub a (splitHi rne a))).natAbs ≤ 2 ^ 11 * 2 ^ E (signedUnits a) ∧
        2 * (signedUnits (sub a (splitHi rne a))).natAbs ≤ 2 ^ f ∧
        2 ^ 11 * (signedUnits (sub a (splitHi rne a))).natAbs ≤ (signedUnits a).natAbs := by
  obtain ⟨hf4, hv4⟩ := ofDecimal_4097
  have e : splitHi rne a = sub (mul (ofDecimal 4097 0) a) (sub (mul (ofDecimal 4097 0) a) a) := by
    simp only [splitHi, rne]
  rw [e]
  have hA := finite_rep ha
  have hAu := natAbs_signedUnits a
  have hX : signedUnits (ofDecimal 4097 0) * signedUnits a = (4097 * signedUnits a) * ((2 ^ 149 : Nat) : Int) := by
    rw [hv4, Int.mul_right_comm]
  have hXb : (4097 * signedUnits a).natAbs ≤ maxUnits := by omega
  have hc := mul_finite hf4 ha (4097 * signedUnits a) hX (natAbs_rn_le hXb)
  have vc := mul_rn hf4 ha (4097 * signedUnits a) hX hc
  have hmc := natAbs_rn_le hXb
  obtain ⟨r1, r2, b1, b2, hE, d1, h1, d2, h2, h3, h4⟩ := veltkamp_grid hA.1
  generalize mul (ofDecimal 4097 0) a = cb at *
  have hdf := sub_finite hc ha (by rw [vc]; omega)
  have vd := sub_rn hc ha hdf
  rw [vc] at vd
  obtain ⟨fh, vh⟩ := sub_exact'
    (rn (4097 * signedUnits a) - rn (rn (4097 * signedUnits a) - signedUnits a)) hc hdf
    (by rw [vc, vd]) r1 (by omega)
  generalize sub cb (sub cb a) = ah at *
  obtain ⟨fl, vl⟩ := sub_exact'
    (signedUnits a - (rn (4097 * signedUnits a) - rn (rn (4097 * signedUnits a) - signedUnits a)))
    ha fh (by rw [vh]) r2 (by omega)
  rw [vh, vl]
  exact ⟨fh, fl, by omega, _, hE, d1, h1, d2, h2, h3, h4⟩

/-- A multiple of `2^k` at most `2^b · 2^k` in magnitude is `m · 2^k` with `|m| ≤ 2^b`: at most
`b` significant bits. -/
theorem bits_of_dvd2 {z : Int} {k b : Nat} (hd : Dvd2 k z) (h : z.natAbs ≤ 2 ^ b * 2 ^ k) :
    ∃ m : Int, z = m * ((2 ^ k : Nat) : Int) ∧ m.natAbs ≤ 2 ^ b := by
  obtain ⟨m, hm⟩ := hd
  refine ⟨m, by rw [hm, Int.mul_comm], ?_⟩
  rw [hm, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos k)

/-- **Veltkamp's splitting is exact** on binary32 with round-to-nearest-even: for a finite `a`
with `4097 · |a| ≤ MAX` (in units of `2^-149`), `ah = c − (c − a)` with `c = 4097 · a` and
`al = a − ah` are finite, `ah + al = a` exactly, `ah = k · 2^f` for some `f` with `|k| ≤ 2^12`
(at most 12 significant bits), and `al = m · 2^ulpExp|a|`, a multiple of the spacing of `a`,
with `|m| ≤ 2^11` (at most 11 significant bits and a sign). -/
theorem veltkamp_exact {a : BitVec 32} (ha : isFinite a = true) (hs : 4097 * units a ≤ maxUnits) :
    isFinite (splitHi rne a) = true ∧ isFinite (sub a (splitHi rne a)) = true ∧
      signedUnits (splitHi rne a) + signedUnits (sub a (splitHi rne a)) = signedUnits a ∧
      (∃ k : Int, ∃ f : Nat, signedUnits (splitHi rne a) = k * ((2 ^ f : Nat) : Int) ∧
        k.natAbs ≤ 2 ^ 12) ∧
      (∃ m : Int, signedUnits (sub a (splitHi rne a)) = m * ((2 ^ ulpExp (units a) : Nat) : Int) ∧
        m.natAbs ≤ 2 ^ 11) := by
  obtain ⟨fh, fl, hs', f, -, d1, h1, d2, h2, -, -⟩ := split_facts ha hs
  have hE : E (signedUnits a) = ulpExp (units a) := by unfold E; rw [natAbs_signedUnits]
  rw [hE] at d2 h2
  obtain ⟨k, hk, hk'⟩ := bits_of_dvd2 d1 h1
  exact ⟨fh, fl, hs', ⟨k, f, hk, hk'⟩, bits_of_dvd2 d2 h2⟩

end TwoSum
