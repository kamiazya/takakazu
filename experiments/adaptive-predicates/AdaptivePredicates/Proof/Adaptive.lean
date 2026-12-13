import AdaptivePredicates.Proof.Filter

/-!
# The adaptive predicates: soundness, completeness, and the meaning of each outcome

* `orient2d_sound`: every decided outcome (`pos`, `neg`, `zero`) of `orient2d` is the sign of
  the exact orientation, for every budget and every input bit pattern.
* `orient2d_eq_alwaysExact`: with a budget of at least two stages, `orient2d` gives the same
  outcome as the exact stage alone on every input (completeness: every finite input is
  decided, `alwaysExact_decided`).
* `orient2d_undecided_iff`, `orient2d_exhausted_iff`: `undecided` exactly when a coordinate
  is not finite; `exhausted` exactly when the inputs are finite and the budget is `0`, or `1`
  with the filter undecided.
* `orient2d_escalates_iff`: the exact stage runs exactly when the inputs are finite, the
  budget allows it, and the filter left the sign undecided.
* `threshold_sound`, `threshold_decided`: the same for the threshold predicate.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace AdaptivePredicates

open Evidentc Evidentc.Binary32 Binary32Real

theorem signOf_spec (z : ℤ) :
    (signOf z = .pos ↔ 0 < z) ∧ (signOf z = .neg ↔ z < 0) ∧ (signOf z = .zero ↔ z = 0) := by
  unfold signOf
  split_ifs with h1 h2 <;> simp <;> omega

theorem signOf_decided (z : ℤ) :
    signOf z = .pos ∨ signOf z = .neg ∨ signOf z = .zero := by
  unfold signOf; split_ifs <;> simp

/-- The sign of the exact stage is the sign of the exact orientation. -/
theorem signOf_exactDet (a b c : Point) :
    (signOf (exactDet a b c) = .pos ↔ 0 < orientReal a b c) ∧
      (signOf (exactDet a b c) = .neg ↔ orientReal a b c < 0) ∧
      (signOf (exactDet a b c) = .zero ↔ orientReal a b c = 0) := by
  obtain ⟨h1, h2, h3⟩ := signOf_spec (exactDet a b c)
  rw [h1, h2, h3, exactDet_eq]
  have hp : (0 : ℝ) < 2 ^ 298 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pos_iff_of_pos_right hp]; exact_mod_cast Iff.rfl
  · rw [div_neg_iff]; constructor
    · intro h; right; exact ⟨by exact_mod_cast h, hp⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · exact_mod_cast h
  · rw [div_eq_zero_iff]; constructor
    · intro h; left; exact_mod_cast h
    · rintro (h | h)
      · exact_mod_cast h
      · exact absurd h hp.ne'

/-- **The fixed-precision baseline decides every finite input**, with the exact sign. -/
theorem alwaysExact_decided (a b c : Point) (h : allFinite a b c = true) :
    (alwaysExact a b c = .pos ↔ 0 < orientReal a b c) ∧
      (alwaysExact a b c = .neg ↔ orientReal a b c < 0) ∧
      (alwaysExact a b c = .zero ↔ orientReal a b c = 0) := by
  unfold alwaysExact; rw [if_pos h]; exact signOf_exactDet a b c

/-- The filter's decision agrees with the exact stage. -/
theorem filter_eq_signOf {a b c : Point} {r : Outcome} (h : filter a b c = r)
    (hr : r ≠ .undecided) : r = signOf (exactDet a b c) := by
  obtain ⟨hs1, hs2⟩ := filter_sound a b c
  have hx := signOf_exactDet a b c
  rcases filterWith_cases coefC absA a b c with e | e | e
  · rw [← h, show filter a b c = .pos from e]; exact (hx.1.2 (hs1 e)).symm
  · rw [← h, show filter a b c = .neg from e]; exact (hx.2.1.2 (hs2 e)).symm
  · exact absurd (h ▸ e) hr

/-- **Accepted decisions are sound**: for every budget and every input, a `pos`, `neg` or
`zero` outcome of `orient2d` is the sign of the exact orientation, and its inputs are
finite. -/
theorem orient2d_sound (budget : Nat) (a b c : Point) :
    ((orient2d budget a b c).1 = .pos → allFinite a b c = true ∧ 0 < orientReal a b c) ∧
      ((orient2d budget a b c).1 = .neg → allFinite a b c = true ∧ orientReal a b c < 0) ∧
      ((orient2d budget a b c).1 = .zero → allFinite a b c = true ∧ orientReal a b c = 0) := by
  have hx := signOf_exactDet a b c
  obtain ⟨hs1, hs2⟩ := filter_sound a b c
  unfold orient2d
  by_cases hf : allFinite a b c = true
  · simp only [hf, Bool.not_true, Bool.false_eq_true, if_false, true_and]
    by_cases hb : budget = 0
    · simp [hb]
    · simp only [hb, if_false]
      rcases filterWith_cases coefC absA a b c with e | e | e <;>
        rw [show filter a b c = _ from e] <;> simp only
      · exact ⟨fun _ => hs1 e, by simp, by simp⟩
      · exact ⟨by simp, fun _ => hs2 e, by simp⟩
      · split_ifs
        · simp
        · exact ⟨hx.1.1, hx.2.1.1, hx.2.2.1⟩
  · simp [hf]

/-- **Completeness with a sufficient budget**: with at least two stages, `orient2d` gives the
outcome of the exact stage alone on every input, so every finite input is decided
(`alwaysExact_decided`). -/
theorem orient2d_eq_alwaysExact {budget : Nat} (hb : 2 ≤ budget) (a b c : Point) :
    (orient2d budget a b c).1 = alwaysExact a b c := by
  unfold orient2d alwaysExact
  by_cases hf : allFinite a b c = true
  · simp only [hf, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      show budget ≠ 0 by omega]
    rcases filterWith_cases coefC absA a b c with e | e | e <;>
      rw [show filter a b c = _ from e] <;> simp only
    · exact filter_eq_signOf e (by simp)
    · exact filter_eq_signOf e (by simp)
    · rw [if_neg (by omega)]
  · simp [hf]

/-- `orient2d` with the match on the filter written as a test. -/
theorem orient2d_eq (budget : Nat) (a b c : Point) :
    orient2d budget a b c =
      if allFinite a b c = false then (.undecided, 0)
      else if budget = 0 then (.exhausted, 0)
      else if filter a b c = .undecided then
        (if budget = 1 then (.exhausted, 1) else (signOf (exactDet a b c), 2))
      else (filter a b c, 1) := by
  rcases filterWith_cases coefC absA a b c with e | e | e <;>
  · have e' : filter a b c = _ := e
    unfold orient2d; rw [e']; cases allFinite a b c <;> simp

/-- `undecided` exactly when a coordinate is not finite (NaN or an infinity). -/
theorem orient2d_undecided_iff (budget : Nat) (a b c : Point) :
    (orient2d budget a b c).1 = .undecided ↔ allFinite a b c = false := by
  rw [orient2d_eq]
  have hd := signOf_decided (exactDet a b c)
  split_ifs <;> rcases hd with h | h | h <;> simp_all

/-- `exhausted` exactly when the inputs are finite and the budget is `0`, or `1` with the
filter undecided. -/
theorem orient2d_exhausted_iff (budget : Nat) (a b c : Point) :
    (orient2d budget a b c).1 = .exhausted ↔
      allFinite a b c = true ∧ (budget = 0 ∨ (budget = 1 ∧ filter a b c = .undecided)) := by
  rw [orient2d_eq]
  have hd := signOf_decided (exactDet a b c)
  have hc : filter a b c = .pos ∨ filter a b c = .neg ∨ filter a b c = .undecided :=
    filterWith_cases coefC absA a b c
  split_ifs <;> rcases hd with h | h | h <;> rcases hc with e | e | e <;> simp_all

/-- **The exact stage runs only when the filter left the sign undecided**: two stages are run
exactly when the inputs are finite, the budget is at least `2`, and the filter is undecided;
otherwise at most one. -/
theorem orient2d_escalates_iff (budget : Nat) (a b c : Point) :
    (orient2d budget a b c).2 = 2 ↔
      allFinite a b c = true ∧ 2 ≤ budget ∧ filter a b c = .undecided := by
  rw [orient2d_eq]
  split_ifs <;> simp_all
  omega

/-- The number of stages run is at most the budget. -/
theorem orient2d_stages_le (budget : Nat) (a b c : Point) : (orient2d budget a b c).2 ≤ budget := by
  rw [orient2d_eq]
  split_ifs <;> simp <;> omega

/-! ## The threshold predicate -/

/-- **The threshold predicate is sound and complete**: for finite `x`, `t` it decides, and its
outcome is the sign of `x - t` (zero exactly when `x = t`); for any other input it is
`undecided`. -/
theorem threshold_sound (x t : BitVec 32) :
    ((threshold x t).1 = .pos → toReal t < toReal x) ∧
      ((threshold x t).1 = .neg → toReal x < toReal t) ∧
      ((threshold x t).1 = .zero → toReal x = toReal t) := by
  unfold threshold
  by_cases hf : (isFinite x && isFinite t) = true
  · simp only [hf, Bool.not_true, Bool.false_eq_true, if_false]
    by_cases hr : (inRange x && inRange t) = true
    · rw [if_pos hr]
      simp only [Bool.and_eq_true] at hr
      obtain ⟨f1, b1⟩ := abs_le_of_inRange hr.1
      obtain ⟨f2, b2⟩ := abs_le_of_inRange hr.2
      have hd : |toReal x - toReal t| ≤ 2 ^ 61 := by
        have := abs_sub (toReal x) (toReal t); linarith
      obtain ⟨-, δ, hδ, hv⟩ := sub_grid f1 f2 (overflow_of_le hd (by norm_num))
      have h1 : 0 < 1 + δ := by
        have := (abs_le.1 hδ).1; have : u < 1 := lt_trans u_lt (by norm_num); linarith
      by_cases hz : isZero (sub x t) = true
      · simp only [hz, if_true, reduceCtorEq, false_implies, true_and]
        intro _
        have := toReal_zero_of_isZero hz
        rw [hv] at this
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      · have hz' : isZero (sub x t) = false := by simpa using hz
        simp only [hz', Bool.false_eq_true, if_false]
        cases hs : signBit (sub x t)
        · simp only [Bool.false_eq_true, if_false, reduceCtorEq, false_implies, and_true]
          intro _
          have := toReal_pos_of hs hz'
          rw [hv] at this
          have := (pos_iff_pos_of_mul_pos this).2 h1
          linarith
        · simp only [if_true, reduceCtorEq, false_implies, true_and, and_true]
          intro _
          have := toReal_neg_of hs hz'
          rw [hv] at this
          have : toReal x - toReal t < 0 := by
            by_contra hc; push_neg at hc; nlinarith
          linarith
    · rw [if_neg hr]
      obtain ⟨h1, h2, h3⟩ := signOf_spec (signedUnits x - signedUnits t)
      rw [h1, h2, h3]
      have e : toReal x - toReal t = ((signedUnits x - signedUnits t : ℤ) : ℝ) / 2 ^ 149 := by
        unfold toReal; push_cast; ring
      have hp : (0 : ℝ) < 2 ^ 149 := by positivity
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have : (0 : ℝ) < ((signedUnits x - signedUnits t : ℤ) : ℝ) := by exact_mod_cast h
        have : 0 < toReal x - toReal t := by rw [e]; positivity
        linarith
      · have : ((signedUnits x - signedUnits t : ℤ) : ℝ) < 0 := by exact_mod_cast h
        have : toReal x - toReal t < 0 := by rw [e]; exact div_neg_of_neg_of_pos this hp
        linarith
      · have : ((signedUnits x - signedUnits t : ℤ) : ℝ) = 0 := by exact_mod_cast h
        have : toReal x - toReal t = 0 := by rw [e, this]; simp
        linarith
  · simp only [Bool.not_eq_true] at hf
    simp [hf]

/-- The threshold predicate is `undecided` exactly when `x` or `t` is not finite, and runs
one stage (one binary32 subtraction) whenever both magnitudes are at most `2^60`. -/
theorem threshold_decided (x t : BitVec 32) :
    ((threshold x t).1 = .undecided ↔ (isFinite x && isFinite t) = false) ∧
      ((threshold x t).1 ≠ .exhausted) ∧
      ((inRange x && inRange t) = true → (threshold x t).2 = 1) := by
  unfold threshold
  cases hf : (isFinite x && isFinite t)
  · simp only [Bool.not_false, if_true]
    refine ⟨by simp, by simp, fun h => ?_⟩
    simp only [Bool.and_eq_true, inRange] at h hf
    simp_all
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    refine ⟨?_, ?_, fun h => by simp [h]⟩
    · split_ifs
      · simp
      · simp
      · simp
      · rcases signOf_decided (signedUnits x - signedUnits t) with h | h | h <;> rw [h] <;> simp
    · split_ifs
      · simp
      · simp
      · simp
      · rcases signOf_decided (signedUnits x - signedUnits t) with h | h | h <;> rw [h] <;> simp

end AdaptivePredicates
