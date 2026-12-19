import LeanNativeFrontend.M3.R3

/-!
# M3, phase 4 (Q4): the choice of a realization from a requirement

`select D` is the one-word realization when `Meets D r2` holds, else the two-word one when
`Meets D r3` holds, else a refusal. It reads only these two propositions; it is classical
(`Meets` quantifies over all of `Int`), so it is a specification of the choice that is proved
about, not a procedure that runs.
-/

namespace LeanNativeFrontend.M3

/-- The result of the choice. -/
inductive Choice where
  | oneWord
  | twoWords
  | refuse
  deriving DecidableEq, Repr

open Classical in
noncomputable def select (D : Int → Int → Int → Int → Prop) : Choice :=
  if Meets D r2 then .oneWord else if Meets D r3 then .twoWords else .refuse

/-- What the choice returns meets the requirement. -/
theorem select_sound (D : Int → Int → Int → Int → Prop) :
    (select D = .oneWord → Meets D r2) ∧ (select D = .twoWords → Meets D r3) := by
  unfold select
  by_cases h2 : Meets D r2 <;> by_cases h3 : Meets D r3 <;> simp [h2, h3]

/-- The choice refuses exactly when neither realization meets the requirement. -/
theorem select_refuse_iff (D : Int → Int → Int → Int → Prop) :
    select D = .refuse ↔ ¬ Meets D r2 ∧ ¬ Meets D r3 := by
  unfold select
  by_cases h2 : Meets D r2 <;> by_cases h3 : Meets D r3 <;> simp [h2, h3]

theorem select_dom32 : select (Dom 32) = .oneWord := by
  rw [select, ite_eq_left r2_meets]

theorem select_dom64 : select (Dom 64) = .twoWords := by
  rw [select, ite_eq_right r2_not_meets_dom64, ite_eq_left r3_meets]

/-- The inputs fit in 64 bits; the intermediate sums are not bounded. -/
abbrev Inputs64 (a b c d : Int) : Prop := Fits 64 a ∧ Fits 64 b ∧ Fits 64 c ∧ Fits 64 d

theorem r3_not_meets_inputs64 : ¬ Meets Inputs64 r3 := fun h => by
  have := h (2 ^ 63 - 1) 1 0 0 (by decide)
  rw [r3_refuses (by decide)] at this
  exact absurd this (by simp)

theorem r2_not_meets_inputs64 : ¬ Meets Inputs64 r2 := fun h => by
  have := h (2 ^ 31) 0 0 0 (by decide)
  rw [r2_refuses (by decide)] at this
  exact absurd this (by simp)

theorem select_inputs64 : select Inputs64 = .refuse :=
  (select_refuse_iff _).2 ⟨r2_not_meets_inputs64, r3_not_meets_inputs64⟩

end LeanNativeFrontend.M3
