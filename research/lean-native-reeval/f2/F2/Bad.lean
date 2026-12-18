import F2.Model

/-!
# c7 fixtures: a realization theorem closed by `sorry`, and one that is an extra axiom

Lean accepts both. `sorry` gives a warning (pinned below); the axiom gives none.
-/

namespace F2

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem fixed_rel_sorry : RealizesR scale fixed 0 := sorry

/-- An extra axiom: the false claim that `fixed` is exact. -/
axiom fixed_rel_axiom : RealizesR scale fixed 0

/-- The claim of `fixed_rel_axiom` is false (at `x = 10`, `fixedImpl 10 = 6`, `scale 10 = 7`). -/
theorem fixed_rel_exact_false : ¬ RealizesR scale fixed 0 := fun h => by
  have := (h 10 (by decide) 6 (by decide)).2
  revert this; decide

end F2
