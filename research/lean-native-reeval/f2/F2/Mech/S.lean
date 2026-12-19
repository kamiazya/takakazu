import F2.Bad

/-!
# Mechanism S: a structure that bundles the model, the realization and the proof

`Bundle` holds the model as a field value (not in its type). A model's realizations are a
`List Bundle`. Selection is by the realization's name in that list. Nothing ties a bundle's
`model` field to the model the list is for unless the consumer states it (`ForModel`).
-/

namespace F2.S

open F2

/-- NEW (S). A model, one realization, its relation, soundness, the need it is offered for and
its compatibility. -/
structure Bundle where
  model : Nat → Nat
  real : Realization Nat Nat Unit
  tol : Nat
  rel : RealizesR model real tol
  sound : real.Sound
  need : Need Nat Nat
  compat : Compatible need real

def u32B : Bundle := ⟨scale, u32, 0, u32_rel, u32_sound, needNoOverflow9, u32_compatible_noOverflow9⟩
def u32CheckedB : Bundle :=
  ⟨scale, u32Checked, 0, u32Checked_rel, u32Checked_sound, needNoOverflow9,
    u32Checked_compatible_noOverflow9⟩
def fixedB : Bundle := ⟨scale, fixed, 1, fixed_rel, fixed_sound, needSmall12, fixed_compatible_small12⟩

/-- The realizations of `scale`. -/
def scaleBundles : List Bundle := [u32B, fixedB, u32CheckedB]

/-- Selection: the first bundle with the given realization name and need name. -/
def select (bs : List Bundle) (dst need : String) : Option Bundle :=
  bs.find? fun b => b.real.name == dst && b.need.name == need

/-- The plan line of S. -/
def plan := select scaleBundles "u32" "no-overflow/0.9"

theorem plan_is_u32 : (plan.map (·.real.name)) = some "u32" := by decide

/-- What the consumer must add to bind a bundle to its model and need: two equations, each a
further plan line. -/
def ForModel (b : Bundle) (m : Nat → Nat) (n : Need Nat Nat) : Prop := b.model = m ∧ b.need = n

theorem plan_for_model : ∃ b, plan = some b ∧ ForModel b scale needNoOverflow9 :=
  ⟨u32B, rfl, rfl, rfl⟩

/-! ## c1 (R-13): selection by the need's name string returns the bundle for
`F2.needNoOverflow9` when the consumer's need is `Alt.needNoOverflow9`. Accepted; refused only
when the consumer states `ForModel` (the equation of needs does not hold by `rfl`). -/

theorem c1_accepted : ((select scaleBundles "u32" Alt.needNoOverflow9.name).map (·.real.name)) =
    some "u32" := by decide

/--
error: Tactic `rfl` failed: The left-hand side
  u32B.need
is not definitionally equal to the right-hand side
  Alt.needNoOverflow9

⊢ u32B.need = Alt.needNoOverflow9
-/
#guard_msgs in
example : u32B.need = Alt.needNoOverflow9 := by rfl

/-! ## c2 (R-12): a bundle for `half` in the list of `scale`. Accepted: the bundle is internally
consistent; the list is not indexed by the model. -/

def halfB : Bundle :=
  ⟨half, halfR, 0, half_rel, ⟨fun _ _ _ _ h => by simp [halfR] at h,
    fun x _ v h => by
      simp only [halfR, Evidentc.Outcomes.Outcome.ok.injEq] at h; subst h
      simp [halfR, Evidentc.Outcomes.Decl.expected, Evidentc.Outcomes.firstCase, half,
        Nat.shiftRight_eq_div_pow]⟩,
   ⟨"every", ⟨fun _ => true, [], true⟩, fun _ _ => true, .proven⟩,
   ⟨fun _ _ => rfl, fun _ _ _ h => by simp [halfR, Evidentc.Outcomes.firstCase] at h,
    fun _ _ _ _ _ => rfl, by decide⟩⟩

def scaleBundlesC2 : List Bundle := scaleBundles ++ [halfB]

theorem c2_accepted : ((select scaleBundlesC2 "half" "every").map (·.real.name)) = some "half" := by
  decide

/-- With the consumer's equation, `half = scale` is refused (`decide` evaluates both at 10). -/
theorem c2_refused_with_equation : ¬ ForModel halfB scale halfB.need := fun h => by
  have := congrFun h.1 10
  revert this; decide

/-! ## c3: a bundle whose model field is the copy: accepted, and the consumer's equation
`scaleCopy = scale` holds by `rfl` (definitional unfolding). -/

def u32CopyB : Bundle :=
  ⟨scaleCopy, u32, 0, u32_rel_copy, u32_sound, needNoOverflow9, u32_compatible_noOverflow9⟩

theorem c3_accepted_with_equation : ForModel u32CopyB scale needNoOverflow9 := ⟨rfl, rfl⟩

/-! ## c6: overlap. Two bundles for the same need; the name chooses; the first in list order
wins if two have the same name; nothing reports the other. -/

theorem c6_explicit :
    ((select scaleBundles "u32Checked" "no-overflow/0.9").map (·.real.name)) = some "u32Checked" := by
  decide

/-! ## c7: accepted; the `sorry` warning is at the theorem only. -/

#guard_msgs in
def c7sorry : Bundle :=
  ⟨scale, fixed, 0, fixed_rel_sorry, fixed_sound, needSmall12, fixed_compatible_small12⟩
#guard_msgs in
def c7axiom : Bundle :=
  ⟨scale, fixed, 0, fixed_rel_axiom, fixed_sound, needSmall12, fixed_compatible_small12⟩

/-! ## Case D (H2.3): the realization `u32` shared by two models, `scale` and `scaleAlt`.
One more bundle; the model, the realization and its soundness are referenced, not copied; the
relation for `scaleAlt` is derived from `u32_rel` (`u32_rel_alt`, one rewrite). -/

def u32AltB : Bundle :=
  ⟨scaleAlt, u32, 0, u32_rel_alt, u32_sound, needNoOverflow9, u32_compatible_noOverflow9⟩
def scaleAltBundles : List Bundle := [u32AltB]

end F2.S
