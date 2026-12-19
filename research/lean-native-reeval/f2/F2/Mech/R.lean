import F2.Bad
import F2.Registry

/-!
# Mechanism R + E + P: registered, type-checked relations and an explicit plan

The realization theorems of `Model.lean` are registered after the fact (no edit to the model
file). The plan is one definition per model and need, `@[f2_plan] def … : Candidate M need`.
Refusals carry a `Refusal.Kind` (P).
-/

namespace F2

attribute [f2_realizes scale] u32_rel u32Checked_rel fixed_rel
attribute [f2_compat] u32_compatible_noOverflow9 u32Checked_compatible_noOverflow9
  fixed_compatible_small12 u32Checked_compatible_all9Overflow

namespace R

/--
info: plan `F2.R.planScale`: F2.scale for F2.needNoOverflow9 uses F2.u32; other registered candidates: [F2.u32Checked]
-/
#guard_msgs in
@[f2_plan] def planScale : Candidate scale needNoOverflow9 :=
  ⟨u32, 0, u32_rel, u32_sound, u32_compatible_noOverflow9⟩

/--
info: plan `F2.R.planScaleSmall`: F2.scale for F2.needSmall12 uses F2.fixed; other registered candidates: []
-/
#guard_msgs in
@[f2_plan] def planScaleSmall : Candidate scale needSmall12 :=
  ⟨fixed, 1, fixed_rel, fixed_sound, fixed_compatible_small12⟩

theorem plan_is_u32 : planScale.real.name = "u32" := by decide

/-! ## c6: overlap, automatic choice refused, explicit choice reported; a second plan refused -/

/--
error: refused (internal): a plan for `F2.scale` and `F2.needNoOverflow9` is already registered: [F2.R.planScale]
-/
#guard_msgs in
@[f2_plan] def planScaleAgain : Candidate scale needNoOverflow9 :=
  ⟨u32Checked, 0, u32Checked_rel, u32Checked_sound, u32Checked_compatible_noOverflow9⟩

/--
info: "plan F2.R.planScale uses F2.u32"
-/
#guard_msgs in
#eval planFor ``scale ``needNoOverflow9

/--
info: "refused (precondition): ambiguous, candidates [F2.u32, F2.u32Checked]"
-/
#guard_msgs in
#eval autoSelect ``scale ``needNoOverflow9

/--
info: "selected F2.fixed"
-/
#guard_msgs in
#eval autoSelect ``scale ``needSmall12

/-! ## c1 (R-13) -/

/--
error: Application type mismatch: The argument
  u32_compatible_noOverflow9
has type
  Compatible needNoOverflow9 u32
but is expected to have type
  Compatible Alt.needNoOverflow9 u32
in the application
  { real := u32, tol := 0, rel := u32_rel, sound := u32_sound, compat := u32_compatible_noOverflow9 }
-/
#guard_msgs in
def c1 : Candidate scale Alt.needNoOverflow9 :=
  ⟨u32, 0, u32_rel, u32_sound, u32_compatible_noOverflow9⟩

/--
info: "refused (capability): no registered candidate"
-/
#guard_msgs in
#eval autoSelect ``scale ``Alt.needNoOverflow9

/--
error: `F2.needNoOverflow9` has already been declared
-/
#guard_msgs in
def _root_.F2.needNoOverflow9 := need "no-overflow/0.9" (fun x => decide (x < word)) [] 9

/-! ## c2 (R-12) -/

/--
error: refused (capability): `F2.half_rel` relates its realization to `half`, not to `F2.scale`
-/
#guard_msgs in
attribute [f2_realizes scale] half_rel

/-! ## c3 -/

/--
error: refused (capability): `F2.u32_rel_copy` relates its realization to `scaleCopy`, not to `F2.scale`
-/
#guard_msgs in
attribute [f2_realizes scale] u32_rel_copy

/--
error: refused (capability): `F2.u32_rel_copy` is not registered as a relation of `F2.u32` to `F2.scale`
-/
#guard_msgs in
@[f2_plan] def c3 : Candidate scale needNoOverflow9 :=
  ⟨u32, 0, u32_rel_copy, u32_sound, u32_compatible_noOverflow9⟩

/--
error: refused (precondition): `F2.R.c3inline`: the relation must be a named declaration, not fun x hx v hv =>
  u32_rel x hx v hv
-/
#guard_msgs in
@[f2_plan] def c3inline : Candidate scale needNoOverflow9 :=
  ⟨u32, 0, fun x hx v hv => u32_rel x hx v hv, u32_sound, u32_compatible_noOverflow9⟩

/-! ## c5 -/

section
/--
error: refused (precondition): `F2.half_rel`: only global registration is accepted
-/
#guard_msgs in
attribute [local f2_realizes scale] half_rel
/--
error: refused (precondition): `F2.u32_compatible_noOverflow9`: only global registration is accepted
-/
#guard_msgs in
attribute [local f2_compat] u32_compatible_noOverflow9
/--
error: Attribute `[f2_realizes]` cannot be erased
-/
#guard_msgs in
attribute [-f2_realizes] u32_rel
/-- A local instance in scope (unrelated to the registry). -/
local instance : Inhabited Nat := ⟨5⟩
/--
info: "plan F2.R.planScale uses F2.u32"
-/
#guard_msgs in
#eval planFor ``scale ``needNoOverflow9
/--
info: "selected F2.fixed"
-/
#guard_msgs in
#eval autoSelect ``scale ``needSmall12
end

/-! ## c7 -/

/--
error: refused (evidence): `F2.fixed_rel_sorry` depends on [sorryAx], beyond [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
attribute [f2_realizes scale] fixed_rel_sorry

/--
error: refused (evidence): `F2.fixed_rel_axiom` depends on [F2.fixed_rel_axiom], beyond [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
attribute [f2_realizes scale] fixed_rel_axiom

/--
error: refused (capability): `F2.fixed_rel_axiom` is not registered as a relation of `F2.fixed` to `F2.scale`
-/
#guard_msgs in
@[f2_plan] def c7 : Candidate scale needSmall12 :=
  ⟨fixed, 0, fixed_rel_axiom, fixed_sound, fixed_compatible_small12⟩

/--
info: ["rel scale:u32", "rel scale:u32Checked", "rel scale:fixed", "compat needNoOverflow9:u32",
  "compat needNoOverflow9:u32Checked", "compat needSmall12:fixed", "compat needAll9Overflow:u32Checked",
  "plan scale/needNoOverflow9:u32", "plan scale/needSmall12:fixed"]
-/
#guard_msgs in
#eval rawOrder

end R
end F2
