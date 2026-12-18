import F2
-- Review control (v1): copied from the independent review (lnf/f2-review); only this
-- comment and the `#guard_msgs in` lines were added. Messages pinned from observed output.
/-! Review counterexamples against R + E + P. Every #eval/#check output is printed, not pinned. -/
namespace F2.Review
open F2 Evidentc.Outcomes

/-! ## CX-A: a realization of `half` registered and planned as a realization of `scale` (t unbounded). -/
def halfSmall : Realization Nat Nat Unit where
  name := "halfSmall"
  claim := claimOf .proven "review" "x < 100"
  decl := { space := fun x => decide (x < 100), failures := [], success := fun x v => within 1000 x v,
            successWitness := some (0, 0) }
  impl x := .ok (x / 2)

theorem halfSmall_rel : RealizesR scale halfSmall 100 := by
  intro x hx v hv
  simp only [halfSmall, decide_eq_true_eq] at hx
  simp only [halfSmall, Outcome.ok.injEq] at hv
  subst hv; simp only [scale]; omega

theorem halfSmall_sound : halfSmall.Sound :=
  ⟨fun _ _ _ _ he => by simp [halfSmall] at he,
   fun x hx v hv => by
    simp only [halfSmall, Outcome.ok.injEq] at hv; subst hv
    simp only [halfSmall, decide_eq_true_eq] at hx
    simp only [halfSmall, Decl.expected, firstCase, within, Option.map_none, true_and]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩

def needLoose := need "loose" (fun x => decide (x < 100)) [] 1000

theorem halfSmall_compat : Compatible needLoose halfSmall where
  covers _ h := h
  failures _ _ _ h := by simp [halfSmall, firstCase] at h
  accuracy _ _ _ _ h := h
  status := by decide

attribute [f2_realizes scale] halfSmall_rel
attribute [f2_compat] halfSmall_compat
/--
info: plan `F2.Review.planHalf`: F2.scale for F2.Review.needLoose uses F2.Review.halfSmall; other registered candidates: []
-/
#guard_msgs in
@[f2_plan] def planHalf : Candidate scale needLoose :=
  ⟨halfSmall, 100, halfSmall_rel, halfSmall_sound, halfSmall_compat⟩
/--
info: "plan F2.Review.planHalf uses F2.Review.halfSmall"
-/
#guard_msgs in
#eval R.planFor ``scale ``needLoose
/--
info: (Evidentc.Outcomes.Outcome.ok 45, 63)
-/
#guard_msgs in
#eval (halfSmall.impl 90, scale 90)

/-! ## CX-B: a second plan for the same need, through an alias of the need (dup check by name). -/
def needAlias := needNoOverflow9
example : needAlias = needNoOverflow9 := rfl
theorem u32Checked_compat_alias : Compatible needAlias u32Checked := u32Checked_compatible_noOverflow9
attribute [f2_compat] u32Checked_compat_alias
/--
info: plan `F2.Review.planAlias`: F2.scale for F2.Review.needAlias uses F2.u32Checked; other registered candidates: []
-/
#guard_msgs in
@[f2_plan] def planAlias : Candidate scale needAlias :=
  ⟨u32Checked, 0, u32Checked_rel, u32Checked_sound, u32Checked_compat_alias⟩
/--
info: "plan F2.R.planScale uses F2.u32"
-/
#guard_msgs in
#eval R.planFor ``scale ``needNoOverflow9
/--
info: "plan F2.Review.planAlias uses F2.u32Checked"
-/
#guard_msgs in
#eval R.planFor ``scale ``needAlias

/-! ## CX-C: implemented_by in a realization: kernel and compiled code disagree; R accepts. -/
def zeroImpl (_ : Nat) : Nat := 0
@[implemented_by zeroImpl] def scaleImpl (x : Nat) : Nat := 7 * x / 10
def ib : Realization Nat Nat Unit where
  name := "ib"
  claim := claimOf .proven "review" "all"
  decl := { space := fun _ => true, failures := [], success := fun x v => v == scale x,
            successWitness := some (0, 0) }
  impl x := .ok (scaleImpl x)
theorem ib_rel : RealizesR scale ib 0 := by
  intro x _ v hv; simp only [ib, Outcome.ok.injEq] at hv; subst hv; simp [scaleImpl, scale]
attribute [f2_realizes scale] ib_rel
/--
info: [`F2.u32Checked]
-/
#guard_msgs in
#eval R.candidates ``scale ``needAll9Overflow
/--
info: (0, 70)
-/
#guard_msgs in
#eval (match ib.impl 100 with | .ok v => v | .err _ _ => 999, scale 100)
example : ib.impl 100 = .ok 70 := by decide
/--
info: 'F2.Review.ib_rel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ib_rel

/-! ## CX-D: a model with an implicit argument cannot be registered (over-refusal). -/
def scaleK {k : Nat} (x : Nat) : Nat := k * x / 10
theorem u32_relK : RealizesR (@scaleK 7) u32 0 := u32_rel
/--
error: refused (capability): `F2.Review.u32_relK` relates its realization to `scaleK`, not to `F2.Review.scaleK`
-/
#guard_msgs in
attribute [f2_realizes scaleK] u32_relK

/-! ## CX-E: `attribute [..] in`: is the registration global (persistent)? -/
theorem fixed_rel2 : RealizesR scale fixed 1 := fixed_rel
/--
info: ["rel scale:u32", "rel scale:u32Checked", "rel scale:fixed", "compat needNoOverflow9:u32",
  "compat needNoOverflow9:u32Checked", "compat needSmall12:fixed", "compat needAll9Overflow:u32Checked",
  "plan scale/needNoOverflow9:u32", "plan scale/needSmall12:fixed", "rel scale:u64", "compat needNoOverflow9:u64",
  "rel scaleAlt:u32", "plan scaleAlt/needNoOverflow9:u32", "rel scale:u32", "compat needOrd:u32",
  "rel scale:u32Checked", "compat needOrd:u32Checked", "plan scale/needOrd:u32", "plan scale/needOrd:u32",
  "rel scale:halfSmall", "compat needLoose:halfSmall", "plan scale/needLoose:halfSmall", "compat needAlias:u32Checked",
  "plan scale/needAlias:u32Checked", "rel scale:ib", "rel scale:fixed"]
---
error: Despite the `in`, the attribute f2_realizes scale is added globally to fixed_rel2
please remove the `in` or make this a `local f2_realizes scale`
-/
#guard_msgs in
attribute [f2_realizes scale] fixed_rel2 in
#eval R.rawOrder
/--
info: true
-/
#guard_msgs in
#eval do return (← R.entries).any fun | .rel _ _ t => t == ``fixed_rel2 | _ => false

/-! ## CX-F: universe levels are ignored by the model check (harmless here: a definition cannot
branch on a level). -/
def scaleU.{u} (x : Nat) : Nat := (fun (_ : PUnit.{u+1}) => 7 * x / 10) PUnit.unit
theorem u32_relU1 : RealizesR scaleU.{1} u32 0 := u32_rel
#guard_msgs in
attribute [f2_realizes scaleU] u32_relU1

end F2.Review
