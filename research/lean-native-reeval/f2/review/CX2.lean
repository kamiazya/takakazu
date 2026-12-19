import F2
-- Review control (v1): copied from the independent review (lnf/f2-review); only this
-- comment and the `#guard_msgs in` lines were added. Messages pinned from observed output.
namespace F2.Review2
open F2 Evidentc.Outcomes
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
theorem ib_sound : ib.Sound :=
  ⟨fun _ _ _ _ he => by simp [ib] at he,
   fun x _ v hv => by simp only [ib, Outcome.ok.injEq] at hv; subst hv; simp [ib, Decl.expected, firstCase, scaleImpl, scale]⟩
theorem ib_compat : Compatible needAll9Overflow ib where
  covers _ _ := rfl
  failures _ _ _ h := by simp [ib, firstCase] at h
  accuracy x _ _ v h := by simp only [ib, beq_iff_eq] at h; subst h; exact scale_within x
  status := by decide
attribute [f2_realizes scale] ib_rel
attribute [f2_compat] ib_compat
/--
info: plan `F2.Review2.planIb`: F2.scale for F2.needAll9Overflow uses F2.Review2.ib; other registered candidates: [F2.u32Checked]
-/
#guard_msgs in
@[f2_plan] def planIb : Candidate scale needAll9Overflow := ⟨ib, 0, ib_rel, ib_sound, ib_compat⟩
/--
info: "plan F2.Review2.planIb uses F2.Review2.ib"
-/
#guard_msgs in
#eval R.planFor ``scale ``needAll9Overflow
/--
info: "refused (precondition): ambiguous, candidates [F2.Review2.ib, F2.u32Checked]"
-/
#guard_msgs in
#eval R.autoSelect ``scale ``needAll9Overflow
/--
info: true
-/
#guard_msgs in
#eval (planIb.real.impl 100 matches .ok 0 : Bool)
theorem kernel_says_70 : planIb.real.impl 100 = .ok 70 := by decide
/--
info: 'F2.Review2.planIb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms planIb
end F2.Review2
