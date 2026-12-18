import V2.Setup

/-!
# v2 (POST HOC): the review counterexamples M1–M3 run again against the v2 registry

This module is one Export. Each control is pinned; v1's results stay pinned in `CX.lean`,
`CX2.lean`.
-/

namespace F2.V2Main
open F2 Evidentc.Outcomes

/-! ## Positive controls: the v1 plans of the fixture are accepted by v2 -/

/--
info: plan `F2.V2Main.planScale` of Export `V2.Main`: F2.scale for F2.needNoOverflow9 uses F2.u32 (within 0 ≤ 0)
-/
#guard_msgs in
@[f2v2_plan] def planScale : Candidate scale needNoOverflow9 :=
  ⟨u32, 0, u32_rel, u32_sound, u32_compatible_noOverflow9⟩

/--
info: plan `F2.V2Main.planSmall` of Export `V2.Main`: F2.scale for F2.needSmall12 uses F2.fixed (within 1 ≤ 1)
-/
#guard_msgs in
@[f2v2_plan] def planSmall : Candidate scale needSmall12 :=
  ⟨fixed, 1, fixed_rel, fixed_sound, fixed_compatible_small12⟩

/-! ## M1: a second plan through the need alias `Review.needAlias` (CX-B) -/

/--
error: refused (internal): Export `V2.Main` already has a plan for `F2.scale` and a need equal to `F2.Review.needAlias`: [F2.V2Main.planScale]
-/
#guard_msgs in
@[f2v2_plan] def planAlias : Candidate scale Review.needAlias :=
  ⟨u32Checked, 0, u32Checked_rel, u32Checked_sound, Review.u32Checked_compat_alias⟩

/--
info: "plan F2.V2Main.planScale"
-/
#guard_msgs in
#eval V2.planFor `V2.Main ``scale ``Review.needAlias

/-! ## M2: `halfSmall` related to `scale` within 100 (CX-A). Registration records `t = 100`;
the plan for `needLoose` (which allows 1) is refused. -/

#guard_msgs in
attribute [f2v2_realizes scale] Review.halfSmall_rel

/--
error: refused (capability): `F2.Review.halfSmall_rel` relates `F2.Review.halfSmall` to `F2.scale` within 100; `F2.Review.needLoose` allows 1
-/
#guard_msgs in
@[f2v2_plan] def planHalf : Candidate scale Review.needLoose :=
  ⟨Review.halfSmall, 100, Review.halfSmall_rel, Review.halfSmall_sound, Review.halfSmall_compat⟩

/-! ## M3: `implemented_by` (CX-C, `CX2`): refused without a contract; the contract that would
admit it is false; a correct `implemented_by` with its contract is accepted. -/

/--
error: refused (evidence): `F2.Review2.ib_rel`: `F2.Review2.ib` reaches [(F2.Review2.scaleImpl,
  implemented_by F2.Review2.zeroImpl)] with no registered contract
-/
#guard_msgs in
attribute [f2v2_realizes scale] Review2.ib_rel

/-- The contract `scaleImpl = zeroImpl` is false (at 10: 7 vs 0). -/
theorem cx_contract_false : ¬ ∀ x, Review2.scaleImpl x = Review2.zeroImpl x := fun h => by
  have := h 10; revert this; decide

/-- A contract of the wrong shape (against the model, not the implementation) is refused. -/
theorem scaleImpl_eq_scale : ∀ x, Review2.scaleImpl x = scale x := fun _ => rfl

/--
error: refused (precondition): `F2.V2Main.scaleImpl_eq_scale` is not `∀ xs, c xs = impl xs` for an `implemented_by` pair
-/
#guard_msgs in
attribute [f2v2_contract] scaleImpl_eq_scale

def fastScale (x : Nat) : Nat := 7 * x / 10
@[implemented_by fastScale] def scaleImplOk (x : Nat) : Nat := x * 7 / 10
def ibOk : Realization Nat Nat Unit where
  name := "ibOk"
  claim := claimOf .proven "review" "all"
  decl := { space := fun _ => true, failures := [], success := fun x v => v == scale x,
            successWitness := some (0, 0) }
  impl x := .ok (scaleImplOk x)
theorem ibOk_rel : RealizesR scale ibOk 0 := by
  intro x _ v hv
  simp only [ibOk, Outcome.ok.injEq] at hv; subst hv
  simp only [scaleImplOk, scale, Nat.mul_comm]; omega
theorem scaleImplOk_contract : ∀ x, scaleImplOk x = fastScale x := fun x => by
  simp only [scaleImplOk, fastScale, Nat.mul_comm]

/--
error: refused (evidence): `F2.V2Main.ibOk_rel`: `F2.V2Main.ibOk` reaches [(F2.V2Main.scaleImplOk,
  implemented_by F2.V2Main.fastScale)] with no registered contract
-/
#guard_msgs in
attribute [f2v2_realizes scale] ibOk_rel

#guard_msgs in
attribute [f2v2_contract] scaleImplOk_contract

#guard_msgs in
attribute [f2v2_realizes scale] ibOk_rel

-- With its contract registered, `ibOk_rel` is now in the registry.
/--
info: true
-/
#guard_msgs in
#eval do return (← V2.ventries).any fun | .rel _ r _ _ => r == ``ibOk | _ => false

end F2.V2Main
