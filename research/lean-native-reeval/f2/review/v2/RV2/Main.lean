import V2.Setup
-- Review control (v2): copied from the re-review (lnf/f2-review/v2); only this comment and
-- the `#guard_msgs` lines were added. Messages pinned from observed output.
namespace F2.RV2
open F2 Evidentc.Outcomes

/--
info: plan `F2.RV2.planScale` of Export `RV2.Main`: F2.scale for F2.needNoOverflow9 uses F2.u32 (within 0 ≤ 0)
-/
#guard_msgs in
@[f2v2_plan] def planScale : Candidate scale needNoOverflow9 :=
  ⟨u32, 0, u32_rel, u32_sound, u32_compatible_noOverflow9⟩

/-! M1: an irreducible alias of the need (with its own, looser tolerance). -/
@[irreducible] def needIrr : Need Nat Nat := needNoOverflow9
theorem compatIrr : Compatible needIrr u32Checked := by
  unfold needIrr; exact u32Checked_compatible_noOverflow9
#guard_msgs in
attribute [f2v2_compat] compatIrr
#guard_msgs in
attribute [f2v2_need_tol 1000] needIrr
/--
info: plan `F2.RV2.planIrr` of Export `RV2.Main`: F2.scale for F2.RV2.needIrr uses F2.u32Checked (within 0 ≤ 1000)
-/
#guard_msgs in
@[f2v2_plan] def planIrr : Candidate scale needIrr :=
  ⟨u32Checked, 0, u32Checked_rel, u32Checked_sound, compatIrr⟩
/--
info: ("plan F2.RV2.planScale", "plan F2.RV2.planIrr")
-/
#guard_msgs in
#eval show Lean.MetaM _ from do return (← V2.planFor `RV2.Main ``scale ``needNoOverflow9, ← V2.planFor `RV2.Main ``scale ``needIrr)
#guard_msgs in
example : needIrr = needNoOverflow9 := by unfold needIrr; rfl

/-! M2: non-literal tolerances; a tolerance declared twice; a tolerance on a non-need. -/
def tt : Nat := 0
theorem relTt : RealizesR scale u32 tt := u32_rel
/--
error: refused (precondition): `F2.RV2.relTt`: the tolerance must be a numeral, not tt
-/
#guard_msgs in
attribute [f2v2_realizes scale] relTt
theorem relSum : RealizesR scale u32 (0 + 0) := u32_rel
#guard_msgs in
attribute [f2v2_realizes scale] relSum
/--
error: refused (internal): `F2.needSmall12` (or a need equal to it) already has a tolerance: [1]
-/
#guard_msgs in
attribute [f2v2_need_tol 7] needSmall12
/--
error: refused (precondition): `F2.scale` is not a `Need` (its type is Nat → Nat)
-/
#guard_msgs in
attribute [f2v2_need_tol 3] scale
/--
info: (Except.ok 1, Except.error "refused (precondition): `F2.scale` declares no tolerance")
-/
#guard_msgs in
#eval show Lean.MetaM _ from do return (← V2.needTol? ``needSmall12, ← V2.needTol? ``scale)

/-! M3a: a contract to a function that itself has `implemented_by` (a chain). -/
def zero4 (_ : Nat) : Nat := 0
@[implemented_by zero4] def i4 (x : Nat) : Nat := 7 * x / 10
@[implemented_by i4] def c4 (x : Nat) : Nat := 7 * x / 10
theorem c4_contract : ∀ x, c4 x = i4 x := fun _ => rfl
#guard_msgs in
attribute [f2v2_contract] c4_contract
def chainR : Realization Nat Nat Unit where
  name := "chainR"
  claim := claimOf .proven "rv2" "all"
  decl := { space := fun _ => true, failures := [], success := fun x v => v == scale x,
            successWitness := some (0, 0) }
  impl x := .ok (c4 x)
theorem chainR_rel : RealizesR scale chainR 0 := by
  intro x _ v hv; simp only [chainR, Outcome.ok.injEq] at hv; subst hv; simp [c4, scale]
#guard_msgs in
attribute [f2v2_realizes scale] chainR_rel
/--
info: 0
-/
#guard_msgs in
#eval (match chainR.impl 100 with | .ok v => v | .err _ _ => 999)
#guard_msgs in
example : chainR.impl 100 = .ok 70 := by decide
/--
info: true
-/
#guard_msgs in
#eval do return (← V2.ventries).any fun | .rel _ r _ _ => r == ``chainR | _ => false

/-! M3b: `csimp` replaces a clean definition by one that reaches `implemented_by`. -/
def zero5 (_ : Nat) : Nat := 0
@[implemented_by zero5] def g5 (x : Nat) : Nat := 7 * x / 10
def sFast (x : Nat) : Nat := g5 x
def sSlow (x : Nat) : Nat := 7 * x / 10
@[csimp] theorem sSlow_eq : @sSlow = @sFast := by funext x; rfl
def csR : Realization Nat Nat Unit where
  name := "csR"
  claim := claimOf .proven "rv2" "all"
  decl := { space := fun _ => true, failures := [], success := fun x v => v == scale x,
            successWitness := some (0, 0) }
  impl x := .ok (sSlow x)
theorem csR_rel : RealizesR scale csR 0 := by
  intro x _ v hv; simp only [csR, Outcome.ok.injEq] at hv; subst hv; simp [sSlow, scale]
#guard_msgs in
attribute [f2v2_realizes scale] csR_rel
/--
info: 0
-/
#guard_msgs in
#eval (match csR.impl 100 with | .ok v => v | .err _ _ => 999)
#guard_msgs in
example : csR.impl 100 = .ok 70 := by decide

/-! M3c: through an instance and a projection. -/
class Op (α : Type) where op : α → α
def zero6 (_ : Nat) : Nat := 0
@[implemented_by zero6] def h6 (x : Nat) : Nat := 7 * x / 10
instance : Op Nat := ⟨h6⟩
def instR : Realization Nat Nat Unit where
  name := "instR"
  claim := claimOf .proven "rv2" "all"
  decl := { space := fun _ => true, failures := [], success := fun x v => v == scale x,
            successWitness := some (0, 0) }
  impl x := .ok (Op.op x)
theorem instR_rel : RealizesR scale instR 0 := by
  intro x _ v hv; simp only [instR, Outcome.ok.injEq] at hv; subst hv; simp [Op.op, h6, scale]
/--
error: refused (evidence): `F2.RV2.instR_rel`: `F2.RV2.instR` reaches [(F2.RV2.h6,
  implemented_by F2.RV2.zero6)] with no registered contract
-/
#guard_msgs in
attribute [f2v2_realizes scale] instR_rel
end F2.RV2
