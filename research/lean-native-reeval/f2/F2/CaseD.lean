import F2.Mech.N
import F2.Mech.E
import F2.Mech.S
import F2.Mech.T
import F2.Mech.R

/-!
# Case D (minimal, H2.3): two models share a library and one realization

`scaleAlt x = x * 7 / 10` is a second model, propositionally equal to `scale`
(`scaleAlt_eq`), sharing `word`, `within` and the realization `u32`. Its relation theorem
`u32_rel_alt` is derived from `u32_rel` by one rewrite (`Model.lean`). Below, the lines each
mechanism needs to bind and choose `u32` for `scaleAlt`; no model, realization or proof is
copied in any of them.
-/

namespace F2.CaseD
open F2

-- N: one more table entry (strings).
def tableN : List (N.Subst Nat Nat Unit) :=
  [{ src := "scaleAlt", need := needNoOverflow9, dst := u32, relation := "F2.u32_rel_alt",
     sound := u32_sound, compatible := u32_compatible_noOverflow9 }]
def planN := N.select tableN "scaleAlt" "u32" "no-overflow/0.9"

-- E: one plan term.
def planE : Candidate scaleAlt needNoOverflow9 :=
  ⟨u32, 0, u32_rel_alt, u32_sound, u32_compatible_noOverflow9⟩

-- T: one instance.
instance u32AltI : T.RealizationFor scaleAlt needNoOverflow9 :=
  ⟨⟨u32, 0, u32_rel_alt, u32_sound, u32_compatible_noOverflow9⟩⟩

-- R: one registration (the compatibility of `u32` is already registered) and one plan line.
attribute [f2_realizes scaleAlt] u32_rel_alt

/--
info: plan `F2.CaseD.planR`: F2.scaleAlt for F2.needNoOverflow9 uses F2.u32; other registered candidates: []
-/
#guard_msgs in
@[f2_plan] def planR : Candidate scaleAlt needNoOverflow9 :=
  ⟨u32, 0, u32_rel_alt, u32_sound, u32_compatible_noOverflow9⟩

-- S: `S.u32AltB` and `S.scaleAltBundles` (in `Mech/S.lean`), and the plan line.
def planS := S.select S.scaleAltBundles "u32" "no-overflow/0.9"

theorem all_choose_u32 :
    N.chosen planN = some "u32" ∧ planE.real.name = "u32" ∧ T.chosen scaleAlt needNoOverflow9 = "u32" ∧
      planR.real.name = "u32" ∧ (planS.map (·.real.name)) = some "u32" := by decide

-- The registry keeps the two models apart: `u32_rel` is registered for `scale` only, so a plan
-- for `scaleAlt` that cites it (through a rewrite) is refused even though `scaleAlt = scale`.
/--
error: refused (capability): `F2.CaseD.planRviaScale._proof_1` is not registered as a relation of `F2.u32` to `F2.scaleAlt`
-/
#guard_msgs in
@[f2_plan] def planRviaScale : Candidate scaleAlt needNoOverflow9 :=
  ⟨u32, 0, scaleAlt_eq ▸ u32_rel, u32_sound, u32_compatible_noOverflow9⟩

end F2.CaseD
