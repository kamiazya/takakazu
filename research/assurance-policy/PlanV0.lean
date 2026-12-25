import Evidentc.Realization.Plan

/-!
# The strict reference `PlanV0.check`

The body of `Evidentc.Realization.Plan.check` at commit `357c838` (M0 of the preregistration),
copied verbatim under the name `AssurancePolicyTrial.PlanV0.check`. It is the reference of
prediction P1 and lives in the trial package only; it is never added to the library. Every
name it uses (`Plan.code?`, `Plan.requirements`, `Assurance.check`, `Refusal`) is the
library's, which the design reuses unchanged.
-/

namespace AssurancePolicyTrial.PlanV0

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- `Plan.check` at M0, verbatim. -/
def check (req : Request) (claims : List Assurance.Claim) (available : List Site)
    (p : Plan m need) (l : Lowering conv p.chosen) (b : Bounds need conv) (name : String) :
    Except (List Refusal) Code :=
  let site := if available.contains p.chosen.site then [] else [.siteUnavailable p.chosen.site]
  match p.code? l name with
  | .error r => .error (site ++ [r])
  | .ok code =>
    let assurance :=
      match Assurance.check claims (p.requirements req l b code) with
      | .met => []
      | .unmet failing => failing.map .unmetAssurance
    match site ++ assurance with
    | [] => .ok code
    | refusals => .error refusals

end AssurancePolicyTrial.PlanV0
