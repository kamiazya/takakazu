import PlanV0

/-!
# P1a: the empty policy is the strict check at plan time

`Plan.checkUnder_strict` (Amendment 2): under the strict policy of every request, the code of
`Plan.checkUnder` is the result of `PlanV0.check`, the body of `Plan.check` at M0 (`357c838`)
copied verbatim into this package. The proof goes through `Plan.check_eq` of T, whose proof uses
`Plan.policyRequirements_strict` and `Assurance.checkAllowing_nil`.
-/

namespace AssurancePolicyTrial.Plan

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- **P1a.** `(Plan.checkUnder req.strict …).map (·.code)` is `PlanV0.check req …`. -/
theorem checkUnder_strict (req : Request) (claims : List Assurance.Claim) (available : List Site)
    (p : Plan m need) (l : Lowering conv p.chosen) (b : Bounds need conv) (name : String) :
    (Plan.checkUnder req.strict claims available p l b name).map (·.code) =
      PlanV0.check req claims available p l b name :=
  Plan.check_eq req claims available p l b name

end AssurancePolicyTrial.Plan
