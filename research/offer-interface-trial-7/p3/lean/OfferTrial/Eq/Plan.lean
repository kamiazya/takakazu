import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): `Sel_PS_differs` and `NStmtEq_Plan`

PREREGISTRATION.md, section 6.1, condition 5 ("value differs") and section 6.4 (the negative
control of selectivity, which is proved from it, so both are in this module). It imports
`T7SpecDef.lean` only.

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples

theorem Sel_PS_differs : planSel (directAt .rust) (directMember .rust) ≠
    planSpec (directAt .rust) (directMember .rust) := fun e =>
  absurd (congrArg (Option.map Plan.claim) e) (by decide)

theorem NStmtEq_Plan : ¬ StmtEqPlan planSel := fun h =>
  Sel_PS_differs (h (directAt .rust) (directMember .rust))

end Evidentc.Realization.Trial7
