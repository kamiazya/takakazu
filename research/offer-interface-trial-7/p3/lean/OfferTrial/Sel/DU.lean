import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): the selectivity row `Sel_DU`

PREREGISTRATION.md, section 6.1, condition 5. One row per module. It imports `T7SpecDef.lean` only.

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

theorem Sel_DU : StmtDU decideFitSel := by
  intro α m need c s ha hs
  try dsimp only
  unfold decideFitSel
  rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hs)]

end Evidentc.Realization.Trial7
