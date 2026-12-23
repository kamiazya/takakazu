import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): the selectivity row `Sel_CC`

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

theorem Sel_CC : StmtCC coverCheckSel := by
  intro α m need conv c f d h
  try dsimp only
  refine ⟨f.covers d h, ?_⟩
  unfold coverCheckSel
  rw [dif_pos h]

end Evidentc.Realization.Trial7
