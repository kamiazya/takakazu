import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): the soundness row `Spec_DU`

PREREGISTRATION.md, section 6.2, B5. Checked by SC (`mains/T7Meta.lean spec DU`). One row per
module. It imports `T7SpecDef.lean` only.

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

theorem Spec_DU : StmtDU decideFitSpec := by
  intro α m need c s ha hs
  try dsimp only
  unfold decideFitSpec
  rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hs)]

end Evidentc.Realization.Trial7
