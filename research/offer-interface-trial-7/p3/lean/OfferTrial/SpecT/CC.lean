import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): the soundness row `Spec_CC`

PREREGISTRATION.md, section 6.2, B5. Checked by SC (`mains/T7Meta.lean spec CC`). One row per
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

theorem Spec_CC : StmtCC coverCheckSpec := by
  intro α m need conv c f d h
  try dsimp only
  refine ⟨f.covers d h, ?_⟩
  unfold coverCheckSpec
  split
  · rfl
  · next h' => rw [h] at h'; cases h'

end Evidentc.Realization.Trial7
