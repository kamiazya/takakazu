import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): the soundness row `Spec_DF`

PREREGISTRATION.md, section 6.2, B5. Checked by SC (`mains/T7Meta.lean spec DF`). One row per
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

theorem Spec_DF : StmtDF decideFitSpec := by
  intro α m need c cv s
  try dsimp only
  unfold decideFitSpec
  split
  · next ha =>
    split
    · next hs =>
      cases cv with
      | covered h =>
        exact ⟨fun _ => ⟨⟨h, rfl⟩, ha, hs⟩, fun _ => ⟨⟨h, ha, hs⟩, rfl⟩⟩
      | notCovered h =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
      | unknown =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
    · next hs =>
      refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, _, h⟩ => absurd h hs⟩
      cases he
  · next ha =>
    refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, h, _⟩ => absurd h ha⟩
    cases he

end Evidentc.Realization.Trial7
