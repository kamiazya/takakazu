import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): the soundness row `Spec_PS`

PREREGISTRATION.md, section 6.2, B5. Checked by SC (`mains/T7Meta.lean spec PS`). One row per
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

theorem Spec_PS : StmtPS planSpec := by
  intro α m need conv o e
  try dsimp only
  constructor
  · rintro ⟨p, hq⟩
    unfold planSpec at hq
    rcases hf : e.1.fit with h | ⟨why, h⟩ | why <;> rcases hpr : e.1.proof with _ | ⟨pf⟩ <;>
      simp only [hf, hpr] at hq <;> first | exact ⟨⟨h, rfl⟩, rfl⟩ | cases hq
  · rintro ⟨⟨h, hf⟩, hs⟩
    obtain ⟨⟨pf⟩, hpr⟩ := Option.isSome_iff_exists.1 hs
    refine ⟨o.planOf e h pf, ?_⟩
    unfold planSpec
    rw [hf, hpr]

end Evidentc.Realization.Trial7
