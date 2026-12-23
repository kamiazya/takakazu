import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): the selectivity row `Sel_AE`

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

theorem Sel_AE
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement) :
    StmtAE L (asksSel L) := by
  intro α m need conv o e h pf req b code
  try dsimp only
  unfold asksSel
  rw [dif_pos (And.intro h pf)]

end Evidentc.Realization.Trial7
