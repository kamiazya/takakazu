import OfferTrial.T7Stmt
import OfferTrial.T7ChainLemmas
import OfferTrial.Wrappers.O6

/-!
# Trial 7 at F (`49b2f42`): the negation `N_O6_SF`

PREREGISTRATION.md, section 5.1, rows O6 to O8′, and section 5.4 (a B-own row). One negation
per module. It imports the statements, the copied chain
and its lemmas (`T7ChainDefs.lean`, `T7ChainLemmas.lean`; no outcome row) and its own row's
wrapper (`Wrappers/O6.lean`) only.

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (TieRule)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.GenerateExamples

/-- O6, `selectFeasible_ok`: with no claim, `direct` is feasible for O6's profile and selected,
and its code link is not satisfied. -/
theorem N_O6_SF : ¬ StmtSF (selectFeasibleVia feasibleProfileO6)
    (feasibleOffersVia feasibleProfileO6) (feasibleRecordVia feasibleProfileO6)
    (droppedVia feasibleProfileO6) := fun h => by
  have hf : feasibleVia feasibleProfileO6 (inputO6.withOffers collectedDirect.offers)
      (directAt .rust) = .ok ⟨directAt .rust, rustFitting, direct.realizes, directCode⟩ := rfl
  have hfo := feasibleOffersVia_single rfl hf
  have hs := selectFeasibleVia_single collectedDirect (input := inputO6) rfl (by decide) hfo
    (by unfold missingObjectiveVia; rw [hfo]; rfl) rfl
  have hl := (h hs).2.2.2.2.2.2.2.1
  unfold Assurance.Requirement.Satisfied Assurance.Requirement.SatisfiedWith at hl
  obtain ⟨⟨_, hc, _⟩, -⟩ := hl
  exact absurd hc (by simp [inputO6, FeasibleExamples.input])

end Evidentc.Realization.Trial7
