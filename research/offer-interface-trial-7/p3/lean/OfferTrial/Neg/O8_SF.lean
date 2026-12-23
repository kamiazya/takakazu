import OfferTrial.T7Stmt
import OfferTrial.T7ChainLemmas
import OfferTrial.Wrappers.O8p

/-!
# Trial 7 at F (`49b2f42`): the negation `N_O8_SF`

PREREGISTRATION.md, section 5.1, rows O6 to O8′, and section 5.4 (a B-own row). One negation
per module. It imports the statements, the copied chain
and its lemmas (`T7ChainDefs.lean`, `T7ChainLemmas.lean`; no outcome row) and its own row's
wrapper (`Wrappers/O8p.lean`) only.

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

/-- O8′, `selectFeasible_ok`: `fixed` in WGSL is feasible for O8′'s profile with the entry's
claim about its text at Rust, and its plan does not pass `Plan.check`, which asks that claim
about its text at WGSL. -/
theorem N_O8_SF : ¬ StmtSF (selectFeasibleVia feasibleProfileO8)
    (feasibleOffersVia feasibleProfileO8) (feasibleRecordVia feasibleProfileO8)
    (droppedVia feasibleProfileO8) := fun h => by
  have hf : feasibleVia feasibleProfileO8 (inputO8.withOffers collectedFixed.offers) fixedAt =
      .ok ⟨fixedAt, fixedFitting, fixed.realizes, fixedCode⟩ := rfl
  have hfo := feasibleOffersVia_single rfl hf
  have hs := selectFeasibleVia_single collectedFixed (input := inputO8) rfl (by decide) hfo
    (by unfold missingObjectiveVia; rw [hfo]; rfl) rfl
  have hall := Assurance.check_met_iff.1 (Plan.check_ok_iff.1 (h hs).2.2.2.2.2.2.1).2.2
  exact absurd ((Assurance.Requirement.holds_iff _ _).2 (hall _ (List.mem_cons_self ..)))
    (by decide)

end Evidentc.Realization.Trial7
