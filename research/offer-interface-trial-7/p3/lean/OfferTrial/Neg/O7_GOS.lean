import OfferTrial.T7ChainDefs

/-!
# Trial 7 at F (`49b2f42`): the negation `N_O7_GOS`

PREREGISTRATION.md, section 5.1, rows O6 to O8′, and section 5.4 (a B-own row). One negation
per module. It imports the statements and the copied chain (`T7ChainDefs.lean`), which holds no
outcome row.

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

/-- O7, `generate_own_support`: with one satisfied further requirement, the generation succeeds
and its support begins with the further requirement, not with the code link. -/
theorem N_O7_GOS : ¬ StmtGOS (generateVia feasibleProfileO7 check_of_selectedO7) := fun h => by
  have hf : feasibleVia feasibleProfileO7 (inputO7.withOffers collectedDirect.offers)
      (directAt .rust) = .ok ⟨directAt .rust, rustFitting, direct.realizes, directCode⟩ := rfl
  have hfo := feasibleOffersVia_single rfl hf
  have hs := selectFeasibleVia_single collectedDirect (input := inputO7) rfl (by decide) hfo
    (by unfold missingObjectiveVia; rw [hfo]; rfl) rfl
  have hg := generateVia_eq_ok (hchk := check_of_selectedO7) rfl (Collected.of_ok collectDirect) hs
  obtain ⟨rest, hsup, -, -⟩ := h hg
  -- The head of the right side is the code link whatever `rest` is (`rfl`), so the equation
  -- below has no free variable and `decide` evaluates its negation.
  have hh := (congrArg
    (fun l : List (Assurance.Requirement × List Assurance.Claim) => l.head?.map (·.1.claim))
    hsup).trans (rfl : _ = some codeLinkClaim)
  exact absurd hh (by decide)

end Evidentc.Realization.Trial7
