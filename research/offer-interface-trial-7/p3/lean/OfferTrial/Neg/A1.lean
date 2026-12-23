import OfferTrial.T7Stmt
import OfferTrial.Wrappers.A1

/-!
# Trial 7 at F (`49b2f42`): the negation `N_A1`

PREREGISTRATION.md, section 5.1, column "Negated proposition" (section 6.1, condition 3). One negation per
module, so that a failure of one does not stop another from elaborating. It imports the
statements (`T7Stmt.lean`) and its own row's wrapper (`Wrappers/A1.lean`) only.

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric TieRule)
open Evidentc.Realization.Selection (KeyOrder Facts Candidate Record Decision)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples
open private survivors decideSurvivors decideSurvivors_ne_duplicateKeys
  from Evidentc.Realization.Select

/-- A1: at `needSmall`, `direct`'s contract and Rust, where the accuracy and the site hold. -/
theorem N_A1 : ¬ StmtDU decideFitA1 := fun h => by
  have h1 := h (need := needSmall) (c := direct.contract) (s := .rust) rfl rfl
  have h2 : decideFitA1 (Cover.unknown : Cover needSmall direct.contract) .rust =
      .unknown .accuracy := rfl
  exact absurd (h2.symm.trans h1) (fun e => by cases e)

end Evidentc.Realization.Trial7
