import OfferTrial.T7Stmt
import OfferTrial.Wrappers.A10

/-!
# Trial 7 at F (`49b2f42`): the negation `N_A10`

PREREGISTRATION.md, section 5.1, column "Negated proposition" (section 6.1, condition 3). One negation per
module, so that a failure of one does not stop another from elaborating. It imports the
statements (`T7Stmt.lean`) and its own row's wrapper (`Wrappers/A10.lean`) only.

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

/-- A10: `direct` in Rust and in WGSL (one model, two sites) have one encoding. -/
theorem N_A10 : ¬ Function.Injective encodeA10 := fun h =>
  absurd (congrArg CandidateId.site
    (h (a₁ := (directAt .rust).candidateId) (a₂ := (directAt .wgsl).candidateId) rfl))
    (by decide)

end Evidentc.Realization.Trial7
