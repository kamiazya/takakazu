import OfferTrial.T7Stmt
import OfferTrial.Wrappers.O6

/-!
# Trial 7 at F (`49b2f42`): the negation `N_O6_CV`

PREREGISTRATION.md, section 5.1, column "Negated proposition" (section 6.1, condition 3). One negation per
module, so that a failure of one does not stop another from elaborating. It imports the
statements (`T7Stmt.lean`) and its own row's wrapper (`Wrappers/O6.lean`) only.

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

/-- O6, `check_of_valid`: with no claim at hand and nothing further, `direct` in Rust is valid
for the copy, and the code link is not satisfied. -/
theorem N_O6_CV : ¬ StmtCV ValidO6 := fun h => by
  -- The code is the closed term `directCode` (`T7Stmt.lean`), not a variable from `obtain`, so
  -- the goal of `decide` below is closed.
  have hcode : (directAt .rust).code? "scale" = .ok directCode := rfl
  have hv : ValidO6 (FeasibleExamples.input [directAt .rust] [])
      ({ offer := directAt .rust, entry := rustFitting, proof := direct.realizes,
         code := directCode } : FeasibleOffer scale needSmall wordConvention) :=
    ⟨by decide, rfl, rfl, hcode, rfl⟩
  exact absurd ((Assurance.Requirement.holds_iff _ _).2 (h hv).2.1) (by decide)

end Evidentc.Realization.Trial7
