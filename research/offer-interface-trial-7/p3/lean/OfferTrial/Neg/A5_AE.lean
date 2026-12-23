import OfferTrial.T7Stmt
import OfferTrial.Wrappers.A5

/-!
# Trial 7 at F (`49b2f42`): the negation `N_A5_AE`

PREREGISTRATION.md, section 5.1, column "Negated proposition" (section 6.1, condition 3). One negation per
module, so that a failure of one does not stop another from elaborating. It imports the
statements (`T7Stmt.lean`) and its own row's wrapper (`Wrappers/A5.lean`) only.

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

/-- A5, `asks_eq`: one ask instead of two (`direct` in Rust, whose entry fits). -/
theorem N_A5_AE : ¬ StmtAE Offer.linkRequirement asksA5 := fun h => by
  obtain ⟨hf, _⟩ := directRust_fits
  have hlen := congrArg List.length
    (h (directAt .rust) (directMember .rust) hf direct.realizes askProven boundsSmall codeW)
  -- `hlen` mentions `hf` (in `planOf`); both lengths reduce to numerals, so `show` states it as a
  -- closed equation and `decide` sees no free variable.
  exact absurd (show (1 : Nat) = 2 from hlen) (by decide)

end Evidentc.Realization.Trial7
