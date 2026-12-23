import OfferTrial.T7Stmt
import OfferTrial.T7Wrappers

/-!
# Trial 7 at F (`49b2f42`): the negation `N_A6`

PREREGISTRATION.md, section 5.1, column "Negated proposition" (section 6.1, condition 3). One negation per
module, so that a failure of one does not stop another from elaborating. It imports the
statements (`T7Stmt.lean`) and the wrappers (`T7Wrappers.lean`) only.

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

/-- A6: the subject of the code link names Rust for a WGSL offer. -/
theorem N_A6 : ¬ StmtAL linkA6 (asksVia linkA6) := fun h =>
  absurd (h (directAt .wgsl) (directMember .wgsl) askProven boundsSmall codeW).2.2.1 (by decide)

end Evidentc.Realization.Trial7
