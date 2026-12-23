import OfferTrial.T7Stmt
import OfferTrial.Wrappers.A11

/-!
# Trial 7 at F (`49b2f42`): the negation `N_A11`

PREREGISTRATION.md, section 5.1, column "Negated proposition" (section 6.1, condition 3). One negation per
module, so that a failure of one does not stop another from elaborating. It imports the
statements (`T7Stmt.lean`) and its own row's wrapper (`Wrappers/A11.lean`) only.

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

/-- A11: on the two keys `[0]` and `[1]`, the copy returns `[1]`, which is not least. -/
theorem N_A11 : ¬ StmtLS leastA11 := fun h =>
  absurd ((h (o := natListOrder) (l := [[0], [1]]) (n := [1])).1 (by decide)).2 (by decide)

end Evidentc.Realization.Trial7
