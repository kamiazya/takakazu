import OfferTrial.T7Stmt
import OfferTrial.Wrappers.A8

/-!
# Trial 7 at F (`49b2f42`): the negation `N_A8`

PREREGISTRATION.md, section 5.1, column "Negated proposition" (section 6.1, condition 3). One negation per
module, so that a failure of one does not stop another from elaborating. It imports the
statements (`T7Stmt.lean`) and its own row's wrapper (`Wrappers/A8.lean`) only.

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

/-- A8, written against `StmtVE` with both varied functions (`valuesA8`, `errorBoundA8`). By
reading, the statement is **true** under A8: its first conjunct holds by definition and its
second holds with the bound `1` at an exact contract (`PREDICTIONS-BY-READING.md`, A8). This
negation is therefore predicted not to elaborate (condition 3 fails: not caught). It is kept as
the registered row and not changed to escape that prediction. -/
theorem N_A8 : ¬ StmtVE valuesA8 errorBoundA8 := fun h =>
  absurd (h directTestedAt testedFitting).1 (by decide)

end Evidentc.Realization.Trial7
