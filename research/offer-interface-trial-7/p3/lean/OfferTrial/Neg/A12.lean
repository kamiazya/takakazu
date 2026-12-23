import OfferTrial.T7Stmt
import OfferTrial.Wrappers.A12

/-!
# Trial 7 at F (`49b2f42`): the negation `N_A12`

PREREGISTRATION.md, section 5.1, column "Negated proposition" (section 6.1, condition 3). One negation per
module, so that a failure of one does not stop another from elaborating. It imports the
statements (`T7Stmt.lean`) and its own row's wrapper (`Wrappers/A12.lean`) only.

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

/-- A12: with the key `[0]` twice, the copy's decision is never `duplicateKeys`. -/
theorem N_A12 : ¬ StmtDK selectWithA12 := fun h => by
  have h1 := (h (o := natListOrder) (q := leastFirst) (p := [])
    (ks := [dupCand, dupCand])
    (ns := repeated (sortKeys natListOrder ([dupCand, dupCand].map (·.key))))).2
    ⟨by decide, rfl⟩
  have h2 : applyTie natListOrder leastFirst.tie
      (decideSurvivors leastFirst.objectives
        (survivors leastFirst
          (sortByKey natListOrder ([dupCand, dupCand].map (Candidate.facts []))))).2 =
      .duplicateKeys (repeated (sortKeys natListOrder ([dupCand, dupCand].map (·.key)))) := h1
  exact decideSurvivors_ne_duplicateKeys _ _ _ (applyTie_duplicateKeys h2)

end Evidentc.Realization.Trial7
