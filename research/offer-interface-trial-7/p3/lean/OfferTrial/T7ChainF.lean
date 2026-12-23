import OfferTrial.T7Stmt
import OfferTrial.T7ChainLemmas

/-!
# Trial 7 at F (`49b2f42`): the copied chain at F's profile is F's

`ChainF_SF` and `ChainF_GOS`: the statements at the copies of `T7ChainDefs.lean` with
`fp := Offer.feasibleProfile` follow from F's own theorems. A check of the copies for the review
by hand (`CHOICES.md`, item 2), not IS and not an outcome row; it is in its own module so that
its failure does not stop the negations.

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

/-- **The copied chain with F's profile is F's**, by definitional unfolding: the statements at the
copies with `fp := Offer.feasibleProfile` follow from F's own theorems. A check of the copies for
the hand review, not IS (IS compares `IS_SF` and `IS_GOS` of `T7Stmt.lean`, which name F's
functions, with the listed theorems by `Expr.eqv`). -/
theorem ChainF_SF : StmtSF (selectFeasibleVia Offer.feasibleProfile)
    (feasibleOffersVia Offer.feasibleProfile) (feasibleRecordVia Offer.feasibleProfile)
    (droppedVia Offer.feasibleProfile) := by
  intro α m need conv input c s h
  exact Offer.selectFeasible_ok (show Offer.selectFeasible input c = .ok s from h)

theorem ChainF_GOS : StmtGOS (generateVia Offer.feasibleProfile check_of_selectedF) := by
  intro α m need conv input g h
  exact Offer.generate_own_support (show Offer.generate input = .ok g from h)

end Evidentc.Realization.Trial7
