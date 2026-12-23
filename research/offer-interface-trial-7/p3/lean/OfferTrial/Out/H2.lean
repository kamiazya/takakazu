import OfferTrial.Out.Base
import OfferTrial.Wrappers.H2

/-!
# Trial 7 at F (`49b2f42`): the functions of the output mutant H2

`p3/OUTPUT-MUTANTS.md`. It imports `Out/Base.lean` and its own row's wrapper only.

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (TieRule)
open Evidentc.Realization.Selection (KeyOrder Facts Candidate Record Decision)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.GenerateExamples

namespace Grid

/-- The functions of the output mutant H2 (section 5.1). -/
def paramsH2 : Params :=
  { Params.F with candidateId := candidateIdH2, collect := collectVia candidateIdH2,
      generate := fun _ => none }

end Grid

end Evidentc.Realization.Trial7
