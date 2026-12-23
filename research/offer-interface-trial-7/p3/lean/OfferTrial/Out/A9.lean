import OfferTrial.Out.Base
import OfferTrial.Wrappers.A9

/-!
# Trial 7 at F (`49b2f42`): the functions of the output mutant A9

`p3/OUTPUT-MUTANTS.md`. It imports `Out/Base.lean` and its own row's wrapper only; the derived copies before the functions are not byte copies (each `-- derived` line
says what differs from F).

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

-- derived A9 Evidentc/Realization/Offer.lean CandidateId.encode
-- differs from F (Offer.lean:321-322): name; `siteCode c.site` → `siteCodeA9 c.site`.
def encodeA9 (c : CandidateId) : List Nat :=
  siteCodeA9 c.site :: Encoding.model c.impl.model

namespace Grid

/-- The functions of the output mutant A9 (section 5.1). -/
def paramsA9 : Params :=
  { Params.F with le := fun a b => natListLe (encodeA9 a) (encodeA9 b) }

end Grid

end Evidentc.Realization.Trial7
