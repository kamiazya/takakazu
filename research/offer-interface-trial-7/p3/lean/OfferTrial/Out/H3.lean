import OfferTrial.Out.Base
import OfferTrial.Wrappers.H3

/-!
# Trial 7 at F (`49b2f42`): the functions of the output mutant H3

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

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

-- derived H3 Evidentc/Realization/Offer.lean Offer.asks
-- differs from F (Offer.lean:457-459): name; line 459 `o.entryRequirement e req b code` →
-- `entryH3 o e req b code`.
def asksH3 (o : Offer m need conv) (e : o.Member) (req : Request) (b : Bounds need conv)
    (code : Code) : List Assurance.Requirement :=
  [o.linkRequirement req b code, entryH3 o e req b code]

end

namespace Grid

/-- The functions of the output mutant H3 (section 5.1). -/
def paramsH3 : Params :=
  Params.withAsks asksH3

end Grid

end Evidentc.Realization.Trial7
