import Evidentc.Realization.FeasibleExamples

/-!
# Trial 7 at F (`49b2f42`): `asksVia`, the derived `asks` with the link as a parameter

`Offer.asks` with its code link as the parameter `L` (p3/README.md, "Statements with several
functions"). It calls no wrapper, so A6 and A7 import it with their own wrapper only. Not a
byte copy; the review checks it by hand.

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
open private selectSorted from Evidentc.Realization.Select

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- `Offer.asks` with the code link given by `L` (for A6 and A7, where `asks` calls the mutated
`linkRequirement`). -/
def asksVia
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement)
    (o : Offer m need conv) (e : o.Member) (req : Request) (b : Bounds need conv)
    (code : Code) : List Assurance.Requirement :=
  [L o req b code, o.entryRequirement e req b code]

end

end Evidentc.Realization.Trial7
