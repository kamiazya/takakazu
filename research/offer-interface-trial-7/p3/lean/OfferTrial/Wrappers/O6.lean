import Evidentc.Realization.FeasibleExamples

/-!
# Trial 7 at F (`49b2f42`): the wrapper of O6

PREREGISTRATION.md, sections 5.1 to 5.3. The wrapper copy of row O6 alone, so that a
wrapper that does not elaborate stops only its own row (p3/README.md, "Modules"). The line
`-- wrapper <row> <file> <declaration of F>` precedes it; `tools/identity.py` checks that it
is F's declaration with the row's replacement applied once and the declared name changed,
byte for byte. After it, the derived wrappers of this row (not byte copies; each says what differs). Phase M elaborates this module (section 5.3, step 1).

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

-- wrapper O6 Evidentc/Realization/Feasible.lean Offer.feasibleProfile
def feasibleProfileO6 (o : Offer m need conv) (e : o.Member)
    (input : GenerationInput m need conv) (code : Code) : Assurance.Profile :=
  input.request.further.map (·.requirement)

/-- `FeasibleOffer.Valid` with `feasibleProfileO6` in place of `Offer.feasibleProfile` (O6). -/
def ValidO6 (input : GenerationInput m need conv) (f : FeasibleOffer m need conv) : Prop :=
  f.offer.site ∈ input.available ∧ f.offer.fitting = [f.entry] ∧
    f.entry.1.proof = some ⟨f.proof⟩ ∧ f.offer.code? input.name = .ok f.code ∧
    Assurance.check input.claims (feasibleProfileO6 f.offer f.member input f.code) = .met

end

end Evidentc.Realization.Trial7
