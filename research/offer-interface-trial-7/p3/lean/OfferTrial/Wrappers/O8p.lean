import Evidentc.Realization.FeasibleExamples

/-!
# Trial 7 at F (`49b2f42`): the wrapper of O8′

PREREGISTRATION.md, sections 5.1 to 5.3. The wrapper copy of row O8′ alone, so that a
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

-- wrapper O8′ Evidentc/Realization/Offer.lean Offer.entryRequirement
def entryO8 (o : Offer m need conv) (e : o.Member) (req : Request)
    (b : Bounds need conv) (code : Code) : Assurance.Requirement where
  claim := e.1.claim
  required := req.evidence.toStatus
  subject := some (subject .rust code.print)
  domain := some (o.lowering.range b.intervals)

-- derived O8′ Evidentc/Realization/Offer.lean Offer.asks
-- differs from F (Offer.lean:457-459): name; line 459 `o.entryRequirement e req b code` →
-- `entryO8 o e req b code`.
def asksO8 (o : Offer m need conv) (e : o.Member) (req : Request) (b : Bounds need conv)
    (code : Code) : List Assurance.Requirement :=
  [o.linkRequirement req b code, entryO8 o e req b code]

-- derived O8′ Evidentc/Realization/Feasible.lean Offer.feasibleProfile
-- differs from F (Feasible.lean:182-184): name; line 184 `o.asks e` → `asksO8 o e`.
def feasibleProfileO8 (o : Offer m need conv) (e : o.Member)
    (input : GenerationInput m need conv) (code : Code) : Assurance.Profile :=
  asksO8 o e input.request input.range.bounds code ++ input.request.further.map (·.requirement)

end

end Evidentc.Realization.Trial7
