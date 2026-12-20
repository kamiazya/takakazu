import Evidentc.Realization.Offer
-- BEGIN feasible
import Evidentc.Realization.Feasible
-- END feasible

/-!
# The use path (P23-O, P23-F)

The functions that go from offers to code: the selection of the product, then its check.
Nothing else is written here: no text, no name of a realization, no comparison or lookup on a
name, and no candidate built by hand. The fixture is in other files. The part between the
markers BEGIN feasible and END feasible needs the module Feasible; `tools/modules.py` removes
it, with its import, for a combination without that module.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Selection (Decision)

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- G1. The plain use: `Offer.select` under the empty profile, then `Offer.check` of the offer
it gives, with the same claims. -/
def plainUse (req : Request) (b : Bounds need conv) (claims : List Assurance.Claim)
    (available : List Site) (q : Quality.Requirement) (offers : List (Offer m need conv)) :
    Except Decision (Offer m need conv × Option (Except (List Refusal) Code)) :=
  (Offer.select req b claims "scale" [] q offers).map fun o =>
    (o, o.check req claims available b "scale")

-- BEGIN feasible
/-- G2. The feasible use: `Offer.selectFeasible` under the empty profile, then `Offer.check` of
the offer it returns, with the same claims. -/
def feasibleUse (req : Request) (b : Bounds need conv) (claims : List Assurance.Claim)
    (available : List Site) (q : Quality.Requirement) (offers : List (Offer m need conv)) :
    Except Decision (Offer.Selected m need conv × Option (Except (List Refusal) Code)) :=
  (Offer.selectFeasible req b claims available "scale" [] q offers).map fun s =>
    (s, s.offer.check req claims available b "scale")
-- END feasible

end

end OfferTrial
