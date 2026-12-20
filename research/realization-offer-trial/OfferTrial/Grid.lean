import OfferTrial.Fixture
import OfferTrial.Harness
import OfferTrial.Path
import OfferTrial.Cells

-- The grid is computed when the executable runs, not when it starts: a compiled program
-- evaluates closed terms at start-up (deviation D7).
set_option compiler.extract_closed false

/-!
# The grid of oracle A, as the product decides it (P16 to P21, P32(a))

One line per cell, in oracle A's schema and order (oracle/SELECT_SPEC.md): mode "plain" by the
use path `plainUse` (C2 and later), and mode "feasible" by `feasibleUse` (C6a and later; the
part between the markers is removed for a combination without `Feasible`).

Besides the line of the schema, an auxiliary line per cell where an offer is returned
(`auxPlainLines`, `auxFeasibleLines`): the result of `Offer.check` on that offer, the result of
`Plan.check` (unit 3) on its plan with the same inputs, and the label of its generated text.
`compare.py` and `tools/grid_checks.py` read them; they decide nothing here.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Selection (Decision)

/-- The label of the text generated for an offer (`T?` when none is generated). -/
def offerLabel (o : TrialOffer) : String := labelOf ((textOf o).getD "")

/-- The `check` key in mode "plain": `passes` when `Offer.check` gives code whose text has the
offer's label; the reasons otherwise. A result that oracle A has no form for is written so that
it differs from every oracle line. -/
def checkKey (o : TrialOffer) : Option (Except (List Refusal) Code) → String
  | some (.ok code) =>
    if labelOf code.print == offerLabel o then jstr "passes"
    else jstr ("passes with the text " ++ labelOf code.print)
  | some (.error rs) => jarr (rs.map refusalStr)
  | none => jstr "no plan"

/-- `Plan.check` on the plan of the offer, with the same inputs (unit 3). -/
def planCheckOf (c : Cell) (o : TrialOffer) : Option (Except (List Refusal) Code) :=
  match o.fit with
  | .fits h => some (Plan.check c.req c.claims c.av ⟨o.chosen, h⟩ o.lowering bT "scale")
  | .unfit _ _ => none

def resultStrs : Option (Except (List Refusal) Code) → List String
  | some r => checkStrs r
  | none => ["no plan"]

/-! ## Mode "plain" -/

def plainLine (c : Cell) : String :=
  let keys := c.keys "plain"
  match plainUse c.req bT c.claims c.av c.q c.offers with
  | .ok (o, res) =>
    line keys "chosen" [o.chosen.name] [] (some o.chosen.name) (some (offerLabel o)) none
      (checkKey o res)
  | .error d =>
    line keys (decisionName d) (decisionNames d) (decisionSubjects d) none none none "null"

def auxPlainLine (c : Cell) : Option String :=
  match plainUse c.req bT c.claims c.av c.q c.offers with
  | .ok (o, res) =>
    some (jobj (c.keys "plain" ++
      [("label", jstr (offerLabel o)), ("offer", jstr o.chosen.name),
       ("offerCheck", jarr (resultStrs res)), ("planCheck", jarr (resultStrs (planCheckOf c o)))]))
  | .error _ => none

def plainLines (_ : Unit) : List String := cells.map plainLine
def auxPlainLines (_ : Unit) : List String := cells.filterMap auxPlainLine

-- BEGIN feasible
/-! ## Mode "feasible" -/

def tieKey : Option Evident.Computation.Quality.TieRule → Option String
  | some .leastName => some "leastName"
  | some .refuse => some "refuse"
  | none => none

def feasibleLine (c : Cell) : String :=
  let keys := c.keys "feasible"
  match feasibleUse c.req bT c.claims c.av c.q c.offers with
  | .ok (s, _) =>
    line keys (decisionName s.record.decision) (decisionNames s.record.decision)
      (decisionSubjects s.record.decision) (some s.offer.chosen.name)
      (some (offerLabel s.offer)) (tieKey s.tieRule) "null"
  | .error d =>
    line keys (decisionName d) (decisionNames d) (decisionSubjects d) none none none "null"

def auxFeasibleLine (c : Cell) : Option String :=
  match feasibleUse c.req bT c.claims c.av c.q c.offers with
  | .ok (s, res) =>
    some (jobj (c.keys "feasible" ++
      [("label", jstr (offerLabel s.offer)), ("offer", jstr s.offer.chosen.name),
       ("offerCheck", jarr (resultStrs res)),
       ("planCheck", jarr (resultStrs (planCheckOf c s.offer)))]))
  | .error _ => none

def feasibleLines (_ : Unit) : List String := cells.map feasibleLine
def auxFeasibleLines (_ : Unit) : List String := cells.filterMap auxFeasibleLine
-- END feasible


end OfferTrial
