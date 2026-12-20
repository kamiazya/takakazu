import OfferTrial.Fixture
import OfferTrial.Harness

/-!
# The cells of oracle A's grid, and the line of its schema

Builds at C1 and later (only the fixture and the harness). Used by `OfferTrial.Grid` and by the
grids of the combinations (`OfferTrial.AllowingGrid`, `OfferTrial.ChecksGrid`).
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization

/-- One cell of the grid: the list, the sites, the request, the quality requirement, the claim
subset, with their names. -/
structure Cell where
  ln : String
  offers : List TrialOffer
  sn : List String
  av : List Site
  rn : String
  req : Request
  qn : String
  q : Quality.Requirement
  m : Nat

/-- The cells in oracle A's order (list, sites, request, quality, subset). -/
def cells : List Cell := Id.run do
  let mut out := #[]
  for (ln, offers) in offerLists do
    for (sn, av) in siteSets do
      for (rn, req) in requests do
        for (qn, q) in qualities do
          for m in List.range 256 do
            out := out.push { ln, offers, sn, av, rn, req, qn, q, m }
  return out.toList

def Cell.claims (c : Cell) : List Assurance.Claim := (subset c.m).map (·.2)

/-- The keys of a cell other than the outcome, as `(key, JSON value)`. -/
def Cell.keys (c : Cell) (mode : String) : List (String × String) :=
  [("claims", jarr ((subset c.m).map (·.1))), ("list", jstr c.ln), ("mode", jstr mode),
   ("quality", jstr c.qn), ("request", jstr c.rn), ("sites", jarr c.sn)]

/-- A line of the schema: the keys of the cell and the outcome, sorted by key. -/
def line (keys : List (String × String)) (decision : String) (names subjects : List String)
    (offer label tieRule : Option String) (check : String) : String :=
  let all := keys ++ [("check", check), ("decision", jstr decision), ("label", jopt label),
    ("names", jarr names), ("offer", jopt offer), ("subjects", jarr subjects),
    ("tieRule", jopt tieRule)]
  jobj (all.mergeSort fun a b => decide (a.1 ≤ b.1))

end OfferTrial
