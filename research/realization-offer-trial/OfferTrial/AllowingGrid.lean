import OfferTrial.Cells

-- The grid is computed when the executable runs, not when it starts: a compiled program
-- evaluates closed terms at start-up (deviation D7).
set_option compiler.extract_closed false

/-!
# I: the allowing path of #829 on the grid (P27, P28)

Builds where `selectWithAllowing` and the field `own` both exist (C3-min, C3-fix). One line per
cell of mode "plain" (derived candidates, no site filter, the empty profile; with nothing
allowed): whether the record of `selectWithAllowing` is the record of `selectWith`, the names
of the candidates whose own requirements the claims do not meet, and the names that each
record excludes at the assurance step. `tools/grid_checks.py` reads them.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Selection (Candidate Record Exclusion)

/-- The names that a record excludes with a reason of the assurance step. -/
def assuranceExcluded (r : Record) : List String :=
  (r.excluded.filter fun e => e.2.any fun x => match x with
    | .unmetAssurance _ => true
    | _ => false).map (·.1)

/-- The names of the candidates whose own requirements the claims do not meet. -/
def ownUnmet (ks : List Candidate) : List String :=
  (ks.filter fun c => Assurance.check c.claims c.own != .met).map (·.name)

def allowingLine (c : Cell) : String :=
  let ks := derive c.req c.claims c.offers
  let plain := selectWith p0 c.q ks
  let allowing := (selectWithAllowing [] c.q ks).record
  jobj (c.keys "plain" ++
    [("allowingDecision", jstr (decisionName allowing.decision)),
     ("allowingExcludedAssurance", jarr (assuranceExcluded allowing)),
     ("ownUnmet", jarr (ownUnmet ks)),
     ("plainDecision", jstr (decisionName plain.decision)),
     ("plainExcludedAssurance", jarr (assuranceExcluded plain)),
     ("same", if allowing == plain then "true" else "false")])

def allowingLines (_ : Unit) : List String := cells.map allowingLine

end OfferTrial
