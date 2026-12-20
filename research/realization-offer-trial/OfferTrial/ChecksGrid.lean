import OfferTrial.Cells
import Evidentc.Realization.SelectChecks

-- The grid is computed when the executable runs, not when it starts: a compiled program
-- evaluates closed terms at start-up (deviation D7).
set_option compiler.extract_closed false

/-!
# I: the diagnostics of #834 on the grid (P30, P31)

Builds where `SelectChecks` and the field `own` both exist (C4-min, C4-fix). One line per
derived candidate of each cell of mode "plain" (the empty profile): whether `selectWith`
excludes it at the assurance step; the verdict of `Assurance.check` on its claims for its
profile as asked (`Candidate.profile`); the status of the item `assurance` among the
candidate's own checks (`Selection.Candidate.checks`, before the gating of a list) and in the
diagnostics of the list (`diagnose`); and whether the requirement items of its checks include
its own requirements. `tools/grid_checks.py` reads them.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Selection (Candidate Record Check CheckItem CheckStatus Diagnosis)

def statusStr : CheckStatus → String
  | .conforms => "conforms"
  | .nonconforming _ => "nonconforming"
  | .undecidable _ => "undecidable"
  | .blocked _ => "blocked"
  | .notApplicable => "notApplicable"

def assuranceOf (ks : List Check) : String :=
  ((ks.find? (·.item == .assurance)).map fun k => statusStr k.status).getD "absent"

def flaggedOf (ks : List Check) : Bool :=
  ((ks.find? (·.item == .assurance)).map (·.status.flagged)).getD false

def requirementItems (ks : List Check) : List Assurance.Requirement :=
  ks.filterMap fun k => match k.item with
    | .requirement r => some r
    | _ => none

def checksLines (c : Cell) : List String :=
  let ks := derive c.req c.claims c.offers
  let record := selectWith p0 c.q ks
  let diags := diagnose p0 c.q ks
  ks.map fun k =>
    let own := k.checks p0 c.q
    let gated := ((diags.find? (·.name == k.name)).map (·.checks)).getD []
    let excludedA := record.excluded.any fun e => e.1 == k.name && e.2.any fun x =>
      match x with
      | .unmetAssurance _ => true
      | _ => false
    jobj (c.keys "plain" ++
      [("candidate", jstr k.name),
       ("checkMet", if Assurance.check k.claims (k.profile p0) == .met then "true" else "false"),
       ("decision", jstr (decisionName record.decision)),
       ("diagnoseAssurance", jstr (assuranceOf gated)),
       ("diagnoseFlagged", if flaggedOf gated then "true" else "false"),
       ("excludedAssurance", if excludedA then "true" else "false"),
       ("ownAssurance", jstr (assuranceOf own)),
       ("ownFlagged", if flaggedOf own then "true" else "false"),
       ("ownInItems", if k.own.all (requirementItems own).contains then "true" else "false")])

def allChecksLines (_ : Unit) : List String := cells.flatMap checksLines

end OfferTrial
