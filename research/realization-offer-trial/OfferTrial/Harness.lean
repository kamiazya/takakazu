import OfferTrial.Base
import Evidentc.Realization.Select

/-!
# The harness: how the trial writes what the product returns

Only rendering: a refusal, a decision, the result of a check, as the strings of oracle A's
schema. Nothing here decides anything about a candidate. It builds at C1 and later.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Selection (Decision)

/-- A refusal as oracle A writes the reasons of `check`; a refusal that oracle A has no form
for is written `other:` and its representation, so that it differs from every oracle line. -/
def refusalStr : Refusal → String
  | .siteUnavailable s => "siteUnavailable:" ++ siteName s
  | .unmetAssurance r => "unmet:" ++ r.claim
  | r => "other:" ++ (repr r).pretty 1000000

/-- The result of a check: `passes` with the label of the text, or the reasons. -/
def checkStrs : Except (List Refusal) Code → List String
  | .ok code => ["passes:" ++ labelOf code.print]
  | .error rs => rs.map refusalStr

/-- The name of a decision in oracle A's schema. -/
def decisionName : Decision → String
  | .chosen .. => "chosen"
  | .tieBroken .. => "tieBroken"
  | .tie _ => "tie"
  | .undetermined .. => "undetermined"
  | .duplicateNames _ => "duplicateNames"
  | .duplicateSubjects _ => "duplicateSubjects"
  | .refused => "refused"

/-- The names of a decision in oracle A's schema, as the product gives them. -/
def decisionNames : Decision → List String
  | .chosen n _ => [n]
  | .tieBroken _ names => names
  | .tie names => names
  | .undetermined names _ => names
  | .duplicateNames names => names
  | _ => []

/-- The subjects of a decision, as `site:label`, sorted (oracle A's schema). -/
def decisionSubjects : Decision → List String
  | .duplicateSubjects ss => (ss.map subjectLabel).mergeSort fun a b => decide (a ≤ b)
  | _ => []

end OfferTrial
