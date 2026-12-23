import Evidentc.Realization.FeasibleExamples

/-!
# Trial 7 at F (`49b2f42`): the wrapper of A12

PREREGISTRATION.md, sections 5.1 to 5.3. The wrapper copy of row A12 alone, so that a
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
variable {K : Type}

-- wrapper A12 Evidentc/Realization/Select.lean select
def selectA12 [DecidableEq K] (o : KeyOrder K) (q : Quality.Requirement)
    (cs : List (Facts K)) : Record K :=
  if true then selectSorted o q (sortByKey o cs)
  else
    { profile := none, considered := sortKeys o (cs.map (·.key)), excluded := [],
      comparison := [],
      decision := .duplicateKeys (repeated (sortKeys o (cs.map (·.key)))) }

/-- `selectWith` with `selectA12` in place of the private `select` (A12). -/
def selectWithA12 [DecidableEq K] (o : KeyOrder K) (p : Assurance.Profile)
    (q : Quality.Requirement) (cs : List (Candidate K)) : Record K :=
  if (cs.map (·.key)).Nodup ∧ ¬ (cs.map (·.subject)).Nodup then
    { profile := some p, considered := sortKeys o (cs.map (·.key)), excluded := [],
      comparison := [],
      decision := .duplicateSubjects (repeated (sortNames (cs.map (·.subject)))) }
  else { selectA12 o q (cs.map (Candidate.facts p)) with profile := some p }

end

end Evidentc.Realization.Trial7
