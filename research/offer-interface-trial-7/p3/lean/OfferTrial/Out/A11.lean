import OfferTrial.Out.Base
import OfferTrial.Wrappers.A11

/-!
# Trial 7 at F (`49b2f42`): the functions of the output mutant A11

`p3/OUTPUT-MUTANTS.md`. It imports `Out/Base.lean` and its own row's wrapper only; the derived copies before the functions are not byte copies (each `-- derived` line
says what differs from F).

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (TieRule)
open Evidentc.Realization.Selection (KeyOrder Facts Candidate Record Decision)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.GenerateExamples

open private survivors decideSurvivors from Evidentc.Realization.Select

section
variable {K : Type}

-- derived A11 Evidentc/Realization/Select.lean applyTie
-- differs from F (Select.lean:750-753): name; `o.least names` → `leastA11 o names`.
def applyTieA11 (o : KeyOrder K) : TieRule → Decision K → Decision K
  | .leastName, .tie names =>
    ((leastA11 o names).map fun n => Decision.tieBroken n names).getD (.tie names)
  | _, d => d

-- derived A11 Evidentc/Realization/Select.lean selectSorted
-- differs from F (Select.lean:771-778): name; not private; `applyTie o` → `applyTieA11 o`.
def selectSortedA11 (o : KeyOrder K) (q : Quality.Requirement) (cs : List (Facts K)) :
    Record K where
  profile := none
  considered := cs.map (·.key)
  excluded := (cs.map fun c => (c.key, exclusions q c)).filter fun e => !e.2.isEmpty
  comparison := (decideSurvivors q.objectives (survivors q cs)).1
  decision := applyTieA11 o q.tie (decideSurvivors q.objectives (survivors q cs)).2

-- derived A11 Evidentc/Realization/Select.lean select
-- differs from F (Select.lean:784-791): name; not private; `selectSorted o` →
-- `selectSortedA11 o`.
def selectA11 [DecidableEq K] (o : KeyOrder K) (q : Quality.Requirement)
    (cs : List (Facts K)) : Record K :=
  if (cs.map (·.key)).Nodup then selectSortedA11 o q (sortByKey o cs)
  else
    { profile := none, considered := sortKeys o (cs.map (·.key)), excluded := [],
      comparison := [],
      decision := .duplicateKeys (repeated (sortKeys o (cs.map (·.key)))) }

-- derived A11 Evidentc/Realization/Select.lean selectWith
-- differs from F (Select.lean:801-810): name; `select o` → `selectA11 o`.
def selectWithA11 [DecidableEq K] (o : KeyOrder K) (p : Assurance.Profile)
    (q : Quality.Requirement) (cs : List (Candidate K)) : Record K :=
  if (cs.map (·.key)).Nodup ∧ ¬ (cs.map (·.subject)).Nodup then
    { profile := some p, considered := sortKeys o (cs.map (·.key)), excluded := [],
      comparison := [],
      decision := .duplicateSubjects
        (repeated (sortNames (cs.map (·.subject)))) }
  else { selectA11 o q (cs.map (Candidate.facts p)) with profile := some p }

end

namespace Grid

/-- The functions of the output mutant A11 (section 5.1). -/
def paramsA11 : Params :=
  { Params.F with selectWith := selectWithA11 CandidateId.order }

end Grid

end Evidentc.Realization.Trial7
