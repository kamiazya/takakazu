import PlanCheck.Fixture

/-!
# H12: the `P0` record of the second trial's P12, field by field

H12 backs no unit: it checks the classification of a finding of the second trial
(PREREGISTRATION.md, "The `P0` clause of the second trial's P12"). The record of P2 is the
record of `selectWith Pcommon Q1` on the candidates of the trial; the record of `P0` is that of
`selectWith P0 Q1` on the same candidates with no claims. Each field is compared on its own.
-/

namespace PlanCheck

open Evident.Verification Evidentc.Realization
open Evidentc.Realization.Selection (Candidate Record)

/-- The record of P2: `Pcommon`, `Q1`, the candidates with their claims. -/
def recP2 : Record := selectWith Pcommon Q1 cands

/-- The candidates with no claims. -/
def candsNoClaims : List Candidate := cands.map fun c => { c with claims := [] }

/-- The record of the empty profile `P0` with no claims. -/
def recP0 : Record := selectWith P0 Q1 candsNoClaims

-- guard H12.profile
#guard recP0.profile == some []
-- guard H12.considered
#guard recP0.considered == recP2.considered
-- guard H12.excluded
#guard recP0.excluded == recP2.excluded
-- guard H12.comparison
#guard recP0.comparison == recP2.comparison
-- guard H12.decision
#guard recP0.decision == recP2.decision

/-- H12: the `profile` field of the record of `P0` is the profile given
(`selectWith_profile`). -/
theorem p0_profile : recP0.profile = some P0 :=
  selectWith_profile P0 Q1 candsNoClaims

end PlanCheck
