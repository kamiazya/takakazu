import Evidentc.Realization.Generate
import Evidentc.Realization.GenerateExamples

/-!
# Trial 7 at F (`49b2f42`): the copied chain of the B-own rows (definitions only)

The choice of p3/CHOICES.md, item 2 (proposal (a), copy the chain). O6, O7 and O8′ change
`Offer.feasibleProfile` (O8′ through `Offer.entryRequirement` and `Offer.asks`). Each function of
F that reaches `feasibleProfile` on the way to `Offer.selectFeasible` and `Offer.generate` is
copied here once, with the profile as its parameter `fp`; the chain with `fp :=
Offer.feasibleProfile` is F's (`ChainF_SF`, `ChainF_GOS` in `T7ChainF.lean`), and with a row's
profile it is what the mutated library computes. This module holds the copied definitions only. Its
imports are F's modules: no wrapper and no trial module, so `Out/` imports it without any lemma. The lemmas are in
`T7ChainLemmas.lean`; O7's `check_of_validO7` and `check_of_selectedO7` are in `Neg/O7_GOS.lean`;
O8′'s profile is in `Wrappers/O8p.lean`.

The copies are **not byte copies**, so `tools/identity.py` does not check them. Each one is
preceded by a line `-- derived <rows> <file> <declaration of F>` and a line listing what differs
from F's text; the independent review checks them by hand against F.

`Offer.generateFrom` carries a proof (F's private `check_of_selected`). The copy takes that proof
as its parameter `hchk : CheckOf fp`, re-proved for F's profile (`check_of_selectedF`,
`T7ChainLemmas.lean`) and for O7 (`check_of_selectedO7`, `Neg/O7_GOS.lean`). For O8′ it is not re-proved: see `p3/CHOICES.md`, item 2.

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (TieRule)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.GenerateExamples

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- The type of `Offer.feasibleProfile`. -/
abbrev ProfileFn (m : α → Nat) (need : Need Site α) (conv : Convention need.interface) : Type :=
  (o : Offer m need conv) → o.Member → GenerationInput m need conv → Code → Assurance.Profile

/-! ## The chain to `Offer.selectFeasible` -/

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.feasible?
-- differs from F (Feasible.lean:191-208): name; the parameter `fp`; line 204
-- `o.feasibleProfile ⟨e.1, e.2.1⟩ input code` → `fp o ⟨e.1, e.2.1⟩ input code`.
def feasibleVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv)
    (o : Offer m need conv) : Except DropReason (FeasibleOffer m need conv) :=
  if o.reservedEntry then .error (.reservedClaim codeLinkClaim) else
  if input.available.contains o.site then
    match o.fitting with
    | [] => .error o.fitDrop
    | [e] =>
      match e.1.proof with
      | none => .error .noProof
      | some ⟨pf⟩ =>
        match o.code? input.name with
        | .error r => .error (.notGenerated r)
        | .ok code =>
          match Assurance.check input.claims (fp o ⟨e.1, e.2.1⟩ input code) with
          | .met => .ok ⟨o, e, pf, code⟩
          | .unmet failing => .error (.unmetAssurance failing)
    | fs => .error (.ambiguous fs.length)
  else .error (.siteUnavailable o.site)

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.feasibleOffers
-- differs from F (Feasible.lean:211-212): name; `fp`; `o.feasible? input` → `feasibleVia fp input o`.
def feasibleOffersVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    List (FeasibleOffer m need conv) :=
  input.offers.filterMap fun o => (feasibleVia fp input o).toOption

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.droppedRaw
-- differs from F (Feasible.lean:215-219): name; `fp`; `o.feasible? input` → `feasibleVia fp input o`.
def droppedRawVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    List (CandidateId × DropReason) :=
  input.offers.filterMap fun o =>
    match feasibleVia fp input o with
    | .error r => some (o.candidateId, r)
    | .ok _ => none

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.dropped
-- differs from F (Feasible.lean:227-228): name; `fp`; `Offer.droppedRaw input` →
-- `droppedRawVia fp input`.
def droppedVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    List (CandidateId × DropReason) :=
  sortDrops (droppedRawVia fp input)

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.feasibleCandidates
-- differs from F (Feasible.lean:231-233): name; `fp`; `Offer.feasibleOffers input` →
-- `feasibleOffersVia fp input`.
def feasibleCandidatesVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    List (Selection.Candidate CandidateId) :=
  (feasibleOffersVia fp input).map (·.candidate input.claims)

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.feasibleRecord
-- differs from F (Feasible.lean:242-245): name; `fp`; `Offer.feasibleCandidates input` →
-- `feasibleCandidatesVia fp input`.
def feasibleRecordVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    Selection.Record CandidateId :=
  match input.profile with
  | [] => selectWith CandidateId.order [] input.quality (feasibleCandidatesVia fp input)
  | p => unrunRecord p

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.findFeasible
-- differs from F (Feasible.lean:275-277): name; `fp`; `Offer.feasibleOffers input` →
-- `feasibleOffersVia fp input`.
def findFeasibleVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv)
    (k : CandidateId) : Option (FeasibleOffer m need conv) :=
  (feasibleOffersVia fp input).find? (·.offer.candidateId == k)

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.missingObjective
-- differs from F (Feasible.lean:293-294): name; `fp`; `Offer.feasibleOffers input` →
-- `feasibleOffersVia fp input`.
def missingObjectiveVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    Option Quality.Metric :=
  input.quality.objectives.find? fun mt => (feasibleOffersVia fp input).any fun f => !f.hasValue mt

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean selectAmong
-- differs from F (Feasible.lean:297-309): name, not private; `fp`; `Offer.feasibleRecord input`
-- → `feasibleRecordVia fp input`; `Offer.findFeasible input k` → `findFeasibleVia fp input k`
-- (twice); `Offer.dropped input` → `droppedVia fp input` (five times).
def selectAmongVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    Except Offer.Refused (Offer.Selected m need conv) :=
  let r := feasibleRecordVia fp input
  match r.decision with
  | .chosen k _ =>
    match findFeasibleVia fp input k with
    | some f => .ok ⟨f, r, droppedVia fp input, none⟩
    | none => .error ⟨r, droppedVia fp input, .notChosen⟩
  | .tieBroken k _ =>
    match findFeasibleVia fp input k with
    | some f => .ok ⟨f, r, droppedVia fp input, some input.quality.tie⟩
    | none => .error ⟨r, droppedVia fp input, .notChosen⟩
  | _ => .error ⟨r, droppedVia fp input, .notChosen⟩

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean selectChecked
-- differs from F (Feasible.lean:313-321): name, not private; `fp`; `Offer.missingObjective input`
-- → `missingObjectiveVia fp input`; `Offer.dropped input` → `droppedVia fp input` (three times);
-- `selectAmong input` → `selectAmongVia fp input`.
def selectCheckedVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    Except Offer.Refused (Offer.Selected m need conv) :=
  match input.profile, Offer.reservedClaims input, missingObjectiveVia fp input with
  | _ :: _, _, _ =>
    .error ⟨unrunRecord input.profile, droppedVia fp input, .profileUnsupported⟩
  | [], k :: _, _ => .error ⟨unrunRecord input.profile, droppedVia fp input, .reservedClaim k⟩
  | [], [], some mt =>
    .error ⟨unrunRecord input.profile, droppedVia fp input, .missingObjective mt⟩
  | [], [], none => selectAmongVia fp input

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.selectFeasible
-- differs from F (Feasible.lean:326-328): name; `fp`; `selectChecked` → `selectCheckedVia fp`.
def selectFeasibleVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv)
    (c : Collected input.offers) : Except Offer.Refused (Offer.Selected m need conv) :=
  selectCheckedVia fp (input.withOffers c.offers)

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean FeasibleOffer.Valid
-- differs from F (Feasible.lean:337-341): name; `fp`; line 341 `f.offer.feasibleProfile f.member
-- input f.code` → `fp f.offer f.member input f.code`.
def ValidVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv)
    (f : FeasibleOffer m need conv) : Prop :=
  f.offer.site ∈ input.available ∧ f.offer.fitting = [f.entry] ∧
    f.entry.1.proof = some ⟨f.proof⟩ ∧ f.offer.code? input.name = .ok f.code ∧
    Assurance.check input.claims (fp f.offer f.member input f.code) = .met

/-! ## The chain to `Offer.generate` -/

/-- The proof that `Offer.generateFrom` needs (F's private `check_of_selected`,
Generate.lean:424-430), for the profile `fp`. -/
abbrev CheckOf (fp : ProfileFn m need conv) : Prop :=
  ∀ {input : GenerationInput m need conv} {c : Collected input.offers}
    {s : Offer.Selected m need conv}, selectFeasibleVia fp input c = .ok s →
    Plan.check input.request input.claims input.available s.chosen.plan s.chosen.offer.lowering
      input.range.bounds input.name = .ok s.chosen.code

-- derived O7 Evidentc/Realization/Generate.lean Offer.recordOf
-- differs from F (Generate.lean:410-420): name; `fp`; line 414
-- `s.chosen.offer.feasibleProfile s.chosen.member input code` →
-- `fp s.chosen.offer s.chosen.member input code`.
def recordOfVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv)
    (s : Offer.Selected m need conv) (code : Code) : Offer.GenerationRecord where
  chosen := s.chosen.offer.candidateId
  claim := s.chosen.entry.1.claim
  support := (fp s.chosen.offer s.chosen.member input code).map
    fun r => (r, supportingClaims input.claims r)
  dropped := Offer.reportDrops s.dropped
  selection := Offer.report s.record
  tieRule := s.tieRule
  path := Offer.GenerationPath.at s.chosen.offer.site
  merged := [s.chosen.offer.label]

-- derived O7 Evidentc/Realization/Generate.lean Offer.generateFrom
-- differs from F (Generate.lean:447-456): name; the parameters `fp` and `hchk`;
-- `Offer.selectFeasible (input) os` → `selectFeasibleVia fp input os`;
-- `check_of_selected hs` → `hchk hs` (twice); `Offer.recordOf input s` → `recordOfVia fp input s`.
def generateFromVia (fp : ProfileFn m need conv) (hchk : CheckOf fp)
    (input : GenerationInput m need conv) (_hp : input.profile = []) :
    Except Offer.GenerationRefusal (Offer.Generated m need conv) :=
  match Collected.of input.offers with
  | .error cs => .error (.collisions (sortCollisions cs))
  | .ok os =>
    match hs : selectFeasibleVia fp input os with
    | .error r =>
      .error (.selection (Offer.report r.record) (Offer.reportDrops r.dropped) r.reason)
    | .ok s => .ok ⟨s.chosen, Offer.checkedCode input s (hchk hs),
        recordOfVia fp input s (Offer.checkedCode input s (hchk hs))⟩

-- derived O7 Evidentc/Realization/Generate.lean Offer.generate
-- differs from F (Generate.lean:460-464): name; the parameters `fp` and `hchk`;
-- `Offer.generateFrom input hp` → `generateFromVia fp hchk input hp`.
def generateVia (fp : ProfileFn m need conv) (hchk : CheckOf fp)
    (input : GenerationInput m need conv) :
    Except Offer.GenerationRefusal (Offer.Generated m need conv) :=
  match hp : input.profile with
  | [] => generateFromVia fp hchk input hp
  | _ :: _ => .error .profileUnsupported

end

end Evidentc.Realization.Trial7
