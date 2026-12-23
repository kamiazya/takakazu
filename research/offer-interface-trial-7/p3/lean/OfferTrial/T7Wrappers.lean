import Evidentc.Realization.FeasibleExamples

/-!
# Trial 7 at F (`49b2f42`): the wrapper copies

PREREGISTRATION.md, sections 5.1 to 5.3. Each wrapper copy is preceded by a line
`-- wrapper <row> <file> <declaration of F>`; `tools/identity.py` checks that it is F's
declaration with the row's replacement applied once and the declared name changed, byte for
byte, and nothing else. The derived wrappers at the end replace one call of F's text by a call
of a wrapper above (they are not byte copies; p3/README.md, "Statements with several
functions"). Phase M elaborates this file (section 5.3, step 1).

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

/-! ## Wrapper copies (`Range.lean`) -/

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

-- wrapper A3 Evidentc/Realization/Range.lean coverCheck
def coverCheckA3 {c : Contract m need.interface} (f : RangeForm need conv) (d : DomainForm conv c) :
    Cover need c :=
  if h : intervalsSub f.intervals d.intervals = true then .unknown
  else .unknown

variable {c : Contract m need.interface}

-- wrapper A1 Evidentc/Realization/Range.lean decideFit
def decideFitA1 (cv : Cover need c) (s : Site) : FitDecision need c s :=
  if ha : c.accuracy.implies need.accuracy = true then
    if hs : need.sites s = true then
      match cv with
      | .covered h => .fits ⟨h, ha, hs⟩
      | .notCovered h => .unfit .domain fun f => h f.covers
      | .unknown => .unknown .accuracy
    else .unfit .site fun f => hs f.site
  else .unfit .accuracy fun f => ha f.accuracy

-- wrapper A2 Evidentc/Realization/Range.lean decideFit
def decideFitA2 (cv : Cover need c) (s : Site) : FitDecision need c s :=
  if ha : c.accuracy.implies need.accuracy = true then
    if hs : need.sites s = true then
      match cv with
      | .covered h => .unknown .domain
      | .notCovered h => .unfit .domain fun f => h f.covers
      | .unknown => .unknown .domain
    else .unfit .site fun f => hs f.site
  else .unfit .accuracy fun f => ha f.accuracy

-- wrapper H1 Evidentc/Realization/Range.lean decideFit
def decideFitH1 (cv : Cover need c) (s : Site) : FitDecision need c s :=
  if hs : need.sites s = true then
    if ha : c.accuracy.implies need.accuracy = true then
      match cv with
      | .covered h => .fits ⟨h, ha, hs⟩
      | .notCovered h => .unfit .domain fun f => h f.covers
      | .unknown => .unknown .domain
    else .unfit .accuracy fun f => ha f.accuracy
  else .unfit .site fun f => hs f.site

end

/-! ## Wrapper copies (`Offer.lean`) -/

-- wrapper A9 Evidentc/Realization/Offer.lean siteCode
def siteCodeA9 : Site → Nat
  | .rust => 0
  | .wgsl => 0

-- wrapper A10 Evidentc/Realization/Offer.lean CandidateId.encode
def encodeA10 (c : CandidateId) : List Nat :=
  Encoding.model c.impl.model

-- wrapper A8 Evidentc/Realization/Offer.lean errorBound
def errorBoundA8 : Accuracy → Nat
  | .exact => 1
  | .within t => t

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

-- wrapper A4 Evidentc/Realization/Offer.lean Offer.plan?
def planA4 (o : Offer m need conv) (e : o.Member) : Option (Plan m need) :=
  match e.1.fit, e.1.proof with
  | .fits h, some ⟨pf⟩ => none
  | _, _ => none

-- wrapper A6 Evidentc/Realization/Offer.lean Offer.linkRequirement
def linkA6 (o : Offer m need conv) (req : Request) (b : Bounds need conv)
    (code : Code) : Assurance.Requirement where
  claim := codeLinkClaim
  required := req.evidence.toStatus
  subject := some (subject .rust code.print)
  domain := some (o.lowering.range b.intervals)

-- wrapper A7 Evidentc/Realization/Offer.lean Offer.linkRequirement
def linkA7 (o : Offer m need conv) (req : Request) (b : Bounds need conv)
    (code : Code) : Assurance.Requirement where
  claim := codeLinkClaim
  required := .proven
  subject := some (subject o.site code.print)
  domain := some (o.lowering.range b.intervals)

-- wrapper O8′ Evidentc/Realization/Offer.lean Offer.entryRequirement
def entryO8 (o : Offer m need conv) (e : o.Member) (req : Request)
    (b : Bounds need conv) (code : Code) : Assurance.Requirement where
  claim := e.1.claim
  required := req.evidence.toStatus
  subject := some (subject .rust code.print)
  domain := some (o.lowering.range b.intervals)

-- wrapper H2 Evidentc/Realization/Offer.lean Offer.candidateId
def candidateIdH2 (o : Offer m need conv) : CandidateId :=
  ⟨o.implId, if o.label = "copy" then (match o.site with | .rust => .wgsl | .wgsl => .rust)
    else o.site⟩

-- wrapper H3 Evidentc/Realization/Offer.lean Offer.entryRequirement
def entryH3 (o : Offer m need conv) (e : o.Member) (req : Request)
    (b : Bounds need conv) (code : Code) : Assurance.Requirement where
  claim := codeLinkClaim
  required := req.evidence.toStatus
  subject := some (subject o.site code.print)
  domain := some (o.lowering.range b.intervals)

-- wrapper A5 Evidentc/Realization/Offer.lean Offer.asks
def asksA5 (o : Offer m need conv) (e : o.Member) (req : Request) (b : Bounds need conv)
    (code : Code) : List Assurance.Requirement :=
  [o.entryRequirement e req b code]

end

/-! ## Wrapper copies (`Select.lean`) -/

section
variable {K : Type}

-- wrapper A11 Evidentc/Realization/Select.lean KeyOrder.least
def leastA11 {K : Type} (o : KeyOrder K) : List K → Option K
  | [] => none
  | a :: l => some (l.foldl (fun x y => if o.le x y then y else x) a)

-- wrapper A12 Evidentc/Realization/Select.lean select
def selectA12 [DecidableEq K] (o : KeyOrder K) (q : Quality.Requirement)
    (cs : List (Facts K)) : Record K :=
  if true then selectSorted o q (sortByKey o cs)
  else
    { profile := none, considered := sortKeys o (cs.map (·.key)), excluded := [],
      comparison := [],
      decision := .duplicateKeys (repeated (sortKeys o (cs.map (·.key)))) }

end

/-! ## Wrapper copies (`Feasible.lean`) -/

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

-- wrapper O6 Evidentc/Realization/Feasible.lean Offer.feasibleProfile
def feasibleProfileO6 (o : Offer m need conv) (e : o.Member)
    (input : GenerationInput m need conv) (code : Code) : Assurance.Profile :=
  input.request.further.map (·.requirement)

-- wrapper O7 Evidentc/Realization/Feasible.lean Offer.feasibleProfile
def feasibleProfileO7 (o : Offer m need conv) (e : o.Member)
    (input : GenerationInput m need conv) (code : Code) : Assurance.Profile :=
  input.request.further.map (·.requirement) ++ o.asks e input.request input.range.bounds code

end

/-! ## Derived wrappers (not byte copies)

Each is F's definition with one call replaced by the call of a wrapper above, so that it is the
function the mutated library would compute (the reading of `p3/README.md`, "Statements with
several functions"). -/

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- `Offer.asks` with the code link given by `L` (for A6 and A7, where `asks` calls the mutated
`linkRequirement`). -/
def asksVia
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement)
    (o : Offer m need conv) (e : o.Member) (req : Request) (b : Bounds need conv)
    (code : Code) : List Assurance.Requirement :=
  [L o req b code, o.entryRequirement e req b code]

/-- `Offer.values` with `errorBoundA8` in place of `errorBound` (A8). -/
def valuesA8 (o : Offer m need conv) (e : o.Fitting) : List (Quality.Metric × Nat) :=
  [(errorMetric, errorBoundA8 e.1.contract.accuracy)]

/-- `FeasibleOffer.Valid` with `feasibleProfileO6` in place of `Offer.feasibleProfile` (O6). -/
def ValidO6 (input : GenerationInput m need conv) (f : FeasibleOffer m need conv) : Prop :=
  f.offer.site ∈ input.available ∧ f.offer.fitting = [f.entry] ∧
    f.entry.1.proof = some ⟨f.proof⟩ ∧ f.offer.code? input.name = .ok f.code ∧
    Assurance.check input.claims (feasibleProfileO6 f.offer f.member input f.code) = .met

end

section
variable {K : Type}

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
