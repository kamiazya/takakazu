import RealizationEvidence.Common

/-!
# Design B: a candidate realization above `Realization`

`CandidateRealization` holds what a `Realization` holds except the proof: its statement
(`Statement`) is a proposition that nothing asserts. A `Realization` is the special case of a
candidate with a proof of its statement (`toSub`/`ofSub`, round trips by `rfl`).

An `Adopted` candidate for a need carries the product's `Convention` and `Bounds` for the need,
so the range of its ask is computed from bounds proved to contain every input the use supplies,
and its subject is the candidate's own field. Adoption is `adopts`. Asking `proven` requires the
proof of the statement (`proof`): the existing proven path is not weakened. At `tested` there is
no accuracy theorem, by design.
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization

/-- A candidate realization of `m` for `I`, at a site of type `κ`: no proof field. -/
structure CandidateRealization (κ : Type) {α : Type} (m : α → Nat) (I : Interface α) where
  name : String
  site : κ
  /-- What the evidence about this implementation must be about. -/
  subject : String
  /-- The claim id of the property `Statement`. -/
  claim : String
  domain : α → Prop
  accuracy : Accuracy
  impl : I.ρ → I.σ

variable {κ α : Type} {m : α → Nat} {I : Interface α}

/-- What the candidate states. Not a field: nothing asserts it. -/
def CandidateRealization.Statement (c : CandidateRealization κ m I) : Prop :=
  Realizes m I.readIn I.readOut c.domain c.accuracy c.impl

/-- A realization, with the subject its evidence is about, as a candidate. -/
def toCandidate (r : Realization κ m I) (subject : String) : CandidateRealization κ m I :=
  { name := r.name, site := r.site, subject, claim := r.claim, domain := r.domain,
    accuracy := r.accuracy, impl := r.impl }

/-- A candidate with a proof of its statement, as a realization. -/
def CandidateRealization.withProof (c : CandidateRealization κ m I) (h : c.Statement) :
    Realization κ m I :=
  { name := c.name, site := c.site, claim := c.claim, domain := c.domain,
    accuracy := c.accuracy, impl := c.impl, realizes := h }

theorem toCandidate_statement (r : Realization κ m I) (s : String) :
    (toCandidate r s).Statement := r.realizes

/-- The proven special case, one way. -/
def toSub (r : Realization κ m I) (s : String) :
    { c : CandidateRealization κ m I // c.Statement } :=
  ⟨toCandidate r s, r.realizes⟩

/-- The proven special case, the other way. -/
def ofSub (c : { c : CandidateRealization κ m I // c.Statement }) : Realization κ m I :=
  c.1.withProof c.2

theorem ofSub_toSub (r : Realization κ m I) (s : String) : ofSub (toSub r s) = r := rfl

theorem toSub_ofSub (c : { c : CandidateRealization κ m I // c.Statement }) :
    toSub (ofSub c) c.1.subject = c := rfl

/-- `Fit`, for a candidate. -/
structure CFit (need : Need κ α) (c : CandidateRealization κ m need.interface) : Prop where
  covers : ∀ a, need.space a → c.domain a
  accuracy : c.accuracy.implies need.accuracy = true
  site : need.sites c.site = true

theorem fit_iff {need : Need κ α} {r : Realization κ m need.interface} (s : String) :
    Fit need r ↔ CFit need (toCandidate r s) :=
  ⟨fun f => ⟨f.covers, f.accuracy, f.site⟩, fun f => ⟨f.covers, f.accuracy, f.site⟩⟩

/-- The ask of a candidate for bounds, a level and allowed names. -/
def CandidateRealization.ask (c : CandidateRealization κ m I) (params : List String)
    (intervals : List Assurance.Interval) (level : Level) (allowed : List String) : Ask :=
  { claim := c.claim, subject := c.subject, range := rangeOf params intervals, level, allowed }

/-- **An adopted candidate** for a need and the calling convention of its use, under the claims
`cs`. The convention is the use's, as in `Plan.check`: a free convention could pass every input
as one fixed word and make the bounds say nothing about the need. -/
structure Adopted (cs : List Assurance.Claim) (need : Need Site α)
    (conv : Convention need.interface) where
  chosen : CandidateRealization Site m need.interface
  fit : CFit need chosen
  params : List String
  bounds : Bounds need conv
  level : Level
  allowed : List String := []
  adopted : adopts cs [chosen.ask params bounds.intervals level allowed] = true
  /-- Proven is asked only with the Lean proof in hand. -/
  proof : level = .proven → chosen.Statement

variable {cs : List Assurance.Claim} {need : Need Site α} {conv : Convention need.interface}

def Adopted.ask (x : Adopted (m := m) cs need conv) : Ask :=
  x.chosen.ask x.params x.bounds.intervals x.level x.allowed

/-- At `proven`, an adopted candidate is a realization that fits: the proven path. -/
def Adopted.realization (x : Adopted (m := m) cs need conv) (h : x.level = .proven) :
    Realization Site m need.interface :=
  x.chosen.withProof (x.proof h)

theorem Adopted.fit_realization (x : Adopted (m := m) cs need conv) (h : x.level = .proven) :
    Fit need (x.realization h) :=
  ⟨x.fit.covers, x.fit.accuracy, x.fit.site⟩

/-- At `proven`, the conclusion of `Fit.meets`, from `Fit.meets` itself. -/
theorem Adopted.meets_of_proven (x : Adopted (m := m) cs need conv) (h : x.level = .proven)
    (i : need.interface.ρ) (hi : need.space (need.interface.readIn i)) :
    need.accuracy.Holds (m (need.interface.readIn i)) (need.interface.readOut (x.chosen.impl i)) :=
  (x.fit_realization h).meets i hi

/-- The evidence behind an adoption: a claim that the ask reads, whose range covers it, at the
level, carrying only allowed names. -/
theorem Adopted.evidence (x : Adopted (m := m) cs need conv) :
    ∃ d ∈ cs, x.ask.toReq.toRequirement.Supports d ∧ x.level.toStatus ≤ d.status ∧
      ∀ n ∈ d.carried, n ∈ x.allowed := by
  obtain ⟨⟨d, hd, hs, hg, _⟩, _⟩ := adopts_one.1 x.adopted
  exact ⟨d, hd, hs, hg⟩

/-- The range of an adoption contains every input the use supplies (the binding of P5n). -/
theorem Adopted.inside (x : Adopted (m := m) cs need conv) (i : need.interface.ρ)
    (hi : need.space (need.interface.readIn i)) : Within x.bounds.intervals (conv.args i) :=
  x.bounds.inside i hi

end RealizationEvidence
