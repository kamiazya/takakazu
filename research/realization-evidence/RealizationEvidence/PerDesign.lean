import RealizationEvidence.Properties
import RealizationEvidence.DesignC2

/-!
# P1, P2, P4, P5r, P5e and P6, per design (post-hoc)

`SharedProps cs a` collects what P1, P2, P4, P5r, P5e and P6 give for an ask `a` adopted under
the claims `cs`. `sharedProps` proves it from the shared forms of `Properties.lean`. Each design
then gets it for its own record and ask, one theorem per design: B (`Adopted`), C (a link of an
`Assured`), C′ (a link of an `Assured'`) and D (`AdoptedD`).
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization

/-- The consequences of P1, P2, P4, P5r, P5e and P6 for an adopted ask. -/
def SharedProps (cs : List Assurance.Claim) (a : Ask) : Prop :=
  -- P1: at `proven`, a proven claim supports it.
  (a.level = .proven → ∃ d ∈ cs, a.toReq.toRequirement.Supports d ∧ d.status = .proven) ∧
  -- P2: no claim refutes it.
  (∀ d ∈ cs, ¬ a.toReq.toRequirement.Refutes d) ∧
  -- P4: some claim has its id and its subject.
  (¬ ∀ d ∈ cs, d.id = a.claim → d.subject ≠ some a.subject) ∧
  -- P5r: some claim it reads states a range containing its own.
  (¬ ∀ d ∈ cs, a.toReq.toRequirement.Reads d →
      ∀ E, d.domain = some E → a.range.sub E = false) ∧
  -- P5e: a carried name of the only supporting range is allowed.
  (∀ d ∈ cs, ∀ e, a.toReq.toRequirement.Reads d → e ∈ d.carried →
      (∀ d' ∈ cs, a.toReq.toRequirement.Supports d' → d.sameRange d' = true) →
        e ∈ a.allowed) ∧
  -- P6: an `assumed` claim it reads, of the only supporting range, is allowed by name.
  (∀ d ∈ cs, a.toReq.toRequirement.Reads d → d.status = .assumed →
      (∀ d' ∈ cs, a.toReq.toRequirement.Supports d' → d.sameRange d' = true) →
        d.id ∈ a.allowed)

theorem sharedProps {cs : List Assurance.Claim} {a : Ask} (h : adopts cs [a] = true) :
    SharedProps cs a := by
  have no : ∀ {p : Prop}, (p → adopts cs [a] = false) → ¬ p :=
    fun hf hp => Bool.false_ne_true ((hf hp).symm.trans h)
  refine ⟨fun hl => P1 hl h, fun d hd => no (P2 hd), no P4, no P5r, ?_, ?_⟩
  · intro d hd e hid he hone
    exact Decidable.byContradiction fun hna => no (fun _ => P5e hd hid he hna hone) trivial
  · intro d hd hid has hone
    exact Decidable.byContradiction fun hna => no (fun _ => P6 hd hid has hna hone) trivial

variable {α : Type} {m : α → Nat} {cs : List Assurance.Claim} {need : Need Site α}
  {conv : Convention need.interface}

theorem sharedPropsB (x : Adopted (m := m) cs need conv) : SharedProps cs x.ask :=
  sharedProps x.adopted

theorem sharedPropsD (x : AdoptedD (m := m) cs need conv) : SharedProps cs x.ask :=
  sharedProps x.adopted

theorem sharedPropsC {I : Interface α} {impl : Impl I} {conv : Convention I}
    (x : Assured cs impl conv) {l : Link impl conv} (hl : l ∈ x.links) : SharedProps cs l.ask :=
  sharedProps (x.adopts_link hl)

theorem sharedPropsC' {impl : Impl' need.interface} (x : Assured' (m := m) cs need conv impl)
    {l : Link' (m := m) need conv impl} (hl : l ∈ x.links) : SharedProps cs l.ask :=
  sharedProps (x.adopts_link hl)

end RealizationEvidence
