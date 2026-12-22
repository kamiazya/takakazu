import RealizationEvidence.Common

/-!
# Design C′: design C bound to the user's need (post-hoc, after the review of the results)

Design C as first built (`DesignC.lean`) binds a link to no user need: its `space` is free, its
need fixes accuracy `.exact` and every site, and `Property.holds` is a free proposition beside
the property's domain and claim id (`C_unbound`, `Properties.lean`). C′ keeps implementation,
property and evidence apart, and closes both gaps:

* a property is a contract `(claim, domain, accuracy)` of the model `m`, and what it states is
  derived (`Prop.Holds`, the realization relation), not written;
* a link is indexed by the user's need and the convention of its use, with the three fields of
  `Fit` against the property, and its range from the product `Bounds` of that need.
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization

variable {α : Type} {I : Interface α}

/-- An implementation, with the subject its evidence is about. -/
structure Impl' (I : Interface α) where
  name : String
  subject : String
  site : Site
  run : I.ρ → I.σ

/-- A contract of the model `m`: a claim id, the inputs, the accuracy. -/
structure Contract' (m : α → Nat) (I : Interface α) where
  claim : String
  domain : α → Prop
  accuracy : Accuracy

/-- What the contract states of an implementation: derived, not written. -/
def Contract'.Holds {m : α → Nat} (p : Contract' m I) (f : I.ρ → I.σ) : Prop :=
  Realizes m I.readIn I.readOut p.domain p.accuracy f

/-- **One requirement**, for the user's need and convention: this contract of this
implementation, at this level, under these allowed names. -/
structure Link' {m : α → Nat} (need : Need Site α) (conv : Convention need.interface)
    (impl : Impl' need.interface) where
  contract : Contract' m need.interface
  covers : ∀ a, need.space a → contract.domain a
  accuracy : contract.accuracy.implies need.accuracy = true
  site : need.sites impl.site = true
  params : List String
  bounds : Bounds need conv
  level : Level
  allowed : List String := []
  proof : level = .proven → contract.Holds impl.run

variable {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
  {impl : Impl' need.interface}

def Link'.ask (l : Link' (m := m) need conv impl) : Ask :=
  { claim := l.contract.claim, subject := impl.subject,
    range := rangeOf l.params l.bounds.intervals, level := l.level, allowed := l.allowed }

/-- An implementation adopted for one need under the claims `cs`: one or more links (several
contracts, or several environments). Tiers of one implementation are one `Assured'` per tier
need, over the same `Impl'`. -/
structure Assured' (cs : List Assurance.Claim) (need : Need Site α)
    (conv : Convention need.interface) (impl : Impl' need.interface) where
  links : List (Link' (m := m) need conv impl)
  adopted : adopts cs (links.map Link'.ask) = true

theorem Assured'.adopts_link {cs : List Assurance.Claim}
    (x : Assured' (m := m) cs need conv impl) {l : Link' (m := m) need conv impl}
    (hl : l ∈ x.links) : adopts cs [l.ask] = true :=
  adopts_one.2 (adopts_iff.1 x.adopted l.ask (List.mem_map.2 ⟨l, hl, rfl⟩))

/-- At `proven`, a link gives the need's accuracy, by the product's `Fit.meets`. -/
theorem Link'.meets_of_proven (l : Link' (m := m) need conv impl) (h : l.level = .proven)
    (i : need.interface.ρ) (hi : need.space (need.interface.readIn i)) :
    need.accuracy.Holds (m (need.interface.readIn i)) (need.interface.readOut (impl.run i)) :=
  Accuracy.implies_sound l.accuracy ((l.proof h).2 i (l.covers _ hi))

/-- The evidence behind an adopted link. -/
theorem Link'.evidence {cs : List Assurance.Claim} (l : Link' (m := m) need conv impl)
    (h : adopts cs [l.ask] = true) :
    ∃ d ∈ cs, l.ask.toReq.toRequirement.Supports d ∧ l.level.toStatus ≤ d.status ∧
      ∀ n ∈ d.carried, n ∈ l.allowed := by
  obtain ⟨⟨d, hd, hs, hg, _⟩, _⟩ := adopts_one.1 h
  exact ⟨d, hd, hs, hg⟩

/-- A realization as an implementation and its contract. -/
def implOf' (r : Realization Site m I) (subject : String) : Impl' I :=
  ⟨r.name, subject, r.site, r.impl⟩

def contractOf (r : Realization Site m I) : Contract' m I := ⟨r.claim, r.domain, r.accuracy⟩

theorem contractOf_holds (r : Realization Site m I) (s : String) :
    (contractOf r).Holds (implOf' r s).run := r.realizes

/-- An implementation and a contract with its proof are a product `Realization`. -/
def realizationOf (impl : Impl' I) (p : Contract' m I) (h : p.Holds impl.run) :
    Realization Site m I :=
  ⟨impl.name, impl.site, p.claim, p.domain, p.accuracy, impl.run, h⟩

/-- The round trip through C′ is the identity on realizations. -/
theorem realizationOf_implOf' (r : Realization Site m I) (s : String) :
    realizationOf (implOf' r s) (contractOf r) (contractOf_holds r s) = r := rfl

end RealizationEvidence
