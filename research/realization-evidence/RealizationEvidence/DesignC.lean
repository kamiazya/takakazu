import RealizationEvidence.Common

/-!
# Design C: implementation, property and evidence as separate objects

An `Impl` is an implementation with the subject its evidence is about. A `Property` is a typed
proposition about an implementation over a domain, recorded under a claim id. A `Link` asks, for
one use (a space of inputs with its convention and bounds), one property of one implementation
at one level under named assumptions; the range of its ask is computed from the bounds, and its
subject is the implementation's. `Assured` is one implementation with several links (ranges,
environments, properties), all adopted together by `adopts`.
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization

variable {α : Type} {I : Interface α}

/-- An implementation for the interface `I`, with the subject its evidence is about. -/
structure Impl (I : Interface α) where
  subject : String
  site : Site
  run : I.ρ → I.σ

/-- A property of an implementation over a domain, recorded under the claim id `claim`. -/
structure Property (I : Interface α) where
  claim : String
  domain : α → Prop
  holds : (I.ρ → I.σ) → Prop

/-- The accuracy property of the realization relation. -/
def accuracyProperty (m : α → Nat) (claim : String) (domain : α → Prop) (g : Accuracy) :
    Property I :=
  ⟨claim, domain, fun f => Realizes m I.readIn I.readOut domain g f⟩

/-- The need of one use of the interface `I`: its inputs, at the sites that run `impl`. -/
def tierNeed (I : Interface α) (space : α → Prop) (g : Accuracy) : Need Site α :=
  { interface := I, space, accuracy := g, sites := fun _ => true }

/-- **One requirement**: this property of this implementation for the inputs `space`, at this
level, under these allowed names. -/
structure Link (impl : Impl I) (conv : Convention I) where
  property : Property I
  space : α → Prop
  covers : ∀ a, space a → property.domain a
  params : List String
  bounds : Bounds (tierNeed I space .exact) conv
  level : Level
  allowed : List String := []
  proof : level = .proven → property.holds impl.run

variable {impl : Impl I} {conv : Convention I}

def Link.ask (l : Link impl conv) : Ask :=
  { claim := l.property.claim, subject := impl.subject,
    range := rangeOf l.params l.bounds.intervals, level := l.level, allowed := l.allowed }

/-- An implementation with the links under which the claims `cs` assure it, for the calling
convention `conv` of its uses. -/
structure Assured (cs : List Assurance.Claim) (impl : Impl I) (conv : Convention I) where
  links : List (Link impl conv)
  adopted : adopts cs (links.map Link.ask) = true

/-- Every link of an assured implementation is adopted on its own. -/
theorem Assured.adopts_link {cs : List Assurance.Claim} (x : Assured cs impl conv)
    {l : Link impl conv}
    (hl : l ∈ x.links) : adopts cs [l.ask] = true :=
  adopts_one.2 (adopts_iff.1 x.adopted l.ask (List.mem_map.2 ⟨l, hl, rfl⟩))

/-- A realization as an implementation. -/
def implOf {m : α → Nat} (r : Realization Site m I) (subject : String) : Impl I :=
  ⟨subject, r.site, r.impl⟩

/-- A realization's own accuracy, as a property. -/
def propertyOf {m : α → Nat} (r : Realization Site m I) : Property I :=
  accuracyProperty m r.claim r.domain r.accuracy

theorem propertyOf_holds {m : α → Nat} (r : Realization Site m I) (s : String) :
    (propertyOf r).holds (implOf r s).run := r.realizes

/-- The property of a realization is its realization relation, by definition. -/
theorem propertyOf_iff {m : α → Nat} (r : Realization Site m I) (f : I.ρ → I.σ) :
    (propertyOf r).holds f ↔ Realizes m I.readIn I.readOut r.domain r.accuracy f := Iff.rfl

end RealizationEvidence
