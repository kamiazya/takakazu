import RealizationEvidence.Common

/-!
# Design D: `Realization` generalised by an assurance kind

`RealizationD k` is `Realization` with its proof field replaced by a `Warrant k`: the proof
itself for `k = .proof`, nothing for `k = .evidence`. `RealizationD .proof` and `Realization`
convert both ways by `rfl`. `AdoptedD` asks `proven` only of a realization of kind `.proof`.
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization

inductive Kind where
  | proof
  | evidence
  deriving DecidableEq, Repr

/-- What a realization of kind `k` holds for its statement `P`. -/
def Warrant : Kind → Prop → Type
  | .proof, P => PLift P
  | .evidence, _ => Unit

structure RealizationD (k : Kind) (κ : Type) {α : Type} (m : α → Nat) (I : Interface α) where
  name : String
  site : κ
  subject : String
  claim : String
  domain : α → Prop
  accuracy : Accuracy
  impl : I.ρ → I.σ
  warrant : Warrant k (Realizes m I.readIn I.readOut domain accuracy impl)

variable {κ α : Type} {m : α → Nat} {I : Interface α}

def toD (r : Realization κ m I) (subject : String) : RealizationD .proof κ m I :=
  { name := r.name, site := r.site, subject, claim := r.claim, domain := r.domain,
    accuracy := r.accuracy, impl := r.impl, warrant := ⟨r.realizes⟩ }

def ofD (d : RealizationD .proof κ m I) : Realization κ m I :=
  { name := d.name, site := d.site, claim := d.claim, domain := d.domain,
    accuracy := d.accuracy, impl := d.impl, realizes := d.warrant.down }

theorem ofD_toD (r : Realization κ m I) (s : String) : ofD (toD r s) = r := rfl

theorem toD_ofD (d : RealizationD .proof κ m I) : toD (ofD d) d.subject = d := rfl

/-- The statement of a realization of kind `.proof`. -/
theorem RealizationD.statement {k : Kind} (d : RealizationD k κ m I) (h : k = .proof) :
    Realizes m I.readIn I.readOut d.domain d.accuracy d.impl := by
  subst h; exact d.warrant.down

structure AdoptedD (cs : List Assurance.Claim) (need : Need Site α)
    (conv : Convention need.interface) where
  kind : Kind
  chosen : RealizationD kind Site m need.interface
  covers : ∀ a, need.space a → chosen.domain a
  accuracy : chosen.accuracy.implies need.accuracy = true
  site : need.sites chosen.site = true
  params : List String
  bounds : Bounds need conv
  level : Level
  allowed : List String := []
  adopted : adopts cs [Ask.mk chosen.claim chosen.subject (rangeOf params bounds.intervals)
    level allowed] = true
  kindOk : level = .proven → kind = .proof

variable {cs : List Assurance.Claim} {need : Need Site α} {conv : Convention need.interface}

def AdoptedD.ask (x : AdoptedD (m := m) cs need conv) : Ask :=
  { claim := x.chosen.claim, subject := x.chosen.subject,
    range := rangeOf x.params x.bounds.intervals, level := x.level, allowed := x.allowed }

theorem AdoptedD.meets_of_proven (x : AdoptedD (m := m) cs need conv) (h : x.level = .proven)
    (i : need.interface.ρ) (hi : need.space (need.interface.readIn i)) :
    need.accuracy.Holds (m (need.interface.readIn i))
      (need.interface.readOut (x.chosen.impl i)) :=
  Accuracy.implies_sound x.accuracy
    ((x.chosen.statement (x.kindOk h)).2 i (x.covers _ hi))

theorem AdoptedD.evidence (x : AdoptedD (m := m) cs need conv) :
    ∃ d ∈ cs, x.ask.toReq.toRequirement.Supports d ∧ x.level.toStatus ≤ d.status ∧
      ∀ n ∈ d.carried, n ∈ x.allowed := by
  obtain ⟨⟨d, hd, hs, hg, _⟩, _⟩ := adopts_one.1 x.adopted
  exact ⟨d, hd, hs, hg⟩

theorem AdoptedD.inside (x : AdoptedD (m := m) cs need conv) (i : need.interface.ρ)
    (hi : need.space (need.interface.readIn i)) : Within x.bounds.intervals (conv.args i) :=
  x.bounds.inside i hi

end RealizationEvidence
