-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Verification.Assurance

/-!
# Realizations: an implementation related to a model that its statement names

A model is an ordinary Lean function `m : α → Nat`. An implementation works on
representations, and a use of the model says how they are read: `readIn : ρ → α` reads an
input of the model from a representation, and `readOut : σ → Nat` reads a value of the model
from a result. This module defines:

* `Accuracy`, how a result relates to the model's value: `exact`, or `within t`;
* `Realizes m readIn readOut domain g impl`, the realization relation. Its statement names the
  model `m` as a term, so a proof about another model is not a proof of it;
* `Interface α`, the interface of a use: the two representations and their readings;
* `Realization κ m I`, a realization of the model `m` for the interface `I`, with its proof,
  at a compute site of the consumer's type `κ`. The type is indexed by the model and by the
  interface. A realization holds an implementation `I.ρ → I.σ` and no reading of its own. It
  is identified by the term, never by its display name;
* `Need κ α`, what a use requires: its interface, the inputs it supplies, the accuracy, the
  admissible sites, the status required of the evidence for whichever realization is chosen,
  and an assurance profile for what does not depend on that choice, held by reference
  (`Evident.Verification.Assurance.Profile`). Neither is evaluated here. A need names no
  realization and no claim of one;
* `Fit need r`, that the realization `r`, for the need's interface, serves the need: its
  domain covers the inputs, its accuracy implies the required one, and its site is
  admissible;
* `Fit.meets` and `Fit.serves`, that a realization that fits gives the need's accuracy on the
  need's inputs.

`Accuracy` is the numeric relation between a result and the model's value, and nothing else:
the level of the evidence is `Need.evidence` and `Need.profile`, in the vocabulary of
`Evident.Verification.Assurance`, and the two are stated separately. The type of the compute
sites, `κ`, is a parameter: this module names no target. Choosing a realization, checking the
choice against claims and an environment, and generating code from it, are the consumer's:
the compiler's plan is `Evidentc.Realization.Plan`.

**The use decides the readings.** The readings are part of the need, and a realization that
fits it is, by its type, one for the need's interface. So what `Fit.meets` says is relative to
readings that whoever states the need wrote, and that a reader of the need sees: the author
of a realization cannot change them, and choosing another realization does not change how an
input or a result is read. The definitions do not judge the readings themselves. An interface
whose `readOut` computes the model makes every statement about it weak, and that weakness is
the need's own statement, visible in the need.

`Realizes` includes that every input of the domain has a representation. Without it, an
implementation on a narrow representation would cover a wider domain vacuously: the second
conjunct quantifies over representations only.

A need that supplies no input (`space` false everywhere) asks nothing: every realization whose
accuracy and site are admissible fits it, and `Fit.meets` holds for it vacuously. This is a
property of the definitions, not a check that passed.

The models are `Nat`-valued. Whether the claims at hand give the chosen realization's claim
the status the need requires, and meet the need's profile, is decided by the consumer, with
`Evident.Verification.Assurance.check`.
-/

namespace Evident.Computation

open Evident.Verification

/-- How a result relates to the model's value. -/
inductive Accuracy where
  /-- The result is the model's value. -/
  | exact
  /-- The result and the model's value differ by at most `t`. -/
  | within (t : Nat)
  deriving DecidableEq, Repr

namespace Accuracy

/-- `g.Holds m v`: the result `v` relates to the model's value `m` as `g` says. -/
def Holds : Accuracy → Nat → Nat → Prop
  | .exact, m, v => v = m
  | .within t, m, v => v ≤ m + t ∧ m ≤ v + t

/-- `p.implies q`: the accuracy `p`, provided, gives the accuracy `q`, required. -/
def implies : Accuracy → Accuracy → Bool
  | .exact, _ => true
  | .within s, .exact => s == 0
  | .within s, .within t => s ≤ t

/-- A provided accuracy that implies the required one gives it, on every pair of values. -/
theorem implies_sound {p q : Accuracy} {m v : Nat} (h : p.implies q = true)
    (hp : p.Holds m v) : q.Holds m v := by
  cases p <;> cases q <;> simp [implies, Holds] at h hp ⊢ <;> omega

end Accuracy

/-- **The realization relation.** `impl` realizes the model `m` on `domain` with the accuracy
`g`: every input of the domain has a representation, and on every representation of an input
of the domain, the result read by `readOut` relates to the model's value as `g` says. -/
def Realizes {α ρ σ : Type} (m : α → Nat) (readIn : ρ → α) (readOut : σ → Nat)
    (domain : α → Prop) (g : Accuracy) (impl : ρ → σ) : Prop :=
  (∀ a, domain a → ∃ x, readIn x = a) ∧
  (∀ x, domain (readIn x) → g.Holds (m (readIn x)) (readOut (impl x)))

/-- The interface of a use: the representation of the inputs and of the results, and how each
is read as an input and as a value of the model. -/
structure Interface (α : Type) where
  /-- The representation of the inputs. -/
  ρ : Type
  /-- The representation of the results. -/
  σ : Type
  readIn : ρ → α
  readOut : σ → Nat

/-- A realization of the model `m` for the interface `I`, at a compute site of type `κ`. The
model and the interface are indices of the type: a realization of another model, or for
another interface, has another type. It has no reading of its own. -/
structure Realization (κ : Type) {α : Type} (m : α → Nat) (I : Interface α) where
  /-- A name for reports. It does not identify the realization: the term does. -/
  name : String
  /-- Where the implementation runs. -/
  site : κ
  /-- The id of the assurance claim that records the evidence for `realizes`. -/
  claim : String
  /-- The inputs on which the accuracy is stated. -/
  domain : α → Prop
  accuracy : Accuracy
  impl : I.ρ → I.σ
  realizes : Realizes m I.readIn I.readOut domain accuracy impl

/-- What a use requires of a realization of a model on `α`. -/
structure Need (κ α : Type) where
  /-- How the use reads inputs and results. A realization does not choose this. -/
  interface : Interface α
  /-- The inputs that the use supplies. -/
  space : α → Prop
  /-- The accuracy that the use requires on them. -/
  accuracy : Accuracy
  /-- The sites at which the use can run the implementation. -/
  sites : κ → Bool
  /-- The status required of the claim that records the evidence for the chosen realization
  (`Realization.claim`). -/
  evidence : Assurance.Status
  /-- The further assurance that the use requires, whichever realization is chosen, by
  reference: this module does not evaluate it. -/
  profile : Assurance.Profile

/-- The realization `r`, for the need's interface, serves the need. -/
structure Fit {κ α : Type} {m : α → Nat} (need : Need κ α)
    (r : Realization κ m need.interface) : Prop where
  /-- The domain covers every input the use supplies. -/
  covers : ∀ a, need.space a → r.domain a
  /-- The provided accuracy implies the required one. -/
  accuracy : r.accuracy.implies need.accuracy = true
  /-- The site is one the use admits. -/
  site : need.sites r.site = true

variable {κ α : Type} {m : α → Nat} {need : Need κ α} {r : Realization κ m need.interface}

/-- A realization that fits gives the need's accuracy: on every representation of an input the
use supplies, the result of the implementation, read as the need reads it, relates to the
model's value as the need requires. -/
theorem Fit.meets (f : Fit need r) (x : need.interface.ρ)
    (h : need.space (need.interface.readIn x)) :
    need.accuracy.Holds (m (need.interface.readIn x))
      (need.interface.readOut (r.impl x)) :=
  Accuracy.implies_sound f.accuracy (r.realizes.2 x (f.covers _ h))

/-- A realization that fits serves every input the use supplies: the input has a
representation, and the result on it relates to the model's value as the need requires. -/
theorem Fit.serves (f : Fit need r) (a : α) (h : need.space a) :
    ∃ x, need.interface.readIn x = a ∧
      need.accuracy.Holds (m a) (need.interface.readOut (r.impl x)) := by
  obtain ⟨x, rfl⟩ := r.realizes.1 a (f.covers a h)
  exact ⟨x, rfl, f.meets x h⟩

end Evident.Computation
