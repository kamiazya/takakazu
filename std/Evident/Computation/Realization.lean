-- SPDX-License-Identifier: MIT OR Apache-2.0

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
* `Implementation I`, an implementation `I.ρ → I.σ` for the interface `I`, with a label for
  reports. It has no reading of its own, and the label does not identify it: the term does;
* `Contract m I`, what is stated of an implementation for the model `m` and the interface
  `I`: the inputs on which it is stated (`domain`) and the accuracy there. `Contract.Holds c f`
  is the realization relation for the contract;
* `Realization m I`, an implementation with a contract and the proof that the contract holds
  of it. The type is indexed by the model and by the interface: a realization of another
  model, or for another interface, has another type. It names no compute site and no claim:
  its proof is about the implementation only;
* `Need κ α`, what a use requires: its interface, the inputs it supplies, the accuracy and
  the admissible sites. A need names no realization and no claim of one, and asks nothing of
  the evidence: it is the mathematical requirement only;
* `Fit need c s`, that the contract `c`, for the need's interface, at the site `s`, serves
  the need: its domain covers the inputs, its accuracy implies the required one, and the site
  is admissible. The site is an argument: a contract does not choose it;
* `Fit.meets` and `Fit.serves`, that a realization whose contract fits gives the need's
  accuracy on the need's inputs;
* `Fit.of_le`, that a fit is also one for a need that supplies fewer inputs and requires a
  weaker accuracy, with the same interface and sites.

`Accuracy` is the numeric relation between a result and the model's value, and nothing else:
the level of the evidence that a use asks for is not stated in this module. The type of the
compute sites, `κ`, is a parameter: this module names no target. Choosing a realization,
choosing its site, stating what is asked of the evidence, checking the choice against claims
and an environment, and generating code from it, are the consumer's: the code that uses this
relation states them.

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

A need that supplies no input (`space` false everywhere) asks nothing: every contract whose
accuracy and site are admissible fits it, and `Fit.meets` holds for it vacuously. This is a
property of the definitions, not a check that passed.

Whether the claims at hand give the chosen realization the level of evidence that is asked is
decided by the consumer, with the assurance model. This module does not import that model,
does not say what a claim is about and holds no claim id: the code that uses this relation
states which claim it reads, and computes the subject and the input range that the claim
must state (for a compiler, from the generated code and the arguments of the use).

**Limits that remain.**

* The models are `Nat`-valued, and so is `Interface.readOut`: a model with another codomain
  is stated through an encoding into `Nat` that the use chooses.
* The tolerance of `Accuracy.within` is an absolute natural number. There is no relative
  error, no error that depends on the input, and no one-sided bound.
* `Need.interface` is written by whoever states the need. Nothing here restricts it to the
  readings that a consumer supports, or judges it (see above).
-/

namespace Evident.Computation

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
  /-- The input of the model that a representation stands for. -/
  readIn : ρ → α
  /-- The value of the model that a result stands for. -/
  readOut : σ → Nat

/-- An implementation for the interface `I`: a function on its representations. It has no
reading of its own. -/
structure Implementation {α : Type} (I : Interface α) where
  /-- The implementation, on the representations of the interface. -/
  impl : I.ρ → I.σ
  /-- A label for reports. It does not identify the implementation: the term does. -/
  label : String

/-- What is stated of an implementation for the model `m` and the interface `I`: the inputs on
which the accuracy is stated, and the accuracy. The model and the interface are indices of the
type. -/
structure Contract {α : Type} (m : α → Nat) (I : Interface α) where
  /-- The inputs on which the accuracy is stated. -/
  domain : α → Prop
  /-- How the results relate to the model's value on `domain`. -/
  accuracy : Accuracy

/-- The contract `c` holds of the function `f`: `f` realizes the model on the contract's domain
with the contract's accuracy, for the readings of the interface. -/
def Contract.Holds {α : Type} {m : α → Nat} {I : Interface α} (c : Contract m I)
    (f : I.ρ → I.σ) : Prop :=
  Realizes m I.readIn I.readOut c.domain c.accuracy f

/-- A realization of the model `m` for the interface `I`: an implementation, a contract, and the
proof that the contract holds of the implementation. The model and the interface are indices
of the type: a realization of another model, or for another interface, has another type. It
names no compute site and no claim. -/
structure Realization {α : Type} (m : α → Nat) (I : Interface α) where
  /-- The implementation. -/
  impl : Implementation I
  /-- What is stated of it. -/
  contract : Contract m I
  /-- The proof that `impl` realizes the model as `contract` states, for the readings of the
  interface: `contract.Holds impl.impl`, written out so that its type names the model. -/
  realizes : Realizes m I.readIn I.readOut contract.domain contract.accuracy impl.impl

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

/-- The contract `c`, for the need's interface, at the site `s`, serves the need. -/
structure Fit {κ α : Type} {m : α → Nat} (need : Need κ α)
    (c : Contract m need.interface) (s : κ) : Prop where
  /-- The domain covers every input the use supplies. -/
  covers : ∀ a, need.space a → c.domain a
  /-- The provided accuracy implies the required one. -/
  accuracy : c.accuracy.implies need.accuracy = true
  /-- The site is one the use admits. -/
  site : need.sites s = true

variable {κ α : Type} {m : α → Nat} {need : Need κ α}

/-- A realization whose contract fits gives the need's accuracy: on every representation of an
input the use supplies, the result of the implementation, read as the need reads it, relates
to the model's value as the need requires. -/
theorem Fit.meets {r : Realization m need.interface} {s : κ} (f : Fit need r.contract s)
    (x : need.interface.ρ) (h : need.space (need.interface.readIn x)) :
    need.accuracy.Holds (m (need.interface.readIn x))
      (need.interface.readOut (r.impl.impl x)) :=
  Accuracy.implies_sound f.accuracy (r.realizes.2 x (f.covers _ h))

/-- A realization whose contract fits serves every input the use supplies: the input has a
representation, and the result on it relates to the model's value as the need requires. -/
theorem Fit.serves {r : Realization m need.interface} {s : κ} (f : Fit need r.contract s)
    (a : α) (h : need.space a) :
    ∃ x, need.interface.readIn x = a ∧
      need.accuracy.Holds (m a) (need.interface.readOut (r.impl.impl x)) := by
  obtain ⟨x, rfl⟩ := r.realizes.1 a (f.covers a h)
  exact ⟨x, rfl, f.meets x h⟩

/-- A fit is also a fit for a need with the same interface and sites that supplies fewer
inputs (`space`) and requires a weaker accuracy (`g`, implied by the need's). -/
theorem Fit.of_le {c : Contract m need.interface} {s : κ} (f : Fit need c s)
    {space : α → Prop} {g : Accuracy} (hs : ∀ a, space a → need.space a)
    (hg : need.accuracy.implies g = true) :
    Fit { need with space := space, accuracy := g } c s where
  covers a h := f.covers a (hs a h)
  accuracy := by
    have hc := f.accuracy
    revert hc hg
    cases c.accuracy <;> cases need.accuracy <;> cases g <;>
      simp [Accuracy.implies] <;> omega
  site := f.site

end Evident.Computation
