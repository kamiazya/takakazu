-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Verification.Assurance

/-!
# Realizations: an implementation related to a model that its statement names

A model is an ordinary Lean function `m : α → Nat`. An implementation `impl : ρ → σ` works on
representations: `readIn : ρ → α` reads an input of the model from a representation, and
`readOut : σ → Nat` reads a value of the model from a result. This module defines:

* `Guarantee`, how a result relates to the model's value: `exact`, or `within t`;
* `Realizes m readIn readOut domain g impl`, the realization relation. Its statement names the
  model `m` as a term, so a proof about another model is not a proof of it;
* `Realization κ m`, a realization of the model `m` with its proof, at a compute site of the
  consumer's type `κ`. The type is indexed by the model. A realization is identified by the
  term, never by its display name;
* `Need κ α`, what a use requires: the inputs it supplies, the guarantee, the admissible sites,
  the status required of the evidence for whichever realization is chosen, and an assurance
  profile for what does not depend on that choice, held by reference
  (`Evident.Verification.Assurance.Profile`). Neither is evaluated here. A need names no
  realization and no claim of one;
* `Fit need r`, that the realization `r` serves the need: its domain covers the inputs, its
  guarantee implies the required one, and its site is admissible;
* `Plan m need`, a plan: the chosen realization, named explicitly, and the proof that it fits;
* `Plan.meets` and `Plan.serves`, that a plan gives the need's guarantee on the need's inputs.

`Realizes` includes that every input of the domain has a representation. Without it, an
implementation on a narrow representation would cover a wider domain vacuously: the second
conjunct quantifies over representations only.

The models are `Nat`-valued. Whether the claims at hand give the chosen realization's claim
the status the need requires, and meet the need's profile, is decided by the consumer, with
`Evident.Verification.Assurance.check`.
-/

namespace Evident.Computation

open Evident.Verification

/-- How a result relates to the model's value. -/
inductive Guarantee where
  /-- The result is the model's value. -/
  | exact
  /-- The result and the model's value differ by at most `t`. -/
  | within (t : Nat)
  deriving DecidableEq, Repr

namespace Guarantee

/-- `g.Holds m v`: the result `v` relates to the model's value `m` as `g` says. -/
def Holds : Guarantee → Nat → Nat → Prop
  | .exact, m, v => v = m
  | .within t, m, v => v ≤ m + t ∧ m ≤ v + t

/-- `p.implies q`: the guarantee `p`, provided, gives the guarantee `q`, required. -/
def implies : Guarantee → Guarantee → Bool
  | .exact, _ => true
  | .within s, .exact => s == 0
  | .within s, .within t => s ≤ t

/-- A provided guarantee that implies the required one gives it, on every pair of values. -/
theorem implies_sound {p q : Guarantee} {m v : Nat} (h : p.implies q = true)
    (hp : p.Holds m v) : q.Holds m v := by
  cases p <;> cases q <;> simp [implies, Holds] at h hp ⊢ <;> omega

end Guarantee

/-- **The realization relation.** `impl` realizes the model `m` on `domain` with the guarantee
`g`: every input of the domain has a representation, and on every representation of an input
of the domain, the result read by `readOut` relates to the model's value as `g` says. -/
def Realizes {α ρ σ : Type} (m : α → Nat) (readIn : ρ → α) (readOut : σ → Nat)
    (domain : α → Prop) (g : Guarantee) (impl : ρ → σ) : Prop :=
  (∀ a, domain a → ∃ x, readIn x = a) ∧
  (∀ x, domain (readIn x) → g.Holds (m (readIn x)) (readOut (impl x)))

/-- A realization of the model `m`, at a compute site of type `κ`. The model is an index of
the type: a realization of another model has another type. -/
structure Realization (κ : Type) {α : Type} (m : α → Nat) where
  /-- A name for reports. It does not identify the realization: the term does. -/
  name : String
  /-- Where the implementation runs. -/
  site : κ
  /-- The id of the assurance claim that records the evidence for `realizes`. -/
  claim : String
  /-- The representation of the inputs. -/
  ρ : Type
  /-- The representation of the results. -/
  σ : Type
  readIn : ρ → α
  readOut : σ → Nat
  /-- The inputs on which the guarantee is stated. -/
  domain : α → Prop
  guarantee : Guarantee
  impl : ρ → σ
  realizes : Realizes m readIn readOut domain guarantee impl

/-- What a use requires of a realization of a model on `α`. -/
structure Need (κ α : Type) where
  /-- The inputs that the use supplies. -/
  space : α → Prop
  /-- The guarantee that the use requires on them. -/
  guarantee : Guarantee
  /-- The sites at which the use can run the implementation. -/
  sites : κ → Bool
  /-- The status required of the claim that records the evidence for the chosen realization
  (`Realization.claim`). -/
  evidence : Assurance.Status
  /-- The further assurance that the use requires, whichever realization is chosen, by
  reference: this module does not evaluate it. -/
  profile : Assurance.Profile

/-- The realization `r` serves the need. -/
structure Fit {κ α : Type} {m : α → Nat} (need : Need κ α) (r : Realization κ m) : Prop where
  /-- The domain covers every input the use supplies. -/
  covers : ∀ a, need.space a → r.domain a
  /-- The provided guarantee implies the required one. -/
  guarantee : r.guarantee.implies need.guarantee = true
  /-- The site is one the use admits. -/
  site : need.sites r.site = true

/-- **A plan.** For the model `m` and the need `need`, the realization that was chosen, named
explicitly as a term, and the proof that it serves the need. -/
structure Plan {κ α : Type} (m : α → Nat) (need : Need κ α) where
  chosen : Realization κ m
  fit : Fit need chosen

variable {κ α : Type} {m : α → Nat} {need : Need κ α}

/-- A plan gives the need's guarantee: on every representation of an input the use supplies,
the result of the chosen implementation relates to the model's value as the need requires. -/
theorem Plan.meets (p : Plan m need) (x : p.chosen.ρ) (h : need.space (p.chosen.readIn x)) :
    need.guarantee.Holds (m (p.chosen.readIn x)) (p.chosen.readOut (p.chosen.impl x)) :=
  Guarantee.implies_sound p.fit.guarantee (p.chosen.realizes.2 x (p.fit.covers _ h))

/-- A plan serves every input the use supplies: the input has a representation, and the result
on it relates to the model's value as the need requires. -/
theorem Plan.serves (p : Plan m need) (a : α) (h : need.space a) :
    ∃ x, p.chosen.readIn x = a ∧
      need.guarantee.Holds (m a) (p.chosen.readOut (p.chosen.impl x)) := by
  obtain ⟨x, rfl⟩ := p.chosen.realizes.1 a (p.fit.covers a h)
  exact ⟨x, rfl, p.meets x h⟩

end Evident.Computation
