-- SPDX-License-Identifier: MIT OR Apache-2.0

/-!
# Contracts: requires and ensures

A model's computation is defined on every input. A contract, kept separate from it, says
what callers may pass (`requires`) and what they get back (`ensures`), each as a
predicate from a fixed vocabulary. A contract is sound for a function when every input
that satisfies `requires` gives an output that satisfies `ensures` (`Contract.Sound`); a
model discharges its contract by proving this.

The vocabulary is closed (`StatePred`), so that a generator can map each predicate to
each target, and `StatePred.all` lists it, so that a generator can cover every predicate.
How a predicate is represented in a target is not defined here.
-/

namespace Evident.Verification

/-- A property of a 32-bit state that a contract can name. -/
inductive StatePred where
  /-- The state is not 0. -/
  | nonzero
  deriving Repr, DecidableEq

/-- What each predicate means. -/
def StatePred.holds : StatePred → BitVec 32 → Prop
  | .nonzero, x => x ≠ 0

/-- Every predicate of the vocabulary. -/
def StatePred.all : List StatePred := [.nonzero]

theorem StatePred.mem_all (p : StatePred) : p ∈ StatePred.all := by
  cases p <;> decide

/-- A contract of a function from a 32-bit state to a 32-bit state. -/
structure Contract where
  requires : StatePred
  ensures : StatePred
  deriving Repr

/-- `c` is sound for `f`: whenever the input satisfies `requires`, the output of `f`
satisfies `ensures`. -/
def Contract.Sound (c : Contract) (f : BitVec 32 → BitVec 32) : Prop :=
  ∀ x, c.requires.holds x → c.ensures.holds (f x)

end Evident.Verification
