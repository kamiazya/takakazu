import Evidentc.StringEq

/-!
# Iterating a step a constant number of times, and block scope

The IR (`Evidentc.Ir`) and the target ASTs (`Evidentc.Rust`, `Evidentc.Wgsl`) give a loop with a
constant number of iterations, `for i in 0..N { body }`, the same meaning: the body runs `N`
times, the `k`-th time (from `0`) with the counter bound to `k`, each run on the environment
that the previous one left, and the names that one run declares are dropped before the next
(block scope). This module holds the two pieces that the three semantics share, so that the
lowering proofs compare the same functions:

* `forRange step n a` runs `step 0`, `step 1`, ..., `step (n - 1)` in this order, each on the
  result of the previous one, and stops at the first `none`. It is defined by structural
  recursion on `n`, so every loop terminates by construction and `n` is its number of
  iterations. `forRange_succ` peels the last iteration off; `forRange_add` splits a loop
  into two.
* `dropScope outer inner` keeps the last `outer.length` entries of `inner`. An environment is
  a list of bindings with the innermost first, and running statements only adds bindings at
  the front and overwrites existing ones in place, so after a block that started on `outer`,
  `dropScope outer` removes what the block declared and keeps the outer bindings with the
  values the block assigned to them.

Searched before defining (Lean v4.19.0): `Nat.foldM` in `Init/Data/Nat/Control.lean` iterates
from `0` to `n - 1` in a monad, but passes a proof `i < n` to the step and is defined through
an auxiliary loop that counts down, which the proofs here would have to unfold; `Nat.repeat`
in `Init/Data/Nat/Basic.lean` is pure and does not pass the index. `List.drop` is from core.

This module depends on Lean core only.
-/

namespace Evidentc

/-- `step 0`, `step 1`, ..., `step (n - 1)`, each on the result of the previous one, from
`a`; `none` as soon as a step gives `none`. Structural recursion on `n`. -/
def forRange {α : Type} (step : Nat → α → Option α) : Nat → α → Option α
  | 0, a => some a
  | n + 1, a => (forRange step n a).bind (step n)

/-- The last `outer.length` entries of `inner`: the bindings of `outer` as a block that
started on `outer` left them, without the ones it declared. -/
def dropScope {β : Type} (outer inner : List β) : List β :=
  inner.drop (inner.length - outer.length)

theorem forRange_zero {α : Type} (step : Nat → α → Option α) (a : α) :
    forRange step 0 a = some a := rfl

/-- The loop of `n + 1` iterations is the loop of `n` iterations followed by the iteration
`n`. -/
theorem forRange_succ {α : Type} (step : Nat → α → Option α) (n : Nat) (a : α) :
    forRange step (n + 1) a = (forRange step n a).bind (step n) := rfl

/-- `m + n` iterations are `m` iterations followed by `n` iterations whose counters start at
`m`. -/
theorem forRange_add {α : Type} (step : Nat → α → Option α) (m : Nat) :
    ∀ (n : Nat) (a : α),
      forRange step (m + n) a = (forRange step m a).bind (forRange (fun k => step (m + k)) n)
  | 0, a => by
    simp only [Nat.add_zero, forRange_zero]
    cases forRange step m a <;> rfl
  | n + 1, a => by
    rw [← Nat.add_assoc, forRange_succ, forRange_add step m n a]
    cases forRange step m a with
    | none => rfl
    | some b => rfl

/-- Two loops whose steps agree on every counter below the bound agree. -/
theorem forRange_congr {α : Type} (step step' : Nat → α → Option α) :
    ∀ (n : Nat), (∀ k, k < n → ∀ a, step k a = step' k a) → ∀ a,
      forRange step n a = forRange step' n a
  | 0, _, _ => rfl
  | n + 1, h, a => by
    rw [forRange_succ, forRange_succ,
      forRange_congr step step' n (fun k hk => h k (Nat.lt_succ_of_lt hk)) a]
    cases forRange step' n a with
    | none => rfl
    | some b => exact h n (Nat.lt_succ_self n) b

/-- A property that every step keeps, and that holds at the start, holds at the end. -/
theorem forRange_invariant {α : Type} (step : Nat → α → Option α) (P : Nat → α → Prop)
    (h : ∀ k a b, P k a → step k a = some b → P (k + 1) b) :
    ∀ (n : Nat) (a b : α), P 0 a → forRange step n a = some b → P n b
  | 0, a, b, ha, hb => by
    simp only [forRange_zero, Option.some.injEq] at hb
    exact hb ▸ ha
  | n + 1, a, b, ha, hb => by
    rw [forRange_succ] at hb
    cases hm : forRange step n a with
    | none => rw [hm] at hb; cases hb
    | some c =>
      rw [hm, Option.bind_some] at hb
      exact h n c b (forRange_invariant step P h n a c ha hm) hb

/-- Dropping the scope of a block that declared nothing keeps everything. -/
theorem dropScope_self {β : Type} (l : List β) : dropScope l l = l := by
  simp [dropScope]

/-- Dropping the scope of a block that declared `d` (in front of `outer'`, an environment as
long as `outer`) gives `outer'`. -/
theorem dropScope_append {β : Type} (outer outer' d : List β) (h : outer'.length = outer.length) :
    dropScope outer (d ++ outer') = outer' := by
  simp only [dropScope, List.length_append, h, Nat.add_sub_cancel]
  exact List.drop_left

#guard forRange (fun k (a : Nat) => some (a * 10 + k)) 4 0 = some 123
#guard forRange (fun k (a : Nat) => if k < 2 then some (a + 1) else none) 3 0 = none
#guard forRange (fun _ (a : Nat) => some (a + 1)) 0 5 = some 5
#guard dropScope [1, 2] [7, 8, 1, 2] = [1, 2]

end Evidentc
