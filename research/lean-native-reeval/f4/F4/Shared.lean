/-!
# Shared types and definitions (used by the model, both realizations and both Exports)

* `word`: the 32-bit bound, a mathematical definition used by the model's proofs, by both
  realizations' declared spaces and by the GPU realization's runtime function.
* `Px`: a shared type. Both realizations' runtime functions take and return it.
* `within`: the accuracy relation of needs (proof and plan level).
* `mulDiv`: a shared helper with a **runtime replacement**: the `@[csimp]` theorem
  `mulDiv_eq_impl` makes Lean's compiler call `mulDivImpl` instead, at the call sites.
  `mulDivImpl` is `@[noinline]` so that the replacement stays visible as a separate IR
  declaration (a fixture choice, reported in REPORT.md).
-/

namespace F4.Shared

def word : Nat := 4294967296

structure Px where
  v : Nat

def within (t x v : Nat) : Bool := decide (10 * v ≤ 7 * x + t) && decide (7 * x ≤ 10 * v + t)

def mulDiv (a x d : Nat) : Nat := a * x / d

@[noinline] def mulDivImpl (a x d : Nat) : Nat := if d = 0 then 0 else a * x / d

@[csimp] theorem mulDiv_eq_impl : @mulDiv = @mulDivImpl := by
  funext a x d
  unfold mulDiv mulDivImpl
  by_cases h : d = 0 <;> simp [h]

end F4.Shared
