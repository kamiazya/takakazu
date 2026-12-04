/-!
# Shrinking a counterexample without leaving the contract

A counterexample of a contract is an input that satisfies the precondition and on which the
subject violates the postcondition. Shrinking replaces it by a smaller one. A shrinker that
looks only at the violation can move to an input outside the precondition, where the
contract says nothing; one that looks only at the precondition can move to an input on which
nothing fails. The shrinker of this file accepts a candidate only when both hold.

* `Problem`: a precondition `pre`, a failure predicate `fails`, the candidates `shrinks x`
  of an input, in the order in which they are tried, and the number of runs behind a
  verdict of `fails` (`1` for a predicate; see `ContractShrinking.Runs`). Both predicates
  are functions to `Bool`, so the search is a computation that the kernel evaluates.
* `Problem.step`: the first candidate of `shrinks x`, in list order, that satisfies `pre`
  and `fails`; none when there is none.
* `Problem.search fuel x n`: at most `fuel` steps from `x`. It stops at an input with no
  accepted candidate (`Stop.localMinimum`) or when the fuel is used up while a step is still
  possible (`Stop.fuelExhausted`). The recursion is structural in the fuel, so no measure is
  needed to define it. With a measure that every candidate decreases, a fuel of the measure
  of the input is never used up (`Problem.search_of_measure`).
* `Problem.shrink`: checks the given input first and returns an `Outcome`: the input is
  outside the precondition, the failure is not reproduced on it, or a `Report` that keeps
  the original input beside the shrunk one, with the number of steps, why the search
  stopped, and an `Identity` of the target and the build, which is data that the caller
  supplies and that the shrinker copies (`Problem.shrink_sound`); nothing in this file
  verifies that it names what was run.

Local minimality is with respect to the candidates of `shrinks` only: the result has no
accepted candidate. It is not global minimality; `ContractShrinking.Controls` has an input
whose result is not the smallest counterexample.

Lean core only: no import.
-/

namespace ContractShrinking

/-- A shrinking problem over inputs of type `α`. -/
structure Problem (α : Type) where
  /-- The precondition of the contract: the valid domain. -/
  pre : α → Bool
  /-- The observed violation: the subject fails on the input. -/
  fails : α → Bool
  /-- The candidates to replace an input, in the order in which they are tried. -/
  shrinks : α → List α
  /-- The number of agreeing runs behind a verdict `fails x = true`: `1` for a predicate. -/
  runs : Nat := 1

/-- What was run, as recorded by the caller: an identifier of the target (for example the
hash of the generated source of the subject) and of the build (for example the compiler
version and options). Data only. -/
structure Identity where
  target : String
  build : String
deriving DecidableEq, Repr

/-- Why a search stopped. -/
inductive Stop where
  /-- No candidate of the result is accepted. -/
  | localMinimum
  /-- The fuel was used up while a candidate of the result was still accepted. -/
  | fuelExhausted
deriving DecidableEq, Repr

/-- The record of a shrink: the original counterexample, the shrunk one, the number of
accepted steps between them, why the search stopped, the number of runs behind each
verdict, and the identity that the caller supplied. -/
structure Report (α : Type) where
  original : α
  shrunk : α
  steps : Nat
  stop : Stop
  runs : Nat
  identity : Identity
deriving DecidableEq, Repr

/-- The outcome of a shrink of a reported counterexample. Every constructor keeps the
original input. `flaky` is returned by `shrinkRuns` only (`Problem.shrink_ne_flaky`). -/
inductive Outcome (α : Type) where
  /-- The input does not satisfy the precondition: it is not a counterexample. -/
  | outsideDomain (original : α)
  /-- The failure was not observed on the input. -/
  | notReproduced (original : α)
  /-- The runs on the input disagree; nothing was shrunk. -/
  | flaky (original : α)
  /-- The input is a counterexample, and this is the record of its shrink. -/
  | shrunk (report : Report α)
deriving DecidableEq, Repr

namespace Problem

variable {α : Type} (p : Problem α)

/-- A candidate is accepted when it satisfies the precondition and still fails. -/
def accept (x : α) : Bool := p.pre x && p.fails x

/-- One step: the first accepted candidate of `x`, in the order of `shrinks x`. -/
def step (x : α) : Option α := (p.shrinks x).find? p.accept

/-- At most `fuel` steps from `x`, with `n` steps already made: the input reached, the
number of steps, and why the search stopped. -/
def search : Nat → α → Nat → α × Nat × Stop
  | 0, x, n => (x, n, if (p.step x).isSome then .fuelExhausted else .localMinimum)
  | fuel + 1, x, n =>
    match p.step x with
    | none => (x, n, .localMinimum)
    | some c => search fuel c (n + 1)

/-- Shrink a reported counterexample `x` with at most `fuel` steps. The input itself is
checked first; `id` is copied into the report. -/
def shrink (fuel : Nat) (id : Identity) (x : α) : Outcome α :=
  if p.pre x then
    if p.fails x then
      let r := p.search fuel x 0
      .shrunk ⟨x, r.1, r.2.1, r.2.2, p.runs, id⟩
    else .notReproduced x
  else .outsideDomain x

/-! ## One step -/

/-- A step goes to a candidate that satisfies the precondition and fails. -/
theorem step_eq_some {x c : α} (h : p.step x = some c) :
    c ∈ p.shrinks x ∧ p.pre c = true ∧ p.fails c = true := by
  have hm := List.mem_of_find?_eq_some h
  have ha : p.accept c = true := List.find?_some h
  rw [accept, Bool.and_eq_true] at ha
  exact ⟨hm, ha⟩

/-- The search order: a step goes to the first accepted candidate, so every candidate
before it in `shrinks x` is rejected. -/
theorem step_first {x c : α} (h : p.step x = some c) :
    ∃ before after, p.shrinks x = before ++ c :: after ∧ ∀ a ∈ before, p.accept a = false := by
  obtain ⟨_, before, after, heq, hb⟩ := List.find?_eq_some_iff_append.mp h
  exact ⟨before, after, heq, fun a ha => by simpa using hb a ha⟩

/-- There is no step exactly when no candidate is accepted. -/
theorem step_eq_none_iff {x : α} : p.step x = none ↔ ∀ c ∈ p.shrinks x, p.accept c = false := by
  simp [step, List.find?_eq_none]

/-! ## The search -/

/-- Every input the search moves to is accepted: from an accepted input, the result
satisfies the precondition and fails, whatever the fuel. -/
theorem search_accept (fuel : Nat) (x : α) (n : Nat) (h : p.accept x = true) :
    p.accept (p.search fuel x n).1 = true := by
  induction fuel generalizing x n with
  | zero => exact h
  | succ fuel ih =>
    rw [search]
    split
    · exact h
    · next c hc =>
      have hs := p.step_eq_some hc
      exact ih c (n + 1) (by rw [accept, hs.2.1, hs.2.2]; rfl)

/-- The search stops at a local minimum exactly when no candidate of its result is
accepted. -/
theorem search_localMinimum_iff (fuel : Nat) (x : α) (n : Nat) :
    (p.search fuel x n).2.2 = .localMinimum ↔
      ∀ c ∈ p.shrinks (p.search fuel x n).1, p.accept c = false := by
  induction fuel generalizing x n with
  | zero =>
    rw [← step_eq_none_iff]
    show (if (p.step x).isSome then Stop.fuelExhausted else Stop.localMinimum) = _ ↔
      p.step x = none
    cases p.step x <;> simp
  | succ fuel ih =>
    rw [search]
    split
    · next hc => simpa [← step_eq_none_iff] using hc
    · exact ih _ _

/-- The search makes at most `fuel` steps. -/
theorem search_steps (fuel : Nat) (x : α) (n : Nat) :
    n ≤ (p.search fuel x n).2.1 ∧ (p.search fuel x n).2.1 ≤ n + fuel := by
  induction fuel generalizing x n with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ fuel ih =>
    rw [search]
    split
    · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
    · have := ih ‹α› (n + 1)
      omega

/-- With a measure that every candidate decreases, each step costs at least one unit of
it: the measure of the result plus the number of steps made is at most the measure of the
input. In particular the result is not larger than the input. -/
theorem search_size (size : α → Nat) (hdec : ∀ x, ∀ c ∈ p.shrinks x, size c < size x)
    (fuel : Nat) (x : α) (n : Nat) :
    size (p.search fuel x n).1 + (p.search fuel x n).2.1 ≤ size x + n := by
  induction fuel generalizing x n with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [search]
    split
    · exact Nat.le_refl _
    · next c hc =>
      have h1 := ih c (n + 1)
      have h2 := hdec x c (p.step_eq_some hc).1
      omega

/-- Well-founded search: with a measure that every candidate decreases, a fuel of at least
the measure of the input is never used up, so the search stops at a local minimum. -/
theorem search_of_measure (size : α → Nat) (hdec : ∀ x, ∀ c ∈ p.shrinks x, size c < size x)
    (fuel : Nat) (x : α) (n : Nat) (hfuel : size x ≤ fuel) :
    (p.search fuel x n).2.2 = .localMinimum := by
  induction fuel generalizing x n with
  | zero =>
    show (if (p.step x).isSome then Stop.fuelExhausted else Stop.localMinimum) = _
    cases hc : p.step x with
    | none => rfl
    | some c =>
      have := hdec x c (p.step_eq_some hc).1
      omega
  | succ fuel ih =>
    rw [search]
    split
    · rfl
    · next c hc =>
      have := hdec x c (p.step_eq_some hc).1
      exact ih c (n + 1) (by omega)

/-! ## The outcome -/

/-- On an input that satisfies the precondition and fails, the outcome is the report of
the search from it: a counterexample is never dropped. -/
theorem shrink_eq (fuel : Nat) (id : Identity) (x : α) (hpre : p.pre x = true)
    (hfails : p.fails x = true) :
    p.shrink fuel id x =
      .shrunk ⟨x, (p.search fuel x 0).1, (p.search fuel x 0).2.1, (p.search fuel x 0).2.2,
        p.runs, id⟩ := by
  simp [shrink, hpre, hfails]

/-- The outcome names the first check that the input does not pass. -/
theorem shrink_outsideDomain (fuel : Nat) (id : Identity) (x : α) (hpre : p.pre x = false) :
    p.shrink fuel id x = .outsideDomain x := by
  simp [shrink, hpre]

theorem shrink_notReproduced (fuel : Nat) (id : Identity) (x : α) (hpre : p.pre x = true)
    (hfails : p.fails x = false) : p.shrink fuel id x = .notReproduced x := by
  simp [shrink, hpre, hfails]

/-- A report is only made of a counterexample, and what it holds: the original input and
the identity unchanged, an original and a shrunk input that both satisfy the precondition
and fail, and at most `fuel` steps. -/
theorem shrink_sound {fuel : Nat} {id : Identity} {x : α} {r : Report α}
    (h : p.shrink fuel id x = .shrunk r) :
    r.original = x ∧ r.identity = id ∧ r.runs = p.runs ∧
      p.pre r.original = true ∧ p.fails r.original = true ∧
      p.pre r.shrunk = true ∧ p.fails r.shrunk = true ∧ r.steps ≤ fuel := by
  cases hpre : p.pre x with
  | false => rw [p.shrink_outsideDomain fuel id x hpre] at h; cases h
  | true =>
    cases hfails : p.fails x with
    | false => rw [p.shrink_notReproduced fuel id x hpre hfails] at h; cases h
    | true =>
      rw [p.shrink_eq fuel id x hpre hfails] at h
      cases h
      have ha := p.search_accept fuel x 0 (by rw [accept, hpre, hfails]; rfl)
      rw [accept, Bool.and_eq_true] at ha
      have hs := (p.search_steps fuel x 0).2
      exact ⟨rfl, rfl, rfl, hpre, hfails, ha.1, ha.2, by simpa using hs⟩

/-- Local minimality, as far as the search establishes it: the report says `localMinimum`
exactly when no candidate of the shrunk input satisfies the precondition and fails. -/
theorem shrink_localMinimum_iff {fuel : Nat} {id : Identity} {x : α} {r : Report α}
    (h : p.shrink fuel id x = .shrunk r) :
    r.stop = .localMinimum ↔
      ∀ c ∈ p.shrinks r.shrunk, ¬ (p.pre c = true ∧ p.fails c = true) := by
  have hs := p.shrink_sound h
  rw [p.shrink_eq fuel id x (hs.1 ▸ hs.2.2.2.1) (hs.1 ▸ hs.2.2.2.2.1)] at h
  cases h
  rw [p.search_localMinimum_iff]
  simp [accept]

/-- With a measure that every candidate decreases, the measure of the shrunk input plus
the number of steps is at most the measure of the original. -/
theorem shrink_size (size : α → Nat) (hdec : ∀ x, ∀ c ∈ p.shrinks x, size c < size x)
    {fuel : Nat} {id : Identity} {x : α} {r : Report α} (h : p.shrink fuel id x = .shrunk r) :
    size r.shrunk + r.steps ≤ size r.original := by
  have hs := p.shrink_sound h
  rw [p.shrink_eq fuel id x (hs.1 ▸ hs.2.2.2.1) (hs.1 ▸ hs.2.2.2.2.1)] at h
  cases h
  exact p.search_size size hdec fuel x 0

/-- With such a measure and a fuel of at least the measure of the input, every report says
`localMinimum`: the fuel is never used up. -/
theorem shrink_of_measure (size : α → Nat) (hdec : ∀ x, ∀ c ∈ p.shrinks x, size c < size x)
    {fuel : Nat} {id : Identity} {x : α} {r : Report α} (hfuel : size x ≤ fuel)
    (h : p.shrink fuel id x = .shrunk r) : r.stop = .localMinimum := by
  have hs := p.shrink_sound h
  rw [p.shrink_eq fuel id x (hs.1 ▸ hs.2.2.2.1) (hs.1 ▸ hs.2.2.2.2.1)] at h
  cases h
  exact p.search_of_measure size hdec fuel x 0 hfuel

/-- `shrink` never answers `flaky`: its predicate has one verdict for an input. -/
theorem shrink_ne_flaky (fuel : Nat) (id : Identity) (x y : α) :
    p.shrink fuel id x ≠ .flaky y := by
  unfold shrink
  split
  · split <;> exact fun h => Outcome.noConfusion h
  · exact fun h => Outcome.noConfusion h

end Problem

end ContractShrinking
