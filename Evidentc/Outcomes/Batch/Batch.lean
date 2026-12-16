import Evidentc.Outcomes

/-!
# A batch of scalar outcomes, its sequential reference and its schedules

A batch is a list of inputs `xs` and a scalar implementation `f : α → Outcome β ε` of the
shared evidentc library (`Evidentc.Outcomes`); the scalar outcome (a value, or a failure
identified by its name with a payload) is reused as it is. The sequential reference
(`reference`) applies `f` to every element in input order.

Concurrent execution is modelled, as in experiments/storage-lowering, by sequential orders of
whole invocations. A schedule `σ : List Nat` is the order in which the invocations of the
indices complete; each invocation computes its own element and writes only its own cell of a
store (`invoke`, `run`); an index past the batch writes nothing (a bounds check). A grouping
is a list of groups, run one group after another (`List.flatten`), so every grouping of every
order is a schedule. A schedule may repeat an index (duplicate processing) or omit one (a
lost element). The per-element observation (`observe`) reads the cells of the batch; a cell
that no invocation wrote is `none`.

Theorems:

* `run_apply`: the cell of an index is the outcome of its element when the schedule holds the
  index, and is not written otherwise, for every order, grouping and repetition.
* `observe_run`: for every schedule that holds each index of the batch, the per-element
  observation is the sequential reference (`observe_runGroups` for groupings).
* `run_independent`, `run_ok`: a cell depends on its own element only; a successful element is
  observed with its value whatever the other elements return.
* `run_admits`: if `f` satisfies a declaration (`Evidentc.Outcomes.Satisfies`) and the inputs
  are declared, every observed cell is admitted by the declaration at its input.
* `allOrNothing_reference`: the all-or-nothing observation (all values, or the failure at the
  smallest failing input index, with its identity, index and payload) of the reference is the
  sequential loop that stops at the first failure; `allOrNothing_run` for every schedule that
  holds each index. The batch evaluates the elements after the first failure, which the loop
  does not; the two agree as observations because `f` is a total Lean function (whether its
  execution on those elements is safe is the scalar execution question, not modelled here).
-/

namespace Evidentc.Outcomes.Batch

open Evidentc.Outcomes

variable {α β ε : Type}

/-- The sequential reference: the scalar outcome of every element, in input order. -/
def reference (f : α → Outcome β ε) (xs : List α) : List (Outcome β ε) := xs.map f

/-- A store of per-element cells; `none` is a cell that no invocation wrote. -/
abbrev Store (β ε : Type) := Nat → Option (Outcome β ε)

/-- The invocation of index `i`: it computes its element and writes only cell `i`. An index
past the batch writes nothing. -/
def invoke (f : α → Outcome β ε) (xs : List α) (st : Store β ε) (i : Nat) : Store β ε :=
  match xs[i]? with
  | some x => fun j => if j = i then some (f x) else st j
  | none => st

/-- The invocations of the schedule `σ`, each to its end, in the order of the list. -/
def run (f : α → Outcome β ε) (xs : List α) (σ : List Nat) : Store β ε :=
  σ.foldl (invoke f xs) fun _ => none

/-- The per-element observation of the first `n` cells. -/
def observe (st : Store β ε) (n : Nat) : List (Option (Outcome β ε)) := (List.range n).map st

/-- A schedule holds each index of the batch (in any order, possibly with repetitions and
indices past the batch). -/
def Covers (xs : List α) (σ : List Nat) : Prop := ∀ i, i < xs.length → i ∈ σ

theorem foldl_invoke (f : α → Outcome β ε) (xs : List α) (σ : List Nat) (st : Store β ε)
    (j : Nat) :
    σ.foldl (invoke f xs) st j =
      match xs[j]? with
      | some x => if j ∈ σ then some (f x) else st j
      | none => st j := by
  induction σ generalizing st with
  | nil => cases xs[j]? <;> simp
  | cons i σ ih =>
    rw [List.foldl_cons, ih]
    cases hj : xs[j]? with
    | none =>
      simp only [invoke]
      cases hi : xs[i]? with
      | none => rfl
      | some y =>
        simp only
        have : j ≠ i := by intro h; subst h; rw [hj] at hi; cases hi
        simp [this]
    | some x =>
      simp only [List.mem_cons]
      by_cases hm : j ∈ σ
      · simp [hm]
      · by_cases hji : j = i
        · subst hji; simp [invoke, hj, hm]
        · simp [invoke, hm, hji]
          cases xs[i]? <;> simp [hji]

/-- The cell of an index, for every schedule: the outcome of its element when the schedule
holds the index, otherwise not written. -/
theorem run_apply (f : α → Outcome β ε) (xs : List α) (σ : List Nat) (j : Nat) :
    run f xs σ j = if j ∈ σ then xs[j]?.map f else none := by
  rw [run, foldl_invoke]
  cases xs[j]? <;> simp

theorem observe_reference (f : α → Outcome β ε) (xs : List α) :
    (List.range xs.length).map (fun j => xs[j]?.map f) = (reference f xs).map some := by
  apply List.ext_getElem
  · simp [reference]
  · intro j h1 h2
    simp at h1
    simp [reference, h1]

/-- For every schedule that holds each index of the batch, in any order and with any
repetitions, the per-element observation is the sequential reference. -/
theorem observe_run (f : α → Outcome β ε) (xs : List α) (σ : List Nat) (h : Covers xs σ) :
    observe (run f xs σ) xs.length = (reference f xs).map some := by
  rw [← observe_reference, observe]
  apply List.map_congr_left
  intro j hj
  rw [run_apply, if_pos (h j (List.mem_range.1 hj))]

/-- The same for a grouping: groups run one after another, each in its own order. -/
theorem observe_runGroups (f : α → Outcome β ε) (xs : List α) (gs : List (List Nat))
    (h : Covers xs gs.flatten) :
    observe (run f xs gs.flatten) xs.length = (reference f xs).map some :=
  observe_run f xs gs.flatten h

/-- A permutation of the indices of the batch holds each of them. -/
theorem covers_of_perm (xs : List α) (σ : List Nat) (h : σ.Perm (List.range xs.length)) :
    Covers xs σ := fun _ hi => h.mem_iff.2 (List.mem_range.2 hi)

/-- A cell depends on its own element only: two batches that agree at index `i` have the same
cell `i`, whatever the other elements are. -/
theorem run_independent (f : α → Outcome β ε) (xs ys : List α) (σ : List Nat) (i : Nat)
    (h : xs[i]? = ys[i]?) : run f xs σ i = run f ys σ i := by
  rw [run_apply, run_apply, h]

/-- A successful element is observed with its value, whatever the other elements return. -/
theorem run_ok (f : α → Outcome β ε) (xs : List α) (σ : List Nat) (i : Nat) (x : α) (v : β)
    (hx : xs[i]? = some x) (hv : f x = .ok v) (hi : i ∈ σ) : run f xs σ i = some (.ok v) := by
  rw [run_apply, if_pos hi, hx, Option.map_some, hv]

/-- Scalar correctness lifts to the batch: every written cell is admitted by the declaration
at its input. -/
theorem run_admits [DecidableEq ε] {req : Requirement α} {d : Decl α β ε}
    {f : α → Outcome β ε} (hs : Satisfies req d f) (xs : List α) (σ : List Nat)
    (hd : ∀ x, x ∈ xs → d.space x = true) (i : Nat) (x : α) (hx : xs[i]? = some x)
    (hi : i ∈ σ) : ∃ o, run f xs σ i = some o ∧ d.Admits x o := by
  refine ⟨f x, by rw [run_apply, if_pos hi, hx, Option.map_some], ?_⟩
  exact (checkAt_parts (checkAt_of_satisfies hs x)).2 (hd x (List.mem_of_getElem? hx))

/-! ## Input-index precedence: all-or-nothing -/

/-- The first failure of a list of outcomes, with its index (from `k`), identity and payload. -/
def firstFailure : Nat → List (Outcome β ε) → Option (Nat × String × ε)
  | _, [] => none
  | k, .ok _ :: rs => firstFailure (k + 1) rs
  | k, .err n e :: _ => some (k, n, e)

/-- The values of the successes. -/
def okValues (rs : List (Outcome β ε)) : List β :=
  rs.filterMap fun | .ok v => some v | .err _ _ => none

/-- All-or-nothing: every value, or the failure at the smallest failing input index. Its
failure is again an `Outcome` failure: the same identity, with the index and the payload. -/
def allOrNothing (rs : List (Outcome β ε)) : Outcome (List β) (Nat × ε) :=
  match firstFailure 0 rs with
  | some (i, n, e) => .err n (i, e)
  | none => .ok (okValues rs)

/-- The sequential loop that stops at the first failure. -/
def earlyExit (f : α → Outcome β ε) : Nat → List α → Outcome (List β) (Nat × ε)
  | _, [] => .ok []
  | k, x :: xs =>
    match f x with
    | .err n e => .err n (k, e)
    | .ok v =>
      match earlyExit f (k + 1) xs with
      | .ok vs => .ok (v :: vs)
      | .err n p => .err n p

theorem allOrNothing_from (f : α → Outcome β ε) (k : Nat) (xs : List α) :
    (match firstFailure k (reference f xs) with
      | some (i, n, e) => Outcome.err n (i, e)
      | none => .ok (okValues (reference f xs))) = earlyExit f k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [reference, List.map_cons, earlyExit] at ih ⊢
    cases hf : f x with
    | err n e => simp [firstFailure]
    | ok v =>
      simp only [firstFailure, okValues, List.filterMap_cons]
      rw [← ih (k + 1)]
      cases firstFailure (k + 1) (List.map f xs) <;> rfl

/-- The all-or-nothing observation of the reference is the sequential early-exit loop. -/
theorem allOrNothing_reference (f : α → Outcome β ε) (xs : List α) :
    allOrNothing (reference f xs) = earlyExit f 0 xs :=
  allOrNothing_from f 0 xs

/-- For every schedule that holds each index, all-or-nothing read from the store is the
sequential early-exit loop. -/
theorem allOrNothing_run (f : α → Outcome β ε) (xs : List α) (σ : List Nat) (h : Covers xs σ) :
    allOrNothing ((observe (run f xs σ) xs.length).filterMap id) = earlyExit f 0 xs := by
  rw [observe_run f xs σ h, List.filterMap_map]
  simp only [Function.comp_def, id, List.filterMap_some]
  exact allOrNothing_reference f xs

/-- The failure that `firstFailure` reports is the outcome at its index: the identity and
payload can be read back from the per-element store at the minimum failing index. -/
theorem firstFailure_get (rs : List (Outcome β ε)) (k i : Nat) (n : String) (e : ε)
    (h : firstFailure k rs = some (i, n, e)) : k ≤ i ∧ rs[i - k]? = some (.err n e) := by
  induction rs generalizing k with
  | nil => simp [firstFailure] at h
  | cons r rs ih =>
    cases r with
    | err n' e' =>
      simp only [firstFailure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    | ok v =>
      simp only [firstFailure] at h
      obtain ⟨hk, hr⟩ := ih (k + 1) h
      refine ⟨by omega, ?_⟩
      have : i - k = (i - (k + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ, hr]

end Evidentc.Outcomes.Batch
