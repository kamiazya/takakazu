import Evidentc.Outcomes.Batch.Scope
import Evidentc.Outcomes.Batch.Aggregate

/-!
# Falsification controls

Each control is an observation, a schedule or an aggregation that a property of
`Evidentc.Outcomes.Batch` must reject; each theorem shows, on a concrete batch decided by the kernel
(`decide`), that the targeted property fails for it. The scalar computation is a checked
reciprocal on naturals, `recip x`, which fails with the identity `zero` (payload `x`) at `0`.
-/

namespace Evidentc.Outcomes.Batch.Controls

open Evidentc.Outcomes Evidentc.Outcomes.Batch

/-- The scalar computation of the controls. -/
def recip (x : Nat) : Outcome Nat Nat := if x = 0 then .err "zero" x else .ok (100 / x)

/-! ## Lost errors -/

/-- A schedule that omits index 1 loses its failure: the observation is not the reference. -/
theorem omitted_lost :
    observe (run recip [1, 0] [0]) 2 ≠ (reference recip [1, 0]).map some := by decide

theorem omitted_not_covers : ¬ Covers [1, 0] [0] := fun h => by
  have := h 1 (by decide)
  simp at this

/-- An any-error impostor that always reports no error differs from any-error. -/
def noErrors (_ : List (Outcome Nat Nat)) : Bool := false

theorem noErrors_lost : noErrors (reference recip [1, 0]) ≠ anyError (reference recip [1, 0]) := by
  decide

/-! ## Reordered precedence: first error by completion order -/

/-- The first failure in completion order `σ`. -/
def firstByCompletion (xs : List Nat) (σ : List Nat) : Option (Nat × String × Nat) :=
  (σ.map fun i =>
    match xs[i]?.map recip with
    | some (.err n e) => some (i, n, e)
    | _ => none).foldl firstOp none

/-- Two permutations of the same batch report different failures. -/
theorem completion_order_dependent :
    firstByCompletion [0, 0] [0, 1] ≠ firstByCompletion [0, 0] [1, 0] := by decide

/-- On a permitted schedule, completion order differs from input-index precedence. -/
theorem completion_ne_index :
    firstByCompletion [0, 0] [1, 0] ≠ firstFailure 0 (reference recip [0, 0]) := by decide

/-! ## All-error impostor: the whole dispatch invalidated where element scope is declared -/

/-- The success at index 0 is not observed under dispatch scope. -/
theorem dispatch_loses_success :
    (underScope .dispatch (reference recip [1, 0]))[0]? = some (.invalidated 1) ∧
    (underScope .element (reference recip [1, 0]))[0]? = some (.done (.ok 100)) := by decide

/-! ## All-success impostor: failures replaced by a default -/

def allOk (d : Nat) (rs : List (Outcome Nat Nat)) : List (Outcome Nat Nat) :=
  rs.map fun | .ok v => .ok v | .err _ _ => .ok d

theorem allOk_loses :
    anyError (allOk 0 (reference recip [1, 0])) = false ∧
    anyError (reference recip [1, 0]) = true := by decide

/-! ## Invalid partial results: a failed input replaced by a default -/

/-- A dependent stage that reads a failed input as `d` and reports a success. -/
def stageFill (d : Nat) (deps : Nat → List Nat) (h : List Nat → Outcome Nat Nat)
    (rs : List (Outcome Nat Nat)) (m : Nat) : List (Cell Nat Nat) :=
  (List.range m).map fun j =>
    .done (h ((deps j).map fun i =>
      match rs[i]? with
      | some (Outcome.ok v) => v
      | _ => d))

def sumDeps (_ : Nat) : List Nat := [0, 1]

def sumOut (vs : List Nat) : Outcome Nat Nat := .ok (vs.foldl (· + ·) 0)

/-- Output 0 reads the failed input 1; the impostor reports the success 100, `stage` reports
the invalidation caused by index 1. -/
theorem fill_drops :
    (stageFill 0 sumDeps sumOut (reference recip [1, 0]) 1)[0]? = some (.done (.ok 100)) ∧
    (stage sumDeps sumOut (reference recip [1, 0]) 1)[0]? = some (.invalidated 1) := by decide

/-! ## Order-dependent aggregation -/

/-- `firstOp` is not commutative (`firstOp_not_comm`), and its fold over two permutations of
the same summaries differs, so `schedule_independent` cannot apply to it. -/
theorem firstOp_schedule_dependent :
    [some 0, some 1].foldl firstOp none ≠ [some 1, some 0].foldl firstOp none := by decide

/-! ## Count overflow -/

/-- A count that wraps modulo `m`. -/
def wrapCount (m : Nat) (rs : List (Outcome Nat Nat)) : Nat :=
  (rs.map fun o => if isErr o then 1 else 0).foldl (fun a b => (a + b) % m) 0

/-- Two failures counted modulo 2 report none; the saturating count does not. -/
theorem wrap_loses_errors :
    wrapCount 2 (reference recip [0, 0]) = 0 ∧ anyError (reference recip [0, 0]) = true ∧
    (satCount 1 (reference recip [0, 0])).val = 1 := by decide

/-! ## Sentinel collision -/

/-- With the sentinel `1`, an index inside the batch of length 2, a failure at index 1 and no
failure give the same aggregate. -/
theorem sentinelInRange_collides :
    minSentinel 1 (reference recip [1, 0]) = minSentinel 1 (reference recip [1, 1]) ∧
    minFailingIndex (reference recip [1, 0]) ≠ minFailingIndex (reference recip [1, 1]) := by
  decide

theorem sentinelInRange_not_realizes :
    ¬ Realizes (minFailingIndex : List (Outcome Nat Nat) → _) (minSentinel 1) :=
  not_realizes (reference recip [1, 0]) (reference recip [1, 1]) sentinelInRange_collides.1
    sentinelInRange_collides.2

/-! ## Duplicate processing -/

/-- Processing the failed element twice changes the saturating count. -/
theorem satCount_duplicate :
    (satCount 4 (reference recip [0])).val = 1 ∧ (satCount 4 (reference recip [0, 0])).val = 2 :=
  by decide

/-- In contrast, the minimum index absorbs a repeated element: an instance of
`foldl_append_dup`. -/
theorem minOpt_duplicate (l d : List (Option Nat)) (hd : ∀ x, x ∈ d → x ∈ l) (s : Option Nat) :
    (l ++ d).foldl minOpt s = l.foldl minOpt s :=
  foldl_append_dup minOpt l d hd s

/-! ## Too narrow identity set -/

/-- With one bit for the declared identities `a, b`, the failure `b` is lost from the union. -/
theorem narrowUnion_lost :
    failureSet (w := 1) ["a", "b"] [(.err "b" 0 : Outcome Nat Nat)] = 0#1 ∧
    [(.err "b" 0 : Outcome Nat Nat)].any (hasName "b") = true := by decide

end Evidentc.Outcomes.Batch.Controls
