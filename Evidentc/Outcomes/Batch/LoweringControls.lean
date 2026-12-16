import Evidentc.Outcomes.Batch.Lowering

/-!
# Falsification controls of the lowered batch

The controls of the preregistration of batch-failures at a066544, addendum B.4. Each is a variant of the program of
`Evidentc.Outcomes.Batch.Layout`, built from the same parts, with another count of the aggregation loop,
another sentinel, or an aggregate that keeps the first failure it visits. They are defined here
and not in `Evidentc.Outcomes.Batch.Layout`, so that the layout and its lowering do not hold forms that
only the controls use. The words of a variant are `result` (`run_control`, an instance of
`run_loops`, for every `N` and array), and whenever the checked lowerings succeed, its Rust and
WGSL functions leave them (`rust_run_control`, `wgsl_run_control`). Each control theorem shows,
on a batch of two elements with the bound `10` decided by the kernel, that the property it
targets fails. The driver of the experiment batch-failures ran the same variants, lowered to
Rust, on its vectors and reported the verdict `fail` for each; it was removed with the
experiment.
-/

namespace Evidentc.Outcomes.Batch.Layout.Controls

open Evidentc Evidentc.Outcomes Evidentc.Outcomes.Batch Evidentc.Outcomes.Batch.Layout

/-! ## The variants -/

/-- The aggregate kept in the word `4N`. -/
inductive Agg where
  /-- The union of the bits of the identities (bitwise or), as in `program`. -/
  | union
  /-- The status of the first failing element visited (a control: not commutative). -/
  | firstVisited
  deriving DecidableEq, Repr

/-- The update of the word `4N` (variable `mask`) by the status `st` of one element. -/
def aggExpr : Agg → Ir.Expr
  | .union => unionExpr
  | .firstVisited => .select .eq (.var "mask") (lit 0) (.var "st") (.var "mask")

/-- One step of the aggregate of the word `4N`, as `aggExpr` computes it. -/
def aggStep : Agg → BitVec 32 → BitVec 32 → BitVec 32
  | .union => unionStep
  | .firstVisited => fun acc st => if (acc == BitVec.ofNat 32 0) = true then st else acc

theorem aggExpr_eval (g : Agg) : UpdEval (aggExpr g) (aggStep g) := by
  cases g with
  | union => exact unionExpr_eval
  | firstVisited =>
    intro env acc st mu hm h
    simp only [aggExpr, Ir.Expr.eval, hm, h, lit, Option.map_some, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Ir.CmpOp.apply, aggStep]
    rfl

/-- A variant of the program: the order of visit, the aggregate, the count of the
aggregation loop and the sentinel. -/
structure Variant where
  order : Order := .forward
  agg : Agg := .union
  /-- How many elements fewer than `N` the aggregation loop visits. -/
  skip : Nat := 0
  /-- How much below `N` the sentinel is. -/
  sentinelBelow : Nat := 0
  deriving DecidableEq, Repr

/-- The program of a variant for `N` elements and the bound `lim`. -/
def controlProgram (N : Nat) (lim : BitVec 32) (v : Variant) : Ir.IndexedProgram where
  len := 4 * N + 2
  body :=
    [.loop "i" N (elemBody N lim),
     .stmt (.decl "mask" (lit 0)),
     .stmt (.decl "m" (lit (N - v.sentinelBelow))),
     .loop "j" (N - v.skip) (aggBody N v.order (aggExpr v.agg)),
     .store (lit (4 * N)) (.var "mask"),
     .store (lit (4 * N + 1)) (.var "m")]

def lost : Variant := { skip := 1 }
def sentinelInRange : Variant := { sentinelBelow := 1 }
def firstForward : Variant := { agg := .firstVisited }
def firstReverse : Variant := { agg := .firstVisited, order := .reverse }

/-- The variants that the driver of batch-failures compiled and ran, with the names of their
functions in the generated code. -/
def variants : List (String × Variant) :=
  [("batch_lost", lost), ("batch_sentinel", sentinelInRange), ("first_forward", firstForward),
   ("first_reverse", firstReverse)]

/-- The words that a variant leaves. -/
def result (N : Nat) (lim : BitVec 32) (s : List (BitVec 32)) (v : Variant) : List (BitVec 32) :=
  resultOf N lim s v.order (aggStep v.agg) (N - v.sentinelBelow) (N - v.skip)

/-- Every variant leaves `result` in every array of `4N + 2` words. -/
theorem run_control (N : Nat) (lim : BitVec 32) (s : List (BitVec 32)) (v : Variant)
    (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) :
    (controlProgram N lim v).run s = some (result N lim s v) :=
  run_loops N lim s v.order (aggExpr v.agg) (aggStep v.agg) (aggExpr_eval v.agg)
    (N - v.sentinelBelow) (N - v.skip) (Nat.sub_le N v.skip) hn hs

/-- Whenever the checked Rust lowering succeeds, the Rust function of a variant leaves
`result`. -/
theorem rust_run_control (N : Nat) (lim : BitVec 32) (s : List (BitVec 32)) (name : String)
    (v : Variant) (f : Rust.IndexedFnDef)
    (hf : (controlProgram N lim v).toRust? name stateName = .ok f) (hn : 4 * N + 2 < 2 ^ 32)
    (hs : s.length = 4 * N + 2) : f.run s = some (result N lim s v) := by
  rw [Ir.IndexedProgram.toRust?_run name stateName _ f hf, run_control N lim s v hn hs]

/-- The same for the WGSL function, for every outcome `o` of an out-of-bounds access. -/
theorem wgsl_run_control (N : Nat) (lim : BitVec 32) (s : List (BitVec 32)) (name : String)
    (v : Variant) (f : Wgsl.IndexedFnDef)
    (hf : (controlProgram N lim v).toWgsl? name stateName = .ok f) (o : Oob)
    (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) : f.run o s = some (result N lim s v) := by
  rw [Ir.IndexedProgram.toWgsl?_run name stateName _ f hf o, run_control N lim s v hn hs]

/-- The checked lowerings succeed for every variant with `N = 8` and the bound `1000`. -/
theorem lowerings_ok_control :
    variants.all (fun p => (controlProgram defaultN defaultLim p.2).stateChecked stateName) = true := by
  decide

/-! ## The batches of the controls -/

/-- A batch whose only failure is its last element: `1 + 3` succeeds, `2 + 9` exceeds `10`. -/
def lastFails : List (BitVec 32) := [1, 2, 3, 9, 0, 0, 0, 0, 0, 0]

/-- A batch with no failure. -/
def noneFails : List (BitVec 32) := [1, 2, 3, 4, 0, 0, 0, 0, 0, 0]

/-- A batch with different failures at its two elements: `0xFFFFFFFF + 1` wraps (`overflow`),
`2 + 9` exceeds `10` (`limit`). -/
def bothFail : List (BitVec 32) := [0xFFFFFFFF, 2, 1, 9, 0, 0, 0, 0, 0, 0]

/-! ## Lost failure: the aggregation loop skips the last element -/

/-- The variant `lost` reports neither the identity nor the index of the failure: its mask and
sentinel words differ from those of the reference. -/
theorem lost_misses :
    (controlProgram 2 10 lost).run lastFails = some (result 2 10 lastFails lost) ∧
      cell (result 2 10 lastFails lost) 8 = 0 ∧
      cell (expected 2 10 lastFails) 8 = 2 ∧
      decode 2 (cell (result 2 10 lastFails lost) 9).toNat = none ∧
      minFailingIndex (reference (elem 10) (pairs 2 lastFails)) = some 1 :=
  ⟨run_control 2 10 lastFails lost (by decide) rfl, by decide, by decide, by decide, by decide⟩

/-! ## Reordered non-commutative aggregation -/

/-- Keeping the first failure visited: in input order it is the identity at the minimum
failing index (`overflow`, status `1`), in reverse order it is `limit` (status `2`). -/
theorem firstVisited_order_dependent :
    (controlProgram 2 10 firstForward).run bothFail = some (result 2 10 bothFail firstForward) ∧
      (controlProgram 2 10 firstReverse).run bothFail = some (result 2 10 bothFail firstReverse) ∧
      cell (result 2 10 bothFail firstForward) 8 = 1 ∧
      cell (result 2 10 bothFail firstReverse) 8 = 2 ∧
      minFailingIndex (reference (elem 10) (pairs 2 bothFail)) = some 0 ∧
      cell (expected 2 10 bothFail) 4 = 1 :=
  ⟨run_control 2 10 bothFail firstForward (by decide) rfl,
    run_control 2 10 bothFail firstReverse (by decide) rfl,
    by decide, by decide, by decide, by decide⟩

/-! ## Sentinel collision: the sentinel `N - 1` is an index -/

/-- With the sentinel `N - 1`, a batch with no failure and a batch whose only failure is its
last element leave the same sentinel word, though their minimum failing indices differ; so the
word does not realize `minFailingIndex`. -/
theorem sentinel_collides :
    (controlProgram 2 10 sentinelInRange).run noneFails = some (result 2 10 noneFails sentinelInRange) ∧
      (controlProgram 2 10 sentinelInRange).run lastFails = some (result 2 10 lastFails sentinelInRange) ∧
      cell (result 2 10 noneFails sentinelInRange) 9 = cell (result 2 10 lastFails sentinelInRange) 9 ∧
      minFailingIndex (reference (elem 10) (pairs 2 noneFails)) = none ∧
      minFailingIndex (reference (elem 10) (pairs 2 lastFails)) = some 1 :=
  ⟨run_control 2 10 noneFails sentinelInRange (by decide) rfl,
    run_control 2 10 lastFails sentinelInRange (by decide) rfl,
    by decide, by decide, by decide⟩

end Evidentc.Outcomes.Batch.Layout.Controls
