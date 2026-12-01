import HeatGrid.Model
import Evidentc.Ir.Indexed

/-!
# The heat step as a loop over the cells

`loopProgram P` is the step of `HeatGrid.Model` written as an indexed program of the IR
(`Evidentc.Ir.IndexedProgram`), which updates the array of `n` cells in place with a loop over
the interior cells, instead of one expression per cell:

```
let first = state[0];
let mut prev = first;                 -- the old value of the left neighbour
for i in 0..(n - 2) {                 -- cell i + 1, for the interior cells 1 to n - 2
    let c = state[i + 1];
    let r = state[i + 2];
    state[i + 1] = (prev * p + c * (2^s - 2p) + r * p) >> s;
    prev = c;
}
```

A cell is replaced as soon as its new value is computed, so the loop carries the old value of
the left neighbour in `prev`; the right neighbour `state[i + 2]` is not yet replaced when it
is read. The indices are the counter plus `1` and `2`, below `n` because the counter is below
`n - 2`, which the check of the IR proves from the loop bound (`Ir.Expr.bound`).

The boundary rule is written out (`Ir.Indexed`: the IR has no implicit rule at the edges):

* `held`: the end cells are not written. With fewer than 3 cells no cell is updated; the body
  then writes cell `0` back with its own value, so that the function reads its parameter
  (rustc's `unused_variables` lint, an error under `-D warnings`, reports a parameter that is
  never read).
* `reflecting`: before the loop, the old values of the cells `0`, `min 1 (n - 1)`, `n - 2`
  and `n - 1` are read with constant indices; after it, cell `0` is replaced by the step of
  `(u[0], u[0], u[1])` and cell `n - 1` by the step of `(u[n-2], u[n-1], u[n-1])`, the
  missing neighbour being the cell itself. With one cell both writes are to cell `0`, with
  the same value; with fewer than 3 cells there is no loop.

`loopProgram_run` proves that the program leaves `next P u` in every array `u` of `n` cells
(`1 ≤ n < 2^32`), and `loopProgram_eq_program` that it agrees with the unrolled program
`program P` on every list of words, for `n ≤ maxCells`. The stability theorems are about
`next`, so they hold for the loop as they are.
-/

namespace HeatGrid

open Evidentc

/-- `(l * p + c * (2^s - 2p) + r * p) >> s`, the step of a cell from its left neighbour, itself
and its right neighbour. -/
def stepExpr (P : Params) (l c r : Ir.Expr) : Ir.Expr :=
  .shr (.add (.add (.mul l (.lit (wSide P))) (.mul c (.lit (wCentre P)))) (.mul r (.lit (wSide P))))
    P.s

/-- A constant index. -/
def idx (k : Nat) : Ir.Expr := .lit (BitVec.ofNat 32 k)

/-- One iteration of the loop over the interior cells: cell `i + 1`. -/
def interiorBody (P : Params) : List Ir.IStmt :=
  [.load "c" (.add (.var "i") (.lit 1)),
   .load "r" (.add (.var "i") (.lit 2)),
   .store (.add (.var "i") (.lit 1)) (stepExpr P (.var "prev") (.var "c") (.var "r")),
   .stmt (.assign "prev" (.var "c"))]

/-- The loop over the interior cells, after `first` holds cell `0`; none with fewer than 3
cells. -/
def interior (P : Params) : List Ir.IStmt :=
  if 3 ≤ P.n then [.stmt (.decl "prev" (.var "first")), .loop "i" (P.n - 2) (interiorBody P)]
  else []

/-- The step as an indexed program that updates the `n` cells in place. -/
def loopProgram (P : Params) : Ir.IndexedProgram where
  len := P.n
  body :=
    match P.boundary with
    | .held =>
      if 3 ≤ P.n then .load "first" (idx 0) :: interior P
      else [.load "first" (idx 0), .store (idx 0) (.var "first")]
    | .reflecting =>
      [.load "first" (idx 0), .load "second" (idx (min 1 (P.n - 1))),
        .load "penult" (idx (P.n - 2)), .load "last" (idx (P.n - 1))] ++ interior P ++
      [.store (idx 0) (stepExpr P (.var "first") (.var "first") (.var "second")),
        .store (idx (P.n - 1)) (stepExpr P (.var "penult") (.var "last") (.var "last"))]

/-! ## The loop leaves the next state -/

section Proof

variable (P : Params) (u : List (BitVec 32))

/-- The array after the interior cells `1` to `k` have been replaced. -/
def midState (k : Nat) : List (BitVec 32) :=
  (List.range P.n).map fun j => if 1 ≤ j ∧ j ≤ k then cellNext P u j else cell u j

theorem length_midState (k : Nat) : (midState P u k).length = P.n := by simp [midState]

theorem map_range_cell (hu : u.length = P.n) : (List.range P.n).map (cell u) = u := by
  apply List.ext_getElem (by simp [hu])
  intro j h1 h2
  simp [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem midState_zero (hu : u.length = P.n) : midState P u 0 = u := by
  refine Eq.trans ?_ (map_range_cell P u hu)
  apply List.map_congr_left
  intro j _
  rw [if_neg (by omega)]

theorem toNat_ofNat_add {k j : Nat} (h : k + j < 2 ^ 32) :
    (BitVec.ofNat 32 k + BitVec.ofNat 32 j).toNat = k + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := j) (by omega),
    Nat.mod_eq_of_lt h]

theorem toNat_ofNat_lt {k : Nat} (h : k < 2 ^ 32) : (BitVec.ofNat 32 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Reading word `j` of the array after `k` interior cells. -/
theorem load_midState (k j : Nat) (x : BitVec 32) (hx : x.toNat = j) (hj : j < P.n) :
    Oob.trap.load (midState P u k) x =
      some (if 1 ≤ j ∧ j ≤ k then cellNext P u j else cell u j) := by
  rw [Oob.load_eq _ (by rw [length_midState, hx]; exact hj)]
  simp [midState, hx]

/-- Writing word `j` of an array of the form `(List.range n).map f`. -/
theorem set_map_range (f : Nat → BitVec 32) (j : Nat) (v : BitVec 32) :
    ((List.range P.n).map f).set j v = (List.range P.n).map fun i => if i = j then v else f i := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- An interior cell is the step of its two neighbours, for both boundary rules. -/
theorem cellNext_interior (k : Nat) (hk : k + 2 < P.n) :
    cellNext P u (k + 1) =
      (cell u k * wSide P + cell u (k + 1) * wCentre P + cell u (k + 2) * wSide P) >>> P.s := by
  have h1 : ¬ (k + 1 = 0 ∨ k + 1 + 1 = P.n) := by omega
  have h2 : ¬ (k + 1 + 1 = P.n) := by omega
  unfold cellNext stencil
  cases P.boundary <;> simp [h1, h2]

theorem stepExpr_eval (env : Ir.Env) (l c r : Ir.Expr) (vl vc vr : BitVec 32)
    (hl : l.eval env = some vl) (hc : c.eval env = some vc) (hr : r.eval env = some vr) :
    (stepExpr P l c r).eval env =
      some ((vl * wSide P + vc * wCentre P + vr * wSide P) >>> P.s) := by
  simp [stepExpr, Ir.Expr.eval, hl, hc, hr]

/-- One iteration of the loop replaces cell `k + 1` by its next value and moves the old value
of cell `k + 1` into `prev`. -/
theorem iter (E0 : Ir.Env) (k : Nat) (hk : k + 2 < P.n) (hn : P.n < 2 ^ 32) :
    Ir.iLoopIter Oob.trap "i" (interiorBody P) k (("prev", true, cell u k) :: E0, midState P u k) =
      some (("prev", true, cell u (k + 1)) :: E0, midState P u (k + 1)) := by
  have e1 : (BitVec.ofNat 32 k + 1).toNat = k + 1 := toNat_ofNat_add (j := 1) (by omega)
  have e2 : (BitVec.ofNat 32 k + 2).toNat = k + 2 := toNat_ofNat_add (j := 2) (by omega)
  have l1 := load_midState P u k (k + 1) _ e1 (by omega)
  have l2 := load_midState P u k (k + 2) _ e2 (by omega)
  rw [if_neg (by omega)] at l1 l2
  have hstep := stepExpr_eval P
    (("r", false, cell u (k + 2)) :: ("c", false, cell u (k + 1)) :: ("i", false, BitVec.ofNat 32 k) ::
      ("prev", true, cell u k) :: E0) (.var "prev") (.var "c") (.var "r") (cell u k) (cell u (k + 1))
    (cell u (k + 2)) (by simp [Ir.Expr.eval, Ir.Env.lookup]) (by simp [Ir.Expr.eval, Ir.Env.lookup])
    (by simp [Ir.Expr.eval, Ir.Env.lookup])
  rw [← cellNext_interior P u k hk] at hstep
  have hstore : Oob.trap.store (midState P u k) (BitVec.ofNat 32 k + 1) (cellNext P u (k + 1)) =
      some (midState P u (k + 1)) := by
    rw [Oob.store_eq _ (by rw [length_midState, e1]; omega), e1, midState, set_map_range,
      Option.some.injEq]
    apply List.map_congr_left
    intro j _
    by_cases hj : j = k + 1
    · subst hj; simp
    · rw [if_neg hj]
      by_cases hj' : 1 ≤ j ∧ j ≤ k
      · rw [if_pos hj', if_pos (by omega)]
      · rw [if_neg hj', if_neg (by omega)]
  simp only [Ir.iLoopIter, interiorBody, Ir.execIStmts, Ir.IStmt.exec, Ir.Expr.eval, Ir.Env.lookup,
    Option.map_some', Option.bind_eq_bind, Option.some_bind, Option.pure_def, if_true,
    show ("prev" = "i") = False by decide, show ("c" = "i") = False by decide,
    show ("r" = "i") = False by decide, if_false, l1, l2, hstep, hstore]
  simp [Ir.Stmt.exec, Ir.Env.lookup, Ir.Env.set, Ir.Expr.eval, dropScope]
  rw [show E0.length + 3 - E0.length = 3 by omega]
  rfl

/-- `k` iterations replace the interior cells `1` to `k`. -/
theorem loop_run (E0 : Ir.Env) (hn : P.n < 2 ^ 32) :
    ∀ k, k + 2 ≤ P.n → forRange (Ir.iLoopIter Oob.trap "i" (interiorBody P)) k
      (("prev", true, cell u 0) :: E0, midState P u 0) =
      some (("prev", true, cell u k) :: E0, midState P u k)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [forRange_succ, loop_run E0 hn k (by omega), Option.some_bind, iter P u E0 k (by omega) hn]

/-- With held ends, the array after all interior cells is the next state. -/
theorem midState_held (hb : P.boundary = .held) : midState P u (P.n - 2) = next P u := by
  unfold midState next
  apply List.map_congr_left
  intro j hj
  have hj := List.mem_range.mp hj
  split
  · rfl
  · have hs : stencil P j = none := by
      unfold stencil
      rw [hb]
      simp only
      rw [if_pos (by omega)]
    unfold cellNext
    rw [hs]

theorem cellNext_first (hb : P.boundary = .reflecting) (h1 : 1 ≤ P.n) :
    cellNext P u 0 =
      (cell u 0 * wSide P + cell u 0 * wCentre P + cell u (min 1 (P.n - 1)) * wSide P) >>> P.s := by
  have hm : (if 0 + 1 = P.n then 0 else 0 + 1) = min 1 (P.n - 1) := by split <;> omega
  unfold cellNext stencil
  rw [hb]
  simp only [if_true]
  rw [hm]

theorem cellNext_last (hb : P.boundary = .reflecting) (h1 : 1 ≤ P.n) :
    cellNext P u (P.n - 1) =
      (cell u (P.n - 2) * wSide P + cell u (P.n - 1) * wCentre P + cell u (P.n - 1) * wSide P) >>>
        P.s := by
  have hl : (if P.n - 1 = 0 then 0 else P.n - 1 - 1) = P.n - 2 := by split <;> omega
  have hr : (if P.n - 1 + 1 = P.n then P.n - 1 else P.n - 1 + 1) = P.n - 1 := by
    rw [if_pos (by omega)]
  unfold cellNext stencil
  rw [hb]
  simp only
  rw [hl, hr]

/-- With reflecting ends, the array after all interior cells and the two end cells is the next
state. -/
theorem final_reflecting (h1 : 1 ≤ P.n) :
    ((midState P u (P.n - 2)).set 0 (cellNext P u 0)).set (P.n - 1) (cellNext P u (P.n - 1)) =
      next P u := by
  rw [midState, set_map_range, set_map_range, next]
  apply List.map_congr_left
  intro j hj
  have hj := List.mem_range.mp hj
  by_cases h : j = P.n - 1
  · rw [if_pos h, h]
  · rw [if_neg h]
    by_cases h0 : j = 0
    · rw [if_pos h0, h0]
    · rw [if_neg h0, if_pos (by omega)]

/-- The loads before the loop, by constant indices of the unchanged array. -/
theorem load_first (j : Nat) (hj : j < P.n) (hn : P.n < 2 ^ 32) :
    Oob.trap.load (midState P u 0) (BitVec.ofNat 32 j) = some (cell u j) := by
  rw [load_midState P u 0 j _ (toNat_ofNat_lt (by omega)) hj, if_neg (by omega)]

theorem exec_interior (E : Ir.Env) (hE : E.lookup "first" = some (false, cell u 0))
    (hn : P.n < 2 ^ 32) :
    Ir.execIStmts Oob.trap (E, midState P u 0) (interior P) =
      some ((if 3 ≤ P.n then [("prev", true, cell u (P.n - 2))] else []) ++ E,
        midState P u (P.n - 2)) := by
  unfold interior
  split
  · next h3 =>
    simp only [Ir.execIStmts, Ir.IStmt.exec_loop]
    simp only [Ir.IStmt.exec, Ir.Stmt.exec, Ir.Expr.eval, hE, Option.map_some', Option.map_some,
      Option.bind_eq_bind, Option.some_bind, Option.pure_def, loop_run P u _ hn (P.n - 2) (by omega)]
    rfl
  · next h3 =>
    rw [show P.n - 2 = 0 by omega]
    rfl

/-- With reflecting ends, the two writes of the end cells, after the loop. -/
theorem exec_ends (hb : P.boundary = .reflecting) (h1 : 1 ≤ P.n) (hn : P.n < 2 ^ 32) (Ex : Ir.Env)
    (hf : Ex.lookup "first" = some (false, cell u 0))
    (hs : Ex.lookup "second" = some (false, cell u (min 1 (P.n - 1))))
    (hp : Ex.lookup "penult" = some (false, cell u (P.n - 2)))
    (hl : Ex.lookup "last" = some (false, cell u (P.n - 1))) :
    Ir.execIStmts Oob.trap (Ex, midState P u (P.n - 2))
      [.store (idx 0) (stepExpr P (.var "first") (.var "first") (.var "second")),
        .store (idx (P.n - 1)) (stepExpr P (.var "penult") (.var "last") (.var "last"))] =
      some (Ex, next P u) := by
  have i0 : (BitVec.ofNat 32 0).toNat = 0 := toNat_ofNat_lt (by omega)
  have il : (BitVec.ofNat 32 (P.n - 1)).toNat = P.n - 1 := toNat_ofNat_lt (by omega)
  have v0 := stepExpr_eval P Ex (.var "first") (.var "first") (.var "second") (cell u 0) (cell u 0)
    (cell u (min 1 (P.n - 1)))
    (by simp [Ir.Expr.eval, hf]) (by simp [Ir.Expr.eval, hf]) (by simp [Ir.Expr.eval, hs])
  rw [← cellNext_first P u hb h1] at v0
  have v1 := stepExpr_eval P Ex (.var "penult") (.var "last") (.var "last") (cell u (P.n - 2))
    (cell u (P.n - 1)) (cell u (P.n - 1))
    (by simp [Ir.Expr.eval, hp]) (by simp [Ir.Expr.eval, hl]) (by simp [Ir.Expr.eval, hl])
  rw [← cellNext_last P u hb h1] at v1
  have s0 : Oob.trap.store (midState P u (P.n - 2)) (BitVec.ofNat 32 0) (cellNext P u 0) =
      some ((midState P u (P.n - 2)).set 0 (cellNext P u 0)) := by
    rw [Oob.store_eq _ (by rw [length_midState, i0]; omega), i0]
  have s1 : Oob.trap.store ((midState P u (P.n - 2)).set 0 (cellNext P u 0)) (BitVec.ofNat 32 (P.n - 1))
      (cellNext P u (P.n - 1)) =
      some (((midState P u (P.n - 2)).set 0 (cellNext P u 0)).set (P.n - 1) (cellNext P u (P.n - 1))) := by
    rw [Oob.store_eq _ (by rw [List.length_set, length_midState, il]; omega), il]
  simp only [Ir.execIStmts, Ir.IStmt.exec, idx, Ir.Expr.eval, v0, v1, s0, s1, Option.bind_eq_bind,
    Option.some_bind, Option.pure_def, final_reflecting P u h1]

theorem loopProgram_exec (h1 : 1 ≤ P.n) (hn : P.n < 2 ^ 32) :
    (Ir.execIStmts Oob.trap ([], midState P u 0) (loopProgram P).body).map (·.2) =
      some (next P u) := by
  cases hb : P.boundary with
  | held =>
    simp only [loopProgram, hb]
    by_cases h3 : 3 ≤ P.n
    · rw [if_pos h3]
      simp only [Ir.execIStmts]
      simp only [Ir.IStmt.exec, idx, Ir.Expr.eval, load_first P u 0 (by omega) hn,
        Option.bind_eq_bind, Option.some_bind, Option.pure_def]
      rw [exec_interior P u _ (by simp [Ir.Env.lookup]) hn]
      simp only [Option.map_some', midState_held P u hb]
    · rw [if_neg h3]
      have i0 : (BitVec.ofNat 32 0).toNat = 0 := toNat_ofNat_lt (by omega)
      have hlen : 0 < (midState P u 0).length := by rw [length_midState]; omega
      have hget : (midState P u 0)[0] = cell u 0 := by simp [midState]
      have hs : Oob.trap.store (midState P u 0) (BitVec.ofNat 32 0) (cell u 0) = some (midState P u 0) := by
        rw [Oob.store_eq _ (by rw [i0]; exact hlen), i0, ← hget, List.set_getElem_self]
      have : midState P u 0 = midState P u (P.n - 2) := by rw [show P.n - 2 = 0 by omega]
      simp only [Ir.execIStmts, Ir.IStmt.exec, idx, Ir.Expr.eval, load_first P u 0 (by omega) hn,
        Ir.Env.lookup, if_true, Option.map_some', Option.bind_eq_bind, Option.some_bind,
        Option.pure_def, hs]
      rw [this, midState_held P u hb]
  | reflecting =>
    have hloads : Ir.execIStmts Oob.trap ([], midState P u 0)
        [.load "first" (idx 0), .load "second" (idx (min 1 (P.n - 1))),
          .load "penult" (idx (P.n - 2)), .load "last" (idx (P.n - 1))] =
        some ([("last", false, cell u (P.n - 1)), ("penult", false, cell u (P.n - 2)),
          ("second", false, cell u (min 1 (P.n - 1))), ("first", false, cell u 0)], midState P u 0) := by
      simp only [Ir.execIStmts, Ir.IStmt.exec, idx, Ir.Expr.eval, load_first P u 0 (by omega) hn,
        load_first P u (min 1 (P.n - 1)) (by omega) hn, load_first P u (P.n - 2) (by omega) hn,
        load_first P u (P.n - 1) (by omega) hn, Option.bind_eq_bind, Option.some_bind,
        Option.pure_def]
    simp only [loopProgram, hb, Ir.execIStmts_append]
    rw [hloads, Option.some_bind, exec_interior P u _ (by simp [Ir.Env.lookup]) hn, Option.some_bind]
    split
    · rw [exec_ends P u hb h1 hn _ (by simp [Ir.Env.lookup]) (by simp [Ir.Env.lookup])
        (by simp [Ir.Env.lookup]) (by simp [Ir.Env.lookup])]
      rfl
    · rw [exec_ends P u hb h1 hn _ (by simp [Ir.Env.lookup]) (by simp [Ir.Env.lookup])
        (by simp [Ir.Env.lookup]) (by simp [Ir.Env.lookup])]
      rfl

/-- The loop program leaves the next state in every array of `n` cells. -/
theorem loopProgram_run (h1 : 1 ≤ P.n) (hn : P.n < 2 ^ 32) (hu : u.length = P.n) :
    (loopProgram P).run u = some (next P u) := by
  have key := loopProgram_exec P u h1 hn
  rw [midState_zero P u hu] at key
  simp only [Ir.IndexedProgram.run, Ir.IndexedProgram.runWith, if_pos (show u.length = (loopProgram P).len from hu)]
  exact key

/-- The loop program and the unrolled program `program P` agree on every list of words: both
give the next state on a state of `n` cells, and neither gives a value on a list of another
length. -/
theorem loopProgram_eq_program (h1 : 1 ≤ P.n) (hn : P.n ≤ maxCells) (u : List (BitVec 32)) :
    (loopProgram P).run u = (program P).eval u := by
  by_cases hu : u.length = P.n
  · rw [loopProgram_run P u h1 (Nat.lt_of_le_of_lt hn (by decide)) hu, program_eval P hn u hu]
  · have h1 : (loopProgram P).run u = none := by
      simp only [Ir.IndexedProgram.run, Ir.IndexedProgram.runWith,
        if_neg (show ¬ u.length = (loopProgram P).len from hu)]
    have h2 : (program P).eval u = none := by
      simp only [Ir.ArrayProgram.eval]
      rw [if_neg]
      intro h
      apply hu
      simpa [program] using h.2
    rw [h1, h2]

end Proof

end HeatGrid
