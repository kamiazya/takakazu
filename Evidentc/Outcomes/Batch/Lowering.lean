import Evidentc.Outcomes.Batch.Layout
import Evidentc.Ir.IndexedLower

/-!
# The lowered batch leaves the observation and the aggregates

Proofs about `Evidentc.Outcomes.Batch.Layout.program`, for every `N` with `4N + 2 < 2^32` (also `N = 0`)
and every array of `4N + 2` words (the preregistration of batch-failures at a066544, addendum B).

* `run_loops`: the loop over the elements followed by an aggregation loop over `c ≤ N` elements,
  in either order, whose update of the word `4N` computes a step function (`UpdEval`), leaves
  the operand words, the status and value words of the reference, and in the words `4N` and
  `4N + 1` the folds of the step and of the minimum over the elements it visits (`resultOf`).
  `run_program` is its instance for `program`; the controls of `Evidentc.Outcomes.Batch.LoweringControls`
  are other instances.
* `run_batch`: the program leaves `expected`, whose cells are the reference (`readCells_expected`),
  whose word `4N` is `failureSet names` of the reference and whose word `4N + 1` is
  `minSentinel N` of it. `run_observe`, `run_mask_bit` and `run_sentinel_decode` state these of
  the words the program leaves, through `observe_run`, `failureSet_bit` and
  `minSentinel_decode` of the first phase.
* `run_batchReverse`: the program whose second loop visits the elements in reverse order leaves
  the same words (`foldl_perm` with the laws of `or` and `min`).
* `rust_run`, `wgsl_run`, `lowered_batch`: whenever the checked lowerings of evidentc succeed,
  the Rust and WGSL functions of the program, in either order, leave `expected`
  (`toRust?_run`, `toWgsl?_run`); `lowerings_ok` decides that they succeed for `N = 8`.
-/

namespace Evidentc.Outcomes.Batch.Layout

open Evidentc Evidentc.Outcomes Evidentc.Outcomes.Batch

section Proof

variable (N : Nat) (lim : BitVec 32) (s : List (BitVec 32))

/-! ## The words of the elements -/

/-- The status word of element `i`. -/
def stW (i : Nat) : BitVec 32 := statusOf (elem lim (cell s i, cell s (N + i)))

/-- The value word of element `i`. -/
def valW (i : Nat) : BitVec 32 := valueOf (elem lim (cell s i, cell s (N + i)))

/-- The array after the first loop has written the elements `0` to `k - 1`. -/
def w1 (k : Nat) : List (BitVec 32) :=
  (List.range (4 * N + 2)).map fun j =>
    if 2 * N ≤ j ∧ j < 2 * N + k then stW N lim s (j - 2 * N)
    else if 3 * N ≤ j ∧ j < 3 * N + k then valW N lim s (j - 3 * N)
    else cell s j

theorem length_w1 (k : Nat) : (w1 N lim s k).length = 4 * N + 2 := by simp [w1]

theorem map_range_cell (hs : s.length = 4 * N + 2) : (List.range (4 * N + 2)).map (cell s) = s := by
  apply List.ext_getElem (by simp [hs])
  intro j _ h2
  simp [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem w1_zero (hs : s.length = 4 * N + 2) : w1 N lim s 0 = s := by
  refine Eq.trans ?_ (map_range_cell N s hs)
  apply List.map_congr_left
  intro j _
  rw [if_neg (by omega), if_neg (by omega)]

theorem toNat_ofNat_lt {k : Nat} (h : k < 2 ^ 32) : (BitVec.ofNat 32 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem toNat_ofNat_add {k j : Nat} (h : k + j < 2 ^ 32) :
    (BitVec.ofNat 32 k + BitVec.ofNat 32 j).toNat = k + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := j) (by omega),
    Nat.mod_eq_of_lt h]

/-- Writing word `j` of an array of the form `(List.range n).map f`. -/
theorem set_map_range (n : Nat) (f : Nat → BitVec 32) (j : Nat) (v : BitVec 32) :
    ((List.range n).map f).set j v = (List.range n).map fun i => if i = j then v else f i := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem load_map_range (n : Nat) (f : Nat → BitVec 32) (x : BitVec 32) (hx : x.toNat < n) :
    Oob.trap.load ((List.range n).map f) x = some (f x.toNat) := by
  rw [Oob.load_eq _ (by simpa using hx)]
  simp

theorem store_map_range (n : Nat) (f : Nat → BitVec 32) (x v : BitVec 32) (hx : x.toNat < n) :
    Oob.trap.store ((List.range n).map f) x v =
      some ((List.range n).map fun i => if i = x.toNat then v else f i) := by
  rw [Oob.store_eq _ (by simpa using hx), set_map_range]

/-- The status word that `statusExpr` computes is the status of the reference. -/
theorem statusOf_elem (a b : BitVec 32) :
    statusOf (elem lim (a, b)) =
      if (a + b).ult a then BitVec.ofNat 32 1
      else if lim.ult (a + b) then BitVec.ofNat 32 2 else BitVec.ofNat 32 0 := by
  unfold elem
  split
  · rfl
  · split <;> rfl

theorem valueOf_elem (a b : BitVec 32) :
    valueOf (elem lim (a, b)) =
      if (a + b).ult a then a + b else if lim.ult (a + b) then a + b - lim else a + b := by
  unfold elem
  split
  · rfl
  · split <;> rfl

theorem statusExpr_eval (env : Ir.Env) (a b : BitVec 32) (mu : Bool)
    (hs : env.lookup "s" = some (mu, a + b)) (ha : env.lookup "a" = some (false, a)) :
    (statusExpr lim).eval env = some (statusOf (elem lim (a, b))) := by
  rw [statusOf_elem]
  simp only [statusExpr, Ir.Expr.eval, hs, ha, lit, Ir.CmpOp.apply, Option.map_some,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rfl

theorem valueExpr_eval (env : Ir.Env) (a b : BitVec 32) (mu : Bool)
    (hs : env.lookup "s" = some (mu, a + b)) (ha : env.lookup "a" = some (false, a)) :
    (valueExpr lim).eval env = some (valueOf (elem lim (a, b))) := by
  rw [valueOf_elem]
  simp only [valueExpr, Ir.Expr.eval, hs, ha, Option.map_some,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Ir.CmpOp.apply]
  rfl

/-- One iteration of the first loop writes the status and value words of element `k`. -/
theorem iter1 (k : Nat) (hk : k < N) (hn : 4 * N + 2 < 2 ^ 32) :
    Ir.iLoopIter Oob.trap "i" (elemBody N lim) k ([], w1 N lim s k) =
      some ([], w1 N lim s (k + 1)) := by
  have hk0 : (BitVec.ofNat 32 k).toNat = k := toNat_ofNat_lt (by omega)
  have hk1 : (BitVec.ofNat 32 k + BitVec.ofNat 32 N).toNat = k + N := toNat_ofNat_add (by omega)
  have hk2 : (BitVec.ofNat 32 k + BitVec.ofNat 32 (2 * N)).toNat = k + 2 * N :=
    toNat_ofNat_add (by omega)
  have hk3 : (BitVec.ofNat 32 k + BitVec.ofNat 32 (3 * N)).toNat = k + 3 * N :=
    toNat_ofNat_add (by omega)
  have la : Oob.trap.load (w1 N lim s k) (BitVec.ofNat 32 k) = some (cell s k) := by
    rw [w1, load_map_range _ _ _ (by omega), hk0, if_neg (by omega), if_neg (by omega)]
  have lb : Oob.trap.load (w1 N lim s k) (BitVec.ofNat 32 k + BitVec.ofNat 32 N) =
      some (cell s (N + k)) := by
    rw [w1, load_map_range _ _ _ (by omega), hk1, if_neg (by omega), if_neg (by omega),
      Nat.add_comm]
  have sst : ∀ v : BitVec 32, Oob.trap.store (w1 N lim s k) (BitVec.ofNat 32 k + BitVec.ofNat 32 (2 * N)) v =
      some ((List.range (4 * N + 2)).map fun j => if j = k + 2 * N then v else
        if 2 * N ≤ j ∧ j < 2 * N + k then stW N lim s (j - 2 * N)
        else if 3 * N ≤ j ∧ j < 3 * N + k then valW N lim s (j - 3 * N) else cell s j) := by
    intro v
    rw [w1, store_map_range _ _ _ _ (by omega), hk2]
  have ssv : ∀ v w : BitVec 32, Oob.trap.store ((List.range (4 * N + 2)).map fun j =>
        if j = k + 2 * N then w else
        if 2 * N ≤ j ∧ j < 2 * N + k then stW N lim s (j - 2 * N)
        else if 3 * N ≤ j ∧ j < 3 * N + k then valW N lim s (j - 3 * N) else cell s j)
      (BitVec.ofNat 32 k + BitVec.ofNat 32 (3 * N)) v =
      some ((List.range (4 * N + 2)).map fun j => if j = k + 3 * N then v else
        if j = k + 2 * N then w else
        if 2 * N ≤ j ∧ j < 2 * N + k then stW N lim s (j - 2 * N)
        else if 3 * N ≤ j ∧ j < 3 * N + k then valW N lim s (j - 3 * N) else cell s j) := by
    intro v w
    rw [store_map_range _ _ _ _ (by omega), hk3]
  have hsv := statusExpr_eval lim
    [("s", true, cell s k + cell s (N + k)), ("b", false, cell s (N + k)), ("a", false, cell s k),
      ("i", false, BitVec.ofNat 32 k)] (cell s k) (cell s (N + k)) true (by rfl) (by rfl)
  have hvv := valueExpr_eval lim
    [("s", true, cell s k + cell s (N + k)), ("b", false, cell s (N + k)), ("a", false, cell s k),
      ("i", false, BitVec.ofNat 32 k)] (cell s k) (cell s (N + k)) true (by rfl) (by rfl)
  simp only [Ir.iLoopIter, elemBody, Ir.execIStmts, Ir.IStmt.exec, Ir.Stmt.exec, hsv, hvv,
    Ir.Expr.eval, Ir.Env.lookup, lit, Option.map_some, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, if_true, Ir.CmpOp.apply,
    show ("a" = "i") = False by decide, show ("b" = "i") = False by decide,
    show ("s" = "i") = False by decide, show ("a" = "s") = False by decide,
    show ("b" = "s") = False by decide, show ("b" = "a") = False by decide,
    show ("s" = "a") = False by decide, show ("a" = "b") = False by decide,
    show ("s" = "b") = False by decide, if_false, la, lb, sst, ssv, Option.map_some]
  simp only [dropScope, List.length_cons, List.length_nil, Nat.sub_zero, List.drop_succ_cons,
    List.drop_zero, List.drop_nil, w1, Option.some.injEq, Prod.mk.injEq, true_and]
  apply List.map_congr_left
  intro j _
  by_cases h3 : j = k + 3 * N
  · subst h3
    rw [if_pos rfl, if_neg (show ¬ (2 * N ≤ k + 3 * N ∧ k + 3 * N < 2 * N + (k + 1)) by omega),
      if_pos (show 3 * N ≤ k + 3 * N ∧ k + 3 * N < 3 * N + (k + 1) by omega),
      show k + 3 * N - 3 * N = k by omega, valW]
  · rw [if_neg h3]
    by_cases h2 : j = k + 2 * N
    · subst h2
      rw [if_pos rfl, if_pos (show 2 * N ≤ k + 2 * N ∧ k + 2 * N < 2 * N + (k + 1) by omega),
        show k + 2 * N - 2 * N = k by omega, stW]
    · rw [if_neg h2]
      by_cases hs : 2 * N ≤ j ∧ j < 2 * N + k
      · rw [if_pos hs, if_pos (show 2 * N ≤ j ∧ j < 2 * N + (k + 1) by omega)]
      · rw [if_neg hs, if_neg (show ¬ (2 * N ≤ j ∧ j < 2 * N + (k + 1)) by omega)]
        by_cases hv : 3 * N ≤ j ∧ j < 3 * N + k
        · rw [if_pos hv, if_pos (show 3 * N ≤ j ∧ j < 3 * N + (k + 1) by omega)]
        · rw [if_neg hv, if_neg (show ¬ (3 * N ≤ j ∧ j < 3 * N + (k + 1)) by omega)]

/-- The first loop writes the status and value words of every element. -/
theorem loop1 (hn : 4 * N + 2 < 2 ^ 32) :
    ∀ k, k ≤ N → forRange (Ir.iLoopIter Oob.trap "i" (elemBody N lim)) k ([], w1 N lim s 0) =
      some ([], w1 N lim s k)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [forRange_succ, loop1 hn k (by omega), Option.bind_some, iter1 N lim s k (by omega) hn]

/-! ## The aggregation loop -/

/-- The element that the aggregation loop visits at iteration `j`. -/
def visit : Order → Nat → Nat
  | .forward, j => j
  | .reverse, j => N - 1 - j

/-- The bit of a status word, as `bitExpr` computes it. -/
def bitOf (st : BitVec 32) : BitVec 32 :=
  if (st == BitVec.ofNat 32 1) = true then BitVec.ofNat 32 1
  else if (st == BitVec.ofNat 32 2) = true then BitVec.ofNat 32 2 else BitVec.ofNat 32 0

/-- One step of the union of the word `4N`, as `unionExpr` computes it. -/
def unionStep (acc st : BitVec 32) : BitVec 32 := acc ||| bitOf st

/-- The update `upd` of the aggregation loop computes `step`: in an environment where `mask`
holds `acc` and `st` holds `st`, it evaluates to `step acc st`. -/
def UpdEval (upd : Ir.Expr) (step : BitVec 32 → BitVec 32 → BitVec 32) : Prop :=
  ∀ (env : Ir.Env) (acc st : BitVec 32) (mu : Bool), env.lookup "mask" = some (mu, acc) →
    env.lookup "st" = some (false, st) → upd.eval env = some (step acc st)

/-- One step of the minimum failing index, on a status word and an index, as the loop
computes it. -/
def minStep (m : BitVec 32) (p : BitVec 32 × BitVec 32) : BitVec 32 :=
  if (p.1 == BitVec.ofNat 32 0) = true then m else if p.2.ult m = true then p.2 else m

/-- The aggregate after `c` iterations of the aggregation loop in the order `o` with the step
`step`. -/
def aggFold (o : Order) (step : BitVec 32 → BitVec 32 → BitVec 32) (c : Nat) : BitVec 32 :=
  ((List.range c).map fun j => stW N lim s (visit N o j)).foldl step (BitVec.ofNat 32 0)

/-- The minimum after `c` iterations of the aggregation loop in the order `o`, from `m0`. -/
def minFold (o : Order) (m0 c : Nat) : BitVec 32 :=
  ((List.range c).map fun j => (stW N lim s (visit N o j), BitVec.ofNat 32 (visit N o j))).foldl
    minStep (BitVec.ofNat 32 m0)

theorem kExpr_eval (o : Order) (env : Ir.Env) (c : Nat) (hc : c < N) (hn : N < 2 ^ 32)
    (hj : env.lookup "j" = some (false, BitVec.ofNat 32 c)) :
    (kExpr N o).eval env = some (BitVec.ofNat 32 (visit N o c)) := by
  cases o with
  | forward => simp [kExpr, Ir.Expr.eval, hj, visit]
  | reverse =>
    have he : ~~~(BitVec.ofNat 32 c) + BitVec.ofNat 32 N = BitVec.ofNat 32 (N - 1 - c) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_not, toNat_ofNat_lt (by omega), toNat_ofNat_lt hn,
        toNat_ofNat_lt (by omega)]
      rw [show 2 ^ 32 - 1 - c + N = (N - 1 - c) + 2 ^ 32 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hl : (BitVec.ofNat 32 (N - 1 - c)).ult (BitVec.ofNat 32 N) = true := by
      simp only [BitVec.ult, toNat_ofNat_lt (show N - 1 - c < 2 ^ 32 by omega), toNat_ofNat_lt hn]
      exact decide_eq_true (by omega)
    simp only [kExpr, Ir.Expr.eval, hj, lit, Option.map_some, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, he, Ir.CmpOp.apply, hl, if_true, visit]

theorem bitExpr_eval (env : Ir.Env) (st : BitVec 32) (h : env.lookup "st" = some (false, st)) :
    bitExpr.eval env = some (bitOf st) := by
  simp only [bitExpr, Ir.Expr.eval, h, lit, Option.map_some, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Ir.CmpOp.apply, bitOf]
  rfl

theorem unionExpr_eval : UpdEval unionExpr unionStep := by
  intro env acc st mu hm h
  simp only [unionExpr, Ir.Expr.eval, hm, bitExpr_eval env st h, Option.map_some,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, unionStep]

/-- One iteration of the aggregation loop folds the status of the element it visits. -/
theorem iter2 (o : Order) (upd : Ir.Expr) (step : BitVec 32 → BitVec 32 → BitVec 32)
    (hupd : UpdEval upd step) (m0 c : Nat) (hc : c < N) (hn : 4 * N + 2 < 2 ^ 32) :
    Ir.iLoopIter Oob.trap "j" (aggBody N o upd) c
      ([("m", true, minFold N lim s o m0 c), ("mask", true, aggFold N lim s o step c)], w1 N lim s N) =
      some ([("m", true, minFold N lim s o m0 (c + 1)), ("mask", true, aggFold N lim s o step (c + 1))],
        w1 N lim s N) := by
  have hvk : visit N o c < N := by cases o <;> simp [visit] <;> omega
  have hk := kExpr_eval N o
    [("j", false, BitVec.ofNat 32 c), ("m", true, minFold N lim s o m0 c),
      ("mask", true, aggFold N lim s o step c)] c hc (by omega) (by rfl)
  have hidx : (BitVec.ofNat 32 (visit N o c) + BitVec.ofNat 32 (2 * N)).toNat =
      visit N o c + 2 * N := toNat_ofNat_add (by omega)
  have hld : Oob.trap.load (w1 N lim s N)
      (BitVec.ofNat 32 (visit N o c) + BitVec.ofNat 32 (2 * N)) =
      some (stW N lim s (visit N o c)) := by
    rw [w1, load_map_range _ _ _ (by omega), hidx, if_pos (by omega),
      show visit N o c + 2 * N - 2 * N = visit N o c by omega]
  have ha := hupd
    [("st", false, stW N lim s (visit N o c)), ("k", true, BitVec.ofNat 32 (visit N o c)),
      ("j", false, BitVec.ofNat 32 c), ("m", true, minFold N lim s o m0 c),
      ("mask", true, aggFold N lim s o step c)] (aggFold N lim s o step c) (stW N lim s (visit N o c)) true
    (by rfl) (by rfl)
  have hagg : aggFold N lim s o step (c + 1) = step (aggFold N lim s o step c) (stW N lim s (visit N o c)) := by
    simp only [aggFold, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil]
  have hmin : minFold N lim s o m0 (c + 1) = minStep (minFold N lim s o m0 c)
      (stW N lim s (visit N o c), BitVec.ofNat 32 (visit N o c)) := by
    simp only [minFold, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil]
  simp only [Ir.iLoopIter, aggBody, Ir.execIStmts, Ir.IStmt.exec, Ir.Stmt.exec, hk, hld, ha,
    Ir.Expr.eval, Ir.Env.lookup, Ir.Env.set, lit, Option.map_some, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, if_true, if_false, Ir.CmpOp.apply,
    show ("k" = "st") = False by decide, show ("j" = "st") = False by decide,
    show ("k" = "mask") = False by decide, show ("j" = "mask") = False by decide,
    show ("st" = "mask") = False by decide, show ("m" = "mask") = False by decide,
    show ("k" = "m") = False by decide, show ("j" = "m") = False by decide,
    show ("st" = "m") = False by decide, show ("j" = "k") = False by decide,
    show ("st" = "k") = False by decide, show ("m" = "k") = False by decide,
    show ("mask" = "k") = False by decide, show ("m" = "st") = False by decide,
    show ("mask" = "st") = False by decide, show ("mask" = "m") = False by decide,
    show ("k" = "j") = False by decide, show ("st" = "j") = False by decide,
    show ("m" = "j") = False by decide, show ("mask" = "j") = False by decide,
    Option.map_some]
  simp only [dropScope, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
    hagg, hmin, minStep]
  rfl

/-- The aggregation loop folds the status of every element it visits. -/
theorem loop2 (o : Order) (upd : Ir.Expr) (step : BitVec 32 → BitVec 32 → BitVec 32)
    (hupd : UpdEval upd step) (m0 : Nat) (hn : 4 * N + 2 < 2 ^ 32) :
    ∀ c, c ≤ N → forRange (Ir.iLoopIter Oob.trap "j" (aggBody N o upd)) c
      ([("m", true, minFold N lim s o m0 0), ("mask", true, aggFold N lim s o step 0)], w1 N lim s N) =
      some ([("m", true, minFold N lim s o m0 c), ("mask", true, aggFold N lim s o step c)], w1 N lim s N)
  | 0, _ => rfl
  | c + 1, hc => by
    rw [forRange_succ, loop2 o upd step hupd m0 hn c (by omega), Option.bind_some,
      iter2 N lim s o upd step hupd m0 c (by omega) hn]

/-! ## The program -/

/-- The words that the two loops leave when the aggregation loop visits `c` elements in the
order `o`, folds them with `step` and starts the minimum at `m0`. -/
def resultOf (o : Order) (step : BitVec 32 → BitVec 32 → BitVec 32) (m0 c : Nat) : List (BitVec 32) :=
  ((w1 N lim s N).set (4 * N) (aggFold N lim s o step c)).set (4 * N + 1) (minFold N lim s o m0 c)

/-- The two loops leave `resultOf` in every array of `4N + 2` words, for every update of the
aggregate that computes a step, every count `c ≤ N` and every start `m0` of the minimum. -/
theorem run_loops (o : Order) (upd : Ir.Expr) (step : BitVec 32 → BitVec 32 → BitVec 32)
    (hupd : UpdEval upd step) (m0 c : Nat) (hc : c ≤ N) (hn : 4 * N + 2 < 2 ^ 32)
    (hs : s.length = 4 * N + 2) :
    ({ len := 4 * N + 2
       body :=
        [.loop "i" N (elemBody N lim),
         .stmt (.decl "mask" (lit 0)),
         .stmt (.decl "m" (lit m0)),
         .loop "j" c (aggBody N o upd),
         .store (lit (4 * N)) (.var "mask"),
         .store (lit (4 * N + 1)) (.var "m")] } : Ir.IndexedProgram).run s =
      some (resultOf N lim s o step m0 c) := by
  have i4 : (BitVec.ofNat 32 (4 * N)).toNat = 4 * N := toNat_ofNat_lt (by omega)
  have i5 : (BitVec.ofNat 32 (4 * N + 1)).toNat = 4 * N + 1 := toNat_ofNat_lt (by omega)
  have l1 := loop1 N lim s hn N (Nat.le_refl N)
  rw [w1_zero N lim s hs] at l1
  have l2 := loop2 N lim s o upd step hupd m0 hn c hc
  have e0 : minFold N lim s o m0 0 = BitVec.ofNat 32 m0 := rfl
  have a0 : aggFold N lim s o step 0 = BitVec.ofNat 32 0 := rfl
  rw [e0, a0] at l2
  have s4 : Oob.trap.store (w1 N lim s N) (BitVec.ofNat 32 (4 * N)) (aggFold N lim s o step c) =
      some ((w1 N lim s N).set (4 * N) (aggFold N lim s o step c)) := by
    rw [Oob.store_eq _ (by rw [length_w1, i4]; omega), i4]
  have s5 : Oob.trap.store ((w1 N lim s N).set (4 * N) (aggFold N lim s o step c))
      (BitVec.ofNat 32 (4 * N + 1)) (minFold N lim s o m0 c) = some (resultOf N lim s o step m0 c) := by
    rw [Oob.store_eq _ (by rw [List.length_set, length_w1, i5]; omega), i5]; rfl
  simp only [Ir.IndexedProgram.run, Ir.IndexedProgram.runWith, if_pos hs]
  simp only [Ir.execIStmts, Ir.IStmt.exec_loop, l1, Option.bind_eq_bind, Option.bind_some]
  simp only [Ir.IStmt.exec, Ir.Stmt.exec, Ir.Expr.eval, lit, Option.map_some, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]
  rw [l2]
  simp only [Option.bind_some, Ir.execIStmts, Ir.IStmt.exec, Ir.Expr.eval, Ir.Env.lookup, lit,
    Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, if_true, if_false,
    show ("m" = "mask") = False by decide, s4, s5, Option.map_some]

/-- The program leaves `resultOf` with the union, the sentinel `N` and every element. -/
theorem run_program (o : Order) (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) :
    (program N lim o).run s = some (resultOf N lim s o unionStep N N) :=
  run_loops N lim s o unionExpr unionStep unionExpr_eval N N (Nat.le_refl N) hn hs

/-! ## The words of the batch program are those of the reference -/

theorem getD_reference (j : Nat) (hj : j < N) :
    (reference (elem lim) (pairs N s)).getD j (.ok 0) = elem lim (cell s j, cell s (N + j)) := by
  simp [reference, pairs, List.getD_eq_getElem?_getD, hj]

theorem bitOf_statusOf (p : BitVec 32 × BitVec 32) :
    bitOf (statusOf (elem lim p)) = idBit (w := 32) names (elem lim p) := by
  unfold elem
  split
  · rfl
  · split <;> rfl

theorem statusOf_beq_zero (p : BitVec 32 × BitVec 32) :
    (statusOf (elem lim p) == BitVec.ofNat 32 0) = !isErr (elem lim p) := by
  unfold elem
  split
  · rfl
  · split <;> rfl

/-- `j ↦ f (N - 1 - j)` over `0 .. N` is the reverse of `f` over `0 .. N`. -/
theorem map_range_reverse {β : Type} (f : Nat → β) :
    (List.range N).map (fun j => f (N - 1 - j)) = ((List.range N).map f).reverse := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem_reverse]

theorem aggFold_union (o : Order) (c : Nat) :
    aggFold N lim s o unionStep c =
      ((List.range c).map fun j => bitOf (stW N lim s (visit N o j))).foldl unionOp 0#32 := by
  rw [aggFold]
  simp only [List.foldl_map]
  rfl

/-- The bit mask of the program (forward or reverse) is `failureSet` of the reference. -/
theorem aggFold_eq_failureSet (o : Order) :
    aggFold N lim s o unionStep N = failureSet (w := 32) names (reference (elem lim) (pairs N s)) := by
  have hf : (List.range N).map (fun j => bitOf (stW N lim s j)) =
      (reference (elem lim) (pairs N s)).map (idBit names) := by
    simp only [reference, pairs, List.map_map]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, stW, bitOf_statusOf]
  rw [aggFold_union N lim s o, failureSet, ← hf]
  cases o with
  | forward => rfl
  | reverse =>
    simp only [visit]
    rw [map_range_reverse N (fun j => bitOf (stW N lim s j))]
    exact foldl_perm unionOp (List.reverse_perm _) _

instance natMin_assoc : Std.Associative Nat.min := ⟨Nat.min_assoc⟩
instance natMin_comm : Std.Commutative Nat.min := ⟨Nat.min_comm⟩

theorem foldl_natMin_le (l : List Nat) (m : Nat) : l.foldl Nat.min m ≤ m := by
  induction l generalizing m with
  | nil => exact Nat.le_refl m
  | cons x l ih => exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

/-- The minimum that the loop folds in words is the minimum over the naturals of the failing
indices, with `N` for a success. -/
theorem minFold_list (hn : N < 2 ^ 32) (l : List Nat) (hl : ∀ j ∈ l, j < N) (m : Nat) (hm : m ≤ N) :
    (l.map fun j => (stW N lim s j, BitVec.ofNat 32 j)).foldl minStep (BitVec.ofNat 32 m) =
      BitVec.ofNat 32 ((l.map fun j =>
        if isErr (elem lim (cell s j, cell s (N + j))) then j else N).foldl Nat.min m) := by
  induction l generalizing m with
  | nil => rfl
  | cons j l ih =>
    have hj := hl j (List.mem_cons_self ..)
    simp only [List.map_cons, List.foldl_cons]
    have hstep : minStep (BitVec.ofNat 32 m) (stW N lim s j, BitVec.ofNat 32 j) =
        BitVec.ofNat 32 (Nat.min m (if isErr (elem lim (cell s j, cell s (N + j))) then j else N)) := by
      simp only [minStep, stW, statusOf_beq_zero]
      cases isErr (elem lim (cell s j, cell s (N + j))) with
      | false =>
        simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
        rw [show Nat.min m N = m from by unfold Nat.min; exact Nat.min_eq_left hm]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, BitVec.ult,
          toNat_ofNat_lt (show j < 2 ^ 32 by omega), toNat_ofNat_lt (show m < 2 ^ 32 by omega)]
        by_cases h : j < m
        · rw [if_pos (decide_eq_true h), show Nat.min m j = j from by unfold Nat.min; exact Nat.min_eq_right (by omega)]
        · rw [if_neg (by simpa using h), show Nat.min m j = m from by unfold Nat.min; exact Nat.min_eq_left (by omega)]
    rw [hstep]
    apply ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    exact Nat.le_trans (Nat.min_le_left _ _) hm

theorem zipIdx_map_range {β : Type} (g : Nat → β) (h : β × Nat → Nat) :
    (((List.range N).map g).zipIdx).map h = (List.range N).map fun j => h (g j, j) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [List.getElem_zipIdx]

/-- The sentinel word of the program (forward or reverse) is `minSentinel N` of the reference. -/
theorem minFold_eq_minSentinel (o : Order) (hn : N < 2 ^ 32) :
    minFold N lim s o N N =
      BitVec.ofNat 32 (minSentinel N (reference (elem lim) (pairs N s))) := by
  have hl : ∀ j ∈ (List.range N).map (visit N o), j < N := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
    have := List.mem_range.1 hk
    cases o <;> simp [visit] <;> omega
  have key := minFold_list N lim s hn _ hl N (Nat.le_refl N)
  rw [List.map_map] at key
  rw [minFold]
  refine Eq.trans key ?_
  congr 1
  rw [minSentinel, reference, pairs]
  simp only [List.map_map]
  rw [zipIdx_map_range]
  cases o with
  | forward => rfl
  | reverse =>
    simp only [visit, Function.comp_def]
    refine Eq.trans (congrArg (List.foldl Nat.min N) (map_range_reverse N (fun j =>
      if isErr (elem lim (cell s j, cell s (N + j))) then j else N))) ?_
    exact foldl_perm Nat.min (List.reverse_perm _) _

/-- The words of the program, in either order, are `expected`. -/
theorem result_eq_expected (o : Order) (hn : 4 * N + 2 < 2 ^ 32) :
    resultOf N lim s o unionStep N N = expected N lim s := by
  rw [resultOf, aggFold_eq_failureSet N lim s o, minFold_eq_minSentinel N lim s o (by omega), w1,
    set_map_range, set_map_range, expected]
  apply List.map_congr_left
  intro j hj
  have hj := List.mem_range.1 hj
  by_cases h5 : j = 4 * N + 1
  · rw [if_pos h5, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h5]
    by_cases h4 : j = 4 * N
    · rw [if_pos h4, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h4]
    · rw [if_neg h4]
      by_cases h0 : j < 2 * N
      · rw [if_neg (by omega), if_neg (by omega), if_pos h0]
      · rw [if_neg h0]
        by_cases h2 : j < 3 * N
        · rw [if_pos (by omega), if_pos h2, getD_reference N lim s _ (by omega), stW]
        · rw [if_neg (by omega), if_neg h2]
          rw [if_pos (by omega), if_pos (by omega), getD_reference N lim s _ (by omega), valW]

/-- The program, in either order, leaves `expected` in every array of `4N + 2` words. -/
theorem run_expected (o : Order) (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) :
    (program N lim o).run s = some (expected N lim s) := by
  rw [run_program N lim s o hn hs, result_eq_expected N lim s o hn]

/-- The batch program leaves `expected` in every array of `4N + 2` words. -/
theorem run_batch (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) :
    (program N lim).run s = some (expected N lim s) :=
  run_expected N lim s .forward hn hs

/-- The program whose aggregation loop visits the elements in reverse order leaves the same
words. -/
theorem run_batchReverse (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) :
    (program N lim .reverse).run s = some (expected N lim s) :=
  run_expected N lim s .reverse hn hs

/-! ## The observation and the aggregates of the first phase -/

theorem cell_map_range (n : Nat) (f : Nat → BitVec 32) (j : Nat) (hj : j < n) :
    cell ((List.range n).map f) j = f j := by
  simp [cell, List.getD_eq_getElem?_getD, hj]

theorem decode_elem (p : BitVec 32 × BitVec 32) :
    decodeCell (statusOf (elem lim p)) (valueOf (elem lim p)) = elem lim p := by
  unfold elem
  split
  · rfl
  · split <;> rfl

/-- The status and value words of `expected` decode to the reference. -/
theorem readCells_expected : readCells N (expected N lim s) = reference (elem lim) (pairs N s) := by
  rw [readCells, reference, pairs, List.map_map]
  apply List.map_congr_left
  intro j hj
  have hj := List.mem_range.1 hj
  rw [expected, cell_map_range _ _ _ (by omega), cell_map_range _ _ _ (by omega),
    if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 * N + j - 2 * N = j by omega, show 3 * N + j - 3 * N = j by omega,
    getD_reference N lim s j hj]
  exact decode_elem lim _

/-- H7: the cells that the batch program leaves are the per-element observation of every
schedule that covers the batch (`observe_run`). -/
theorem run_observe (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) (σ : List Nat)
    (hσ : Covers (pairs N s) σ) :
    ∃ out, (program N lim).run s = some out ∧
      (readCells N out).map some = observe (Evidentc.Outcomes.Batch.run (elem lim) (pairs N s) σ) N := by
  refine ⟨_, run_batch N lim s hn hs, ?_⟩
  have := observe_run (elem lim) (pairs N s) σ hσ
  rw [show (pairs N s).length = N by simp [pairs]] at this
  rw [this, readCells_expected]

/-- H8: in the words that the batch program leaves, bit `i` of word `4N` is set exactly when
some element of the reference failed with the identity at position `i` (`failureSet_bit`). -/
theorem run_mask_bit (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) (n : String) (i : Nat)
    (hp : pos names n = some i) (hi : i < 32) :
    ∃ out, (program N lim).run s = some out ∧
      (cell out (4 * N)).getLsbD i = (reference (elem lim) (pairs N s)).any (hasName n) := by
  refine ⟨_, run_batch N lim s hn hs, ?_⟩
  rw [expected, cell_map_range _ _ _ (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl]
  exact failureSet_bit names _ n i hp hi

/-- H8: in the words that the batch program leaves, word `4N + 1` decodes to the minimum
failing index of the reference (`minSentinel_decode`). -/
theorem run_sentinel_decode (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) :
    ∃ out, (program N lim).run s = some out ∧
      decode N (cell out (4 * N + 1)).toNat = minFailingIndex (reference (elem lim) (pairs N s)) := by
  refine ⟨_, run_batch N lim s hn hs, ?_⟩
  have hl : (reference (elem lim) (pairs N s)).length = N := by simp [reference, pairs]
  have hle : minSentinel N (reference (elem lim) (pairs N s)) ≤ N := foldl_natMin_le _ _
  rw [expected, cell_map_range _ _ _ (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), toNat_ofNat_lt (by omega)]
  have := minSentinel_decode (reference (elem lim) (pairs N s))
  rw [hl] at this
  exact this

/-! ## The Rust and WGSL functions -/

/-- H9: whenever the checked Rust lowering succeeds, the Rust function of the program, in
either order, leaves `expected`. -/
theorem rust_run (name : String) (ord : Order) (f : Rust.IndexedFnDef)
    (hf : (program N lim ord).toRust? name stateName = .ok f) (hn : 4 * N + 2 < 2 ^ 32)
    (hs : s.length = 4 * N + 2) : f.run s = some (expected N lim s) := by
  rw [Ir.IndexedProgram.toRust?_run name stateName _ f hf, run_expected N lim s ord hn hs]

/-- H9: the same for the WGSL function, for every outcome `o` of an out-of-bounds access. -/
theorem wgsl_run (name : String) (ord : Order) (f : Wgsl.IndexedFnDef)
    (hf : (program N lim ord).toWgsl? name stateName = .ok f) (o : Oob) (hn : 4 * N + 2 < 2 ^ 32)
    (hs : s.length = 4 * N + 2) : f.run o s = some (expected N lim s) := by
  rw [Ir.IndexedProgram.toWgsl?_run name stateName _ f hf o, run_expected N lim s ord hn hs]

/-- H9: the Rust and WGSL functions of the program, forward or reverse, leave `expected`. -/
theorem lowered_batch (name : String) (ord : Order)
    (fr : Rust.IndexedFnDef) (fw : Wgsl.IndexedFnDef)
    (hr : (program N lim ord).toRust? name stateName = .ok fr)
    (hw : (program N lim ord).toWgsl? name stateName = .ok fw) (o : Oob)
    (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) :
    fr.run s = some (expected N lim s) ∧ fw.run o s = some (expected N lim s) :=
  ⟨rust_run N lim s name ord fr hr hn hs, wgsl_run N lim s name ord fw hw o hn hs⟩

end Proof

/-- The checked lowerings succeed for both orders with `N = 8` and the bound `1000`. -/
theorem lowerings_ok :
    variants.all (fun p => (program defaultN defaultLim p.2).stateChecked stateName) = true := by
  decide

end Evidentc.Outcomes.Batch.Layout
