import BatchFailures.Layout
import Evidentc.Ir.IndexedLower

/-!
# The lowered batch leaves the observation and the aggregates

Proofs about `BatchFailures.Layout.program`, for every `N` with `1 ≤ N` and `4N + 2 < 2^32` and
every array of `4N + 2` words (PREREGISTRATION.md, addendum B).

* `run_variant`: every variant of the program leaves the operand words, the status and value
  words of the reference, and in the words `4N` and `4N + 1` the folds of its aggregate and of
  the minimum over the elements its second loop visits (`aggWord`, `minWord`).
* `run_batch`: the program leaves `expected`, whose cells are the reference (`readCells_expected`),
  whose word `4N` is `failureSet names` of the reference and whose word `4N + 1` is
  `minSentinel N` of it. `run_observe`, `run_mask_bit` and `run_sentinel_decode` restate these
  through `observe_run`, `failureSet_bit` and `minSentinel_decode` of the first phase.
* `run_batchReverse`: the program whose second loop visits the elements in reverse order leaves
  the same words (`foldl_perm` with the laws of `or` and `min`).
* `rust_run`, `wgsl_run`: whenever the checked lowerings of evidentc succeed, the Rust and WGSL
  functions leave the same words (`toRust?_run`, `toWgsl?_run`); `lowerings_ok` decides that
  they succeed for `N = 8`.
-/

namespace BatchFailures.Layout

open Evidentc Evidentc.Outcomes BatchFailures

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
  simp only [statusExpr, Ir.Expr.eval, hs, ha, lit, Ir.CmpOp.apply, Option.map_some',
    Option.bind_eq_bind, Option.some_bind, Option.pure_def]

theorem valueExpr_eval (env : Ir.Env) (a b : BitVec 32) (mu : Bool)
    (hs : env.lookup "s" = some (mu, a + b)) (ha : env.lookup "a" = some (false, a)) :
    (valueExpr lim).eval env = some (valueOf (elem lim (a, b))) := by
  rw [valueOf_elem]
  simp only [valueExpr, Ir.Expr.eval, hs, ha, Option.map_some',
    Option.bind_eq_bind, Option.some_bind, Option.pure_def, Ir.CmpOp.apply]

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
    Ir.Expr.eval, Ir.Env.lookup, lit, Option.map_some', Option.bind_eq_bind,
    Option.some_bind, Option.pure_def, if_true, Ir.CmpOp.apply,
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
    rw [forRange_succ, loop1 hn k (by omega), Option.some_bind, iter1 N lim s k (by omega) hn]

/-! ## The aggregation loop -/

/-- The element that the aggregation loop visits at iteration `j`. -/
def visit : Order → Nat → Nat
  | .forward, j => j
  | .reverse, j => N - 1 - j

/-- The bit of a status word, as `bitExpr` computes it. -/
def bitOf (st : BitVec 32) : BitVec 32 :=
  if (st == BitVec.ofNat 32 1) = true then BitVec.ofNat 32 1
  else if (st == BitVec.ofNat 32 2) = true then BitVec.ofNat 32 2 else BitVec.ofNat 32 0

/-- One step of the aggregate of the word `4N`, as `aggExpr` computes it. -/
def aggStep : Agg → BitVec 32 → BitVec 32 → BitVec 32
  | .union, acc, st => acc ||| bitOf st
  | .firstVisited, acc, st => if (acc == BitVec.ofNat 32 0) = true then st else acc

/-- One step of the minimum failing index, on a status word and an index, as the loop
computes it. -/
def minStep (m : BitVec 32) (p : BitVec 32 × BitVec 32) : BitVec 32 :=
  if (p.1 == BitVec.ofNat 32 0) = true then m else if p.2.ult m = true then p.2 else m

/-- The aggregate after `c` iterations of the aggregation loop. -/
def aggFold (v : Variant) (c : Nat) : BitVec 32 :=
  ((List.range c).map fun j => stW N lim s (visit N v.order j)).foldl (aggStep v.agg) (BitVec.ofNat 32 0)

/-- The minimum after `c` iterations of the aggregation loop. -/
def minFold (v : Variant) (c : Nat) : BitVec 32 :=
  ((List.range c).map fun j => (stW N lim s (visit N v.order j), BitVec.ofNat 32 (visit N v.order j))).foldl
    minStep (BitVec.ofNat 32 (N - v.sentinelBelow))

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
    simp only [kExpr, Ir.Expr.eval, hj, lit, Option.map_some', Option.bind_eq_bind,
      Option.some_bind, Option.pure_def, he, Ir.CmpOp.apply, hl, if_true, visit]

theorem bitExpr_eval (env : Ir.Env) (st : BitVec 32) (h : env.lookup "st" = some (false, st)) :
    bitExpr.eval env = some (bitOf st) := by
  simp only [bitExpr, Ir.Expr.eval, h, lit, Option.map_some', Option.bind_eq_bind,
    Option.some_bind, Option.pure_def, Ir.CmpOp.apply, bitOf]

theorem aggExpr_eval (g : Agg) (env : Ir.Env) (acc st : BitVec 32) (mu : Bool)
    (hm : env.lookup "mask" = some (mu, acc)) (h : env.lookup "st" = some (false, st)) :
    (aggExpr g).eval env = some (aggStep g acc st) := by
  cases g with
  | union =>
    simp only [aggExpr, Ir.Expr.eval, hm, bitExpr_eval env st h, Option.map_some',
      Option.bind_eq_bind, Option.some_bind, Option.pure_def, aggStep]
  | firstVisited =>
    simp only [aggExpr, Ir.Expr.eval, hm, h, lit, Option.map_some', Option.bind_eq_bind,
      Option.some_bind, Option.pure_def, Ir.CmpOp.apply, aggStep]

/-- One iteration of the aggregation loop folds the status of the element it visits. -/
theorem iter2 (v : Variant) (c : Nat) (hc : c < N) (hn : 4 * N + 2 < 2 ^ 32) :
    Ir.iLoopIter Oob.trap "j" (aggBody N v.order v.agg) c
      ([("m", true, minFold N lim s v c), ("mask", true, aggFold N lim s v c)], w1 N lim s N) =
      some ([("m", true, minFold N lim s v (c + 1)), ("mask", true, aggFold N lim s v (c + 1))],
        w1 N lim s N) := by
  have hvk : visit N v.order c < N := by cases v.order <;> simp [visit] <;> omega
  have hk := kExpr_eval N v.order
    [("j", false, BitVec.ofNat 32 c), ("m", true, minFold N lim s v c),
      ("mask", true, aggFold N lim s v c)] c hc (by omega) (by rfl)
  have hidx : (BitVec.ofNat 32 (visit N v.order c) + BitVec.ofNat 32 (2 * N)).toNat =
      visit N v.order c + 2 * N := toNat_ofNat_add (by omega)
  have hld : Oob.trap.load (w1 N lim s N)
      (BitVec.ofNat 32 (visit N v.order c) + BitVec.ofNat 32 (2 * N)) =
      some (stW N lim s (visit N v.order c)) := by
    rw [w1, load_map_range _ _ _ (by omega), hidx, if_pos (by omega),
      show visit N v.order c + 2 * N - 2 * N = visit N v.order c by omega]
  have ha := aggExpr_eval v.agg
    [("st", false, stW N lim s (visit N v.order c)), ("k", true, BitVec.ofNat 32 (visit N v.order c)),
      ("j", false, BitVec.ofNat 32 c), ("m", true, minFold N lim s v c),
      ("mask", true, aggFold N lim s v c)] (aggFold N lim s v c) (stW N lim s (visit N v.order c)) true
    (by rfl) (by rfl)
  have hagg : aggFold N lim s v (c + 1) = aggStep v.agg (aggFold N lim s v c) (stW N lim s (visit N v.order c)) := by
    simp only [aggFold, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil]
  have hmin : minFold N lim s v (c + 1) = minStep (minFold N lim s v c)
      (stW N lim s (visit N v.order c), BitVec.ofNat 32 (visit N v.order c)) := by
    simp only [minFold, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil]
  simp only [Ir.iLoopIter, aggBody, Ir.execIStmts, Ir.IStmt.exec, Ir.Stmt.exec, hk, hld, ha,
    Ir.Expr.eval, Ir.Env.lookup, Ir.Env.set, lit, Option.map_some', Option.bind_eq_bind,
    Option.some_bind, Option.pure_def, if_true, if_false, Ir.CmpOp.apply,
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

/-- The aggregation loop folds the status of every element it visits. -/
theorem loop2 (v : Variant) (hn : 4 * N + 2 < 2 ^ 32) :
    ∀ c, c ≤ N → forRange (Ir.iLoopIter Oob.trap "j" (aggBody N v.order v.agg)) c
      ([("m", true, minFold N lim s v 0), ("mask", true, aggFold N lim s v 0)], w1 N lim s N) =
      some ([("m", true, minFold N lim s v c), ("mask", true, aggFold N lim s v c)], w1 N lim s N)
  | 0, _ => rfl
  | c + 1, hc => by
    rw [forRange_succ, loop2 v hn c (by omega), Option.some_bind, iter2 N lim s v c (by omega) hn]

/-! ## The program -/

/-- The words that a variant leaves: those of the first loop, then the aggregate and the
minimum of the second. -/
def result (v : Variant) : List (BitVec 32) :=
  ((w1 N lim s N).set (4 * N) (aggFold N lim s v (N - v.skip))).set (4 * N + 1)
    (minFold N lim s v (N - v.skip))

/-- Every variant leaves `result` in every array of `4N + 2` words. -/
theorem run_variant (v : Variant) (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) :
    (program N lim v).run s = some (result N lim s v) := by
  have i4 : (BitVec.ofNat 32 (4 * N)).toNat = 4 * N := toNat_ofNat_lt (by omega)
  have i5 : (BitVec.ofNat 32 (4 * N + 1)).toNat = 4 * N + 1 := toNat_ofNat_lt (by omega)
  have l1 := loop1 N lim s hn N (Nat.le_refl N)
  rw [w1_zero N lim s hs] at l1
  have l2 := loop2 N lim s v hn (N - v.skip) (by omega)
  have e0 : minFold N lim s v 0 = BitVec.ofNat 32 (N - v.sentinelBelow) := rfl
  have a0 : aggFold N lim s v 0 = BitVec.ofNat 32 0 := rfl
  rw [e0, a0] at l2
  have s4 : Oob.trap.store (w1 N lim s N) (BitVec.ofNat 32 (4 * N)) (aggFold N lim s v (N - v.skip)) =
      some ((w1 N lim s N).set (4 * N) (aggFold N lim s v (N - v.skip))) := by
    rw [Oob.store_eq _ (by rw [length_w1, i4]; omega), i4]
  have s5 : Oob.trap.store ((w1 N lim s N).set (4 * N) (aggFold N lim s v (N - v.skip)))
      (BitVec.ofNat 32 (4 * N + 1)) (minFold N lim s v (N - v.skip)) = some (result N lim s v) := by
    rw [Oob.store_eq _ (by rw [List.length_set, length_w1, i5]; omega), i5]; rfl
  simp only [Ir.IndexedProgram.run, Ir.IndexedProgram.runWith, program, if_pos hs]
  simp only [Ir.execIStmts, Ir.IStmt.exec_loop, l1, Option.bind_eq_bind, Option.some_bind]
  simp only [Ir.IStmt.exec, Ir.Stmt.exec, Ir.Expr.eval, lit, Option.map_some', Option.bind_eq_bind,
    Option.some_bind, Option.pure_def]
  rw [l2]
  simp only [Option.some_bind, Ir.execIStmts, Ir.IStmt.exec, Ir.Expr.eval, Ir.Env.lookup, lit,
    Option.map_some', Option.bind_eq_bind, Option.some_bind, Option.pure_def, if_true, if_false,
    show ("m" = "mask") = False by decide, s4, s5, Option.map_some]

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

theorem aggFold_union (v : Variant) (hv : v.agg = .union) (c : Nat) :
    aggFold N lim s v c =
      ((List.range c).map fun j => bitOf (stW N lim s (visit N v.order j))).foldl unionOp 0#32 := by
  rw [aggFold, hv]
  simp only [List.foldl_map]
  rfl

/-- The bit mask of the batch program (forward or reverse) is `failureSet` of the reference. -/
theorem aggFold_eq_failureSet (v : Variant) (hv : v.agg = .union) :
    aggFold N lim s v N = failureSet (w := 32) names (reference (elem lim) (pairs N s)) := by
  have hf : (List.range N).map (fun j => bitOf (stW N lim s j)) =
      (reference (elem lim) (pairs N s)).map (idBit names) := by
    simp only [reference, pairs, List.map_map]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, stW, bitOf_statusOf]
  rw [aggFold_union N lim s v hv, failureSet, ← hf]
  cases v.order with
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

/-- The sentinel word of the batch program (forward or reverse) is `minSentinel N` of the
reference. -/
theorem minFold_eq_minSentinel (v : Variant) (hb : v.sentinelBelow = 0) (hn : N < 2 ^ 32) :
    minFold N lim s v N =
      BitVec.ofNat 32 (minSentinel N (reference (elem lim) (pairs N s))) := by
  have hl : ∀ j ∈ (List.range N).map (visit N v.order), j < N := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
    have := List.mem_range.1 hk
    cases v.order <;> simp [visit] <;> omega
  have key := minFold_list N lim s hn _ hl N (Nat.le_refl N)
  rw [List.map_map] at key
  rw [minFold, hb, Nat.sub_zero]
  refine Eq.trans key ?_
  congr 1
  rw [minSentinel, reference, pairs]
  simp only [List.map_map]
  rw [zipIdx_map_range]
  cases v.order with
  | forward => rfl
  | reverse =>
    simp only [visit, Function.comp_def]
    rw [map_range_reverse N (fun j =>
      if isErr (elem lim (cell s j, cell s (N + j))) then j else N)]
    exact foldl_perm Nat.min (List.reverse_perm _) _

/-- The words of a variant with the union and the sentinel `N` that visits every element, in
either order, are `expected`. -/
theorem result_eq_expected (v : Variant) (hv : v.agg = .union) (hk : v.skip = 0)
    (hb : v.sentinelBelow = 0) (hn : 4 * N + 2 < 2 ^ 32) :
    result N lim s v = expected N lim s := by
  rw [result, hk, Nat.sub_zero, aggFold_eq_failureSet N lim s v hv,
    minFold_eq_minSentinel N lim s v hb (by omega), w1, set_map_range, set_map_range, expected]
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

/-- The batch program leaves `expected` in every array of `4N + 2` words. -/
theorem run_batch (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) :
    (program N lim batch).run s = some (expected N lim s) := by
  rw [run_variant N lim s batch hn hs, result_eq_expected N lim s batch rfl rfl rfl hn]

/-- The program whose aggregation loop visits the elements in reverse order leaves the same
words. -/
theorem run_batchReverse (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) :
    (program N lim batchReverse).run s = some (expected N lim s) := by
  rw [run_variant N lim s batchReverse hn hs, result_eq_expected N lim s batchReverse rfl rfl rfl hn]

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
    ∃ out, (program N lim batch).run s = some out ∧
      (readCells N out).map some = observe (BatchFailures.run (elem lim) (pairs N s) σ) N := by
  refine ⟨_, run_batch N lim s hn hs, ?_⟩
  have := observe_run (elem lim) (pairs N s) σ hσ
  rw [show (pairs N s).length = N by simp [pairs]] at this
  rw [this, readCells_expected]

/-- H8: bit `i` of the mask word is set exactly when some element of the reference failed with
the identity at position `i` (`failureSet_bit`). -/
theorem run_mask_bit (n : String) (i : Nat) (hp : pos names n = some i) (hi : i < 32) :
    (cell (expected N lim s) (4 * N)).getLsbD i = (reference (elem lim) (pairs N s)).any (hasName n) := by
  rw [expected, cell_map_range _ _ _ (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl]
  exact failureSet_bit names _ n i hp hi

/-- H8: the sentinel word decodes to the minimum failing index of the reference
(`minSentinel_decode`). -/
theorem run_sentinel_decode (hn : N < 2 ^ 32) :
    decode N (cell (expected N lim s) (4 * N + 1)).toNat =
      minFailingIndex (reference (elem lim) (pairs N s)) := by
  have hl : (reference (elem lim) (pairs N s)).length = N := by simp [reference, pairs]
  have hle : minSentinel N (reference (elem lim) (pairs N s)) ≤ N := foldl_natMin_le _ _
  rw [expected, cell_map_range _ _ _ (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), toNat_ofNat_lt (by omega)]
  have := minSentinel_decode (reference (elem lim) (pairs N s))
  rw [hl] at this
  exact this

/-! ## The Rust and WGSL functions -/

/-- H9: whenever the checked Rust lowering succeeds, the Rust function leaves the words of the
IR program, for every variant. -/
theorem rust_run (name : String) (v : Variant) (f : Rust.IndexedFnDef)
    (hf : (program N lim v).toRust? name stateName = .ok f) (hn : 4 * N + 2 < 2 ^ 32)
    (hs : s.length = 4 * N + 2) : f.run s = some (result N lim s v) := by
  rw [Ir.IndexedProgram.toRust?_run name stateName _ f hf, run_variant N lim s v hn hs]

/-- H9: the same for the WGSL function, for every outcome `o` of an out-of-bounds access. -/
theorem wgsl_run (name : String) (v : Variant) (f : Wgsl.IndexedFnDef)
    (hf : (program N lim v).toWgsl? name stateName = .ok f) (o : Oob) (hn : 4 * N + 2 < 2 ^ 32)
    (hs : s.length = 4 * N + 2) : f.run o s = some (result N lim s v) := by
  rw [Ir.IndexedProgram.toWgsl?_run name stateName _ f hf o, run_variant N lim s v hn hs]

/-- H9: the Rust and WGSL functions of the batch program, forward or reverse, leave `expected`. -/
theorem lowered_batch (name : String) (v : Variant) (hv : v = batch ∨ v = batchReverse)
    (fr : Rust.IndexedFnDef) (fw : Wgsl.IndexedFnDef)
    (hr : (program N lim v).toRust? name stateName = .ok fr)
    (hw : (program N lim v).toWgsl? name stateName = .ok fw) (o : Oob)
    (hn : 4 * N + 2 < 2 ^ 32) (hs : s.length = 4 * N + 2) :
    fr.run s = some (expected N lim s) ∧ fw.run o s = some (expected N lim s) := by
  have he : result N lim s v = expected N lim s := by
    rcases hv with rfl | rfl
    · exact result_eq_expected N lim s batch rfl rfl rfl hn
    · exact result_eq_expected N lim s batchReverse rfl rfl rfl hn
  rw [rust_run N lim s name v fr hr hn hs, wgsl_run N lim s name v fw hw o hn hs, he]
  exact ⟨rfl, rfl⟩

end Proof

/-- The checked lowerings succeed for every variant with `N = 8` and the bound `1000`. -/
theorem lowerings_ok :
    variants.all (fun p => (program defaultN defaultLim p.2).stateChecked stateName) = true := by
  decide


end BatchFailures.Layout
