import ReachabilityLfp.Model
import Evidentc.Ir
import Evidentc.Ir.Loop

/-!
# The iteration on 32-bit words, as a program of the checked IR

For a graph of at most 32 vertices, a set of vertices is one `u32` word (bit `v` for vertex `v`),
the graph is 32 adjacency words (bit `v` of `adj_u` is the edge `(u, v)`), and the source set is
one word `src`. One round of the Kleene iteration is

    r' = src | OR over u of (if bit u of r then adj_u else 0)

`program rounds` is that iteration as an `Ir.Program` of evidentc's scalar IR: 33 parameters
(`src`, `adj0`, …, `adj31`; `Ir.Program` has no array indexed by a variable, so the rows are
parameters), `r = 0`, and a loop of `rounds` rounds whose body declares `nxt = src`, then, for each
`u` (unrolled), `nxt = nxt | select(((r >> u) & 1) == 1, adj_u, 0)`, and last `r = nxt`. The loop
counter `_round` is not read; its leading underscore keeps rustc's `unused_variables` lint quiet.

* `program_eval`: on every `src` and every 32 words, the program returns `iterWord … rounds`, the
  same iteration as a Lean function on `BitVec 32`.
* `iterWord_bit`: bit `v` of `iterWord … k` is `v ∈ iter k` of the graph of the words
  (`wordGraph`), the iterate of `ReachabilityLfp.Model`.
* `program32_lfp`: with 32 rounds, bit `v` of the result is `v ∈ lfp`: the least fixed point, by
  `iter_of_le`, and so the set of reachable vertices (`lfp_iff_reachable`).
* `program_checked`: the program passes `Ir.Program.checked`, so the checked lowerings
  `Ir.Program.toRust?` and `Ir.Program.toWgsl?` accept it, and `Ir.Program.toRust?_eval` and
  `Ir.Program.toWgsl?_eval` (evidentc) give the emitted functions the same value.

This module depends on Lean core and evidentc only.
-/

namespace ReachabilityLfp

open Evidentc Evidentc.Ir

/-- The names of the 32 adjacency rows. -/
def adjNames : List String :=
  ["adj0", "adj1", "adj2", "adj3", "adj4", "adj5", "adj6", "adj7", "adj8", "adj9", "adj10",
   "adj11", "adj12", "adj13", "adj14", "adj15", "adj16", "adj17", "adj18", "adj19", "adj20",
   "adj21", "adj22", "adj23", "adj24", "adj25", "adj26", "adj27", "adj28", "adj29", "adj30",
   "adj31"]

/-- `nxt = nxt | select(((r >> u) & 1) == 1, adj_u, 0)`. -/
def rowStmt (u : Nat) : Stmt :=
  .assign "nxt" (.or (.var "nxt")
    (.select .eq (.and (.shr (.var "r") u) (.lit 1)) (.lit 1) (.var (adjNames.getD u "")) (.lit 0)))

/-- The body of one round. -/
def roundBody : List Stmt :=
  .decl "nxt" (.var "src") :: ((List.range 32).map rowStmt ++ [.assign "r" (.var "nxt")])

/-- The iteration of `rounds` rounds from the empty set. -/
def program (rounds : Nat) : Program where
  params := "src" :: adjNames
  body := [.decl "r" (.lit 0), .loop "_round" rounds roundBody]
  result := .var "r"

/-! ## The same iteration on words, in Lean -/

/-- `adj_u` if bit `u` of `r` is set, else `0`. -/
def sel (r : BitVec 32) (u : Nat) (a : BitVec 32) : BitVec 32 :=
  if (r >>> u &&& 1#32) == 1#32 then a else 0

/-- `acc | sel r u (adj u)` for each `u` of `us`, in order. -/
def rowsOr (r : BitVec 32) (adj : Nat → BitVec 32) : List Nat → BitVec 32 → BitVec 32
  | [], acc => acc
  | u :: us, acc => rowsOr r adj us (acc ||| sel r u (adj u))

/-- One round on words. -/
def stepWord (src : BitVec 32) (adj : Nat → BitVec 32) (r : BitVec 32) : BitVec 32 :=
  rowsOr r adj (List.range 32) src

/-- `k` rounds from `0`. -/
def iterWord (src : BitVec 32) (adj : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => 0
  | k + 1 => stepWord src adj (iterWord src adj k)

/-- The graph of 32 adjacency words. -/
def wordGraph (adj : Nat → BitVec 32) : Graph := ⟨32, fun u v => (adj u).getLsbD v⟩

/-- The set of the bits of a word. -/
def wordSet (w : BitVec 32) : VSet := fun v => w.getLsbD v

/-! ## Bits -/

theorem sel_cond (r : BitVec 32) (u : Nat) : ((r >>> u &&& 1#32) == 1#32) = r.getLsbD u := by
  cases h : r.getLsbD u
  · simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg (fun x => x.getLsbD 0) he
    simp [h] at this
  · simp only [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one]
    by_cases hi : i = 0
    · subst hi; simp [h]
    · simp [hi]

theorem sel_bit (r : BitVec 32) (u : Nat) (a : BitVec 32) (v : Nat) :
    (sel r u a).getLsbD v = (r.getLsbD u && a.getLsbD v) := by
  unfold sel
  rw [sel_cond]
  cases r.getLsbD u <;> simp

theorem rowsOr_bit (r : BitVec 32) (adj : Nat → BitVec 32) (v : Nat) :
    ∀ (us : List Nat) (acc : BitVec 32), (rowsOr r adj us acc).getLsbD v =
      (acc.getLsbD v || us.any fun u => r.getLsbD u && (adj u).getLsbD v)
  | [], acc => by simp [rowsOr]
  | u :: us, acc => by
    rw [rowsOr, rowsOr_bit r adj v us, BitVec.getLsbD_or, sel_bit, List.any_cons, Bool.or_assoc]

/-- Bit `v` of the `k`-th word iterate is `v ∈ iter k` of the graph of the words. -/
theorem iterWord_bit (src : BitVec 32) (adj : Nat → BitVec 32) :
    ∀ (k v : Nat), (iterWord src adj k).getLsbD v = iter (wordGraph adj) (wordSet src) k v
  | 0, v => by simp [iterWord, iter]
  | k + 1, v => by
    rw [iterWord, stepWord, rowsOr_bit, iter, F, post]
    simp only [wordGraph, wordSet, iterWord_bit src adj k]
    by_cases hv : v < 32
    · simp [hv]
    · have h1 : src.getLsbD v = false := BitVec.getLsbD_of_ge src v (by omega)
      have h2 : ∀ u, (adj u).getLsbD v = false := fun u => BitVec.getLsbD_of_ge _ v (by omega)
      simp [hv, h1, h2]

/-! ## The program computes the word iteration -/

theorem getD_mem {α : Type} (d : α) : ∀ (l : List α) (i : Nat), i < l.length → l.getD i d ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: _, 0, _ => by simp
  | _ :: l, i + 1, h => by
    simp only [List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (getD_mem d l i (by simpa using h))

theorem lookup_paramEnv : ∀ (ps : List String) (as : List (BitVec 32)) (i : Nat),
    ps.Nodup → i < ps.length → ps.length = as.length →
      Env.lookup (paramEnv ps as) (ps.getD i "") = some (false, as.getD i 0)
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, hl => by simp at hl
  | p :: ps, a :: as, 0, _, _, _ => by simp [paramEnv, Env.lookup]
  | p :: ps, a :: as, i + 1, hnd, hi, hl => by
    have hne : p ≠ ps.getD i "" := by
      intro he
      exact (List.nodup_cons.1 hnd).1 (he ▸ getD_mem "" ps i (by simpa using hi))
    have := lookup_paramEnv ps as i (List.nodup_cons.1 hnd).2 (by simpa using hi)
      (by simpa using hl)
    simp only [paramEnv, List.zip_cons_cons, List.map_cons, List.getD_cons_succ] at this ⊢
    rw [lookup_cons_ne _ _ _ hne]
    exact this

theorem params_nodup : ("src" :: adjNames).Nodup := by decide

theorem adjNames_ne : ∀ u, u < 32 →
    adjNames.getD u "" ≠ "nxt" ∧ adjNames.getD u "" ≠ "_round" ∧ adjNames.getD u "" ≠ "r" := by
  decide

/-- The environment of the round body after the rows `us`: only `nxt` changes. -/
theorem exec_rows (r src : BitVec 32) (adjs : List (BitVec 32)) (hl : adjs.length = 32)
    (k : BitVec 32) :
    ∀ (us : List Nat), (∀ u ∈ us, u < 32) → ∀ acc : BitVec 32,
      execStmts (("nxt", true, acc) :: ("_round", false, k) :: ("r", true, r) ::
          paramEnv ("src" :: adjNames) (src :: adjs)) (us.map rowStmt) =
        some (("nxt", true, rowsOr r (fun u => adjs.getD u 0) us acc) :: ("_round", false, k) ::
          ("r", true, r) :: paramEnv ("src" :: adjNames) (src :: adjs))
  | [], _, acc => rfl
  | u :: us, hus, acc => by
    have hu := hus u (by simp)
    obtain ⟨h1, h2, h3⟩ := adjNames_ne u hu
    have hadj : Env.lookup (("nxt", true, acc) :: ("_round", false, k) :: ("r", true, r) ::
        paramEnv ("src" :: adjNames) (src :: adjs)) (adjNames.getD u "") =
        some (false, adjs.getD u 0) := by
      rw [lookup_cons_ne _ _ _ (Ne.symm h1), lookup_cons_ne _ _ _ (Ne.symm h2),
        lookup_cons_ne _ _ _ (Ne.symm h3)]
      have := lookup_paramEnv ("src" :: adjNames) (src :: adjs) (u + 1) params_nodup
        (by simp [adjNames]; omega) (by simp [adjNames, hl])
      simpa using this
    have hstep : Stmt.exec (("nxt", true, acc) :: ("_round", false, k) :: ("r", true, r) ::
        paramEnv ("src" :: adjNames) (src :: adjs)) (rowStmt u) =
        some (("nxt", true, acc ||| sel r u (adjs.getD u 0)) :: ("_round", false, k) ::
          ("r", true, r) :: paramEnv ("src" :: adjNames) (src :: adjs)) := by
      simp only [rowStmt, Stmt.exec, Expr.eval, hadj]
      simp [Env.lookup, Env.set, sel, CmpOp.apply]
    simp only [List.map_cons, execStmts, hstep, Option.bind_eq_bind, Option.bind_some]
    exact exec_rows r src adjs hl k us (fun u hu => hus u (List.mem_cons_of_mem _ hu)) _

/-- One round of the loop. -/
theorem loopIter_round (r src : BitVec 32) (adjs : List (BitVec 32)) (hl : adjs.length = 32)
    (k : Nat) :
    loopIter "_round" roundBody k (("r", true, r) :: paramEnv ("src" :: adjNames) (src :: adjs)) =
      some (("r", true, stepWord src (fun u => adjs.getD u 0) r) ::
        paramEnv ("src" :: adjNames) (src :: adjs)) := by
  have hsrc : Env.lookup (("_round", false, BitVec.ofNat 32 k) :: ("r", true, r) ::
      paramEnv ("src" :: adjNames) (src :: adjs)) "src" = some (false, src) := by
    simp [Env.lookup, paramEnv]
  have hrows := exec_rows r src adjs hl (BitVec.ofNat 32 k) (List.range 32)
    (fun u hu => List.mem_range.1 hu) src
  unfold loopIter roundBody
  simp only [execStmts, Stmt.exec, Expr.eval, hsrc, Option.map_some, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, execStmts_append, hrows]
  simp [execStmts, Stmt.exec, Expr.eval, Env.lookup, Env.set, dropScope, stepWord,
    Nat.add_sub_cancel_left]

/-- The loop of `rounds` rounds. -/
theorem forRange_rounds (src : BitVec 32) (adjs : List (BitVec 32)) (hl : adjs.length = 32) :
    ∀ rounds, forRange (loopIter "_round" roundBody) rounds
        (("r", true, 0) :: paramEnv ("src" :: adjNames) (src :: adjs)) =
      some (("r", true, iterWord src (fun u => adjs.getD u 0) rounds) ::
        paramEnv ("src" :: adjNames) (src :: adjs))
  | 0 => rfl
  | k + 1 => by
    rw [forRange_succ, forRange_rounds src adjs hl k, Option.bind_some,
      loopIter_round _ src adjs hl]
    rfl

/-- The program returns the word iteration of `rounds` rounds, on every `src` and every 32
words. -/
theorem program_eval (rounds : Nat) (src : BitVec 32) (adjs : List (BitVec 32))
    (hl : adjs.length = 32) :
    (program rounds).eval (src :: adjs) = some (iterWord src (fun u => adjs.getD u 0) rounds) := by
  have hc : (program rounds).params.Nodup ∧
      (src :: adjs).length = (program rounds).params.length :=
    ⟨params_nodup, by simp [program, adjNames, hl]⟩
  rw [Program.eval, if_pos hc]
  simp only [program]
  simp only [execStmts, Stmt.exec, Expr.eval, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  have hl' := forRange_rounds src adjs hl rounds
  unfold loopIter at hl'
  rw [hl']
  simp [Env.lookup]

/-- With 32 rounds, bit `v` of the result is `v ∈ lfp` of the graph of the words: the least
fixed point, and so the set of reachable vertices (`lfp_iff_reachable`). -/
theorem program32_lfp (src : BitVec 32) (adjs : List (BitVec 32)) (hl : adjs.length = 32) :
    ∃ w, (program 32).eval (src :: adjs) = some w ∧
      ∀ v, w.getLsbD v = lfp (wordGraph fun u => adjs.getD u 0) (wordSet src) v :=
  ⟨_, program_eval 32 src adjs hl, fun v => by rw [iterWord_bit]; rfl⟩

/-- The program passes the check of the lowerings. -/
theorem program_checked : (program 32).checked = true := by decide

/-! ## Graphs of at most 32 vertices -/

/-- The word whose bit `v` is `f v` for `v < m`, and `0` above (for `m ≤ 32`). -/
def bitsWord (f : Nat → Bool) : Nat → BitVec 32
  | 0 => 0
  | i + 1 => bitsWord f i ||| (if f i then 1#32 <<< i else 0)

theorem bitsWord_bit (f : Nat → Bool) : ∀ m, m ≤ 32 → ∀ v,
    (bitsWord f m).getLsbD v = (decide (v < m) && f v)
  | 0, _, v => by simp [bitsWord]
  | i + 1, hm, v => by
    rw [bitsWord, BitVec.getLsbD_or, bitsWord_bit f i (by omega) v]
    have hshl : (1#32 <<< i).getLsbD v = decide (v = i) := by
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      by_cases h : v = i
      · subst h; simp; omega
      · simp [h]; omega
    by_cases h : v = i
    · subst h; cases f v <;> simp [hshl]
    · have : decide (v < i + 1) = decide (v < i) := by
        by_cases h' : v < i
        · simp [h']; omega
        · simp [h']; omega
      rw [this]
      cases f i <;> simp [hshl, h]

/-- The source word of a set of vertices of `g`. -/
def encodeSrc (g : Graph) (S : VSet) : BitVec 32 := bitsWord (fun v => decide (v < g.n) && S v) 32

/-- The 32 adjacency words of `g`; rows and bits at and above `n` are `0`. -/
def encodeRows (g : Graph) : List (BitVec 32) :=
  (List.range 32).map fun u => bitsWord (fun v => decide (u < g.n) && decide (v < g.n) && g.E u v) 32

theorem encodeRows_length (g : Graph) : (encodeRows g).length = 32 := by simp [encodeRows]

theorem encodeRows_bit (g : Graph) (hn : g.n ≤ 32) (u v : Nat) :
    ((encodeRows g).getD u 0).getLsbD v = (decide (u < g.n) && decide (v < g.n) && g.E u v) := by
  by_cases hu : u < 32
  · simp only [encodeRows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
      Option.map_some, Option.getD_some]
    rw [bitsWord_bit _ 32 (Nat.le_refl _)]
    by_cases hv : v < g.n
    · simp [hv, show v < 32 by omega]
    · simp [hv]
  · simp only [encodeRows, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_none (by simp; omega)]
    simp; omega

/-- On a graph of at most 32 vertices, the walks of the encoded words are exactly the walks of
`g`, with the same lengths. -/
theorem path_encode (g : Graph) (S : VSet) (hn : g.n ≤ 32) (v d : Nat) :
    Path (wordGraph fun u => (encodeRows g).getD u 0) (wordSet (encodeSrc g S)) v d ↔
      Path g S v d := by
  constructor
  · intro hp
    induction hp with
    | nil _ hS =>
      simp only [wordSet, encodeSrc] at hS
      rw [bitsWord_bit _ 32 (Nat.le_refl _)] at hS
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
      exact .nil hS.2.1 hS.2.2
    | step _ hE _ ih =>
      simp only [wordGraph] at hE
      rw [encodeRows_bit g hn] at hE
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hE
      exact .step ih hE.2 hE.1.2
  · intro hp
    induction hp with
    | @nil w hv hS =>
      have hw : w < 32 := by omega
      refine .nil hw ?_
      simp only [wordSet, encodeSrc]
      rw [bitsWord_bit _ 32 (Nat.le_refl _)]
      simp [hv, hS, hw]
    | step hp hE hv ih =>
      refine .step ih ?_ (show _ < 32 by omega)
      simp only [wordGraph]
      rw [encodeRows_bit g hn]
      simp [hp.lt, hv, hE]

/-- On a graph of at most 32 vertices, every iterate of the encoded words is the iterate of `g`. -/
theorem iter_encode (g : Graph) (S : VSet) (hn : g.n ≤ 32) (k v : Nat) :
    iter (wordGraph fun u => (encodeRows g).getD u 0) (wordSet (encodeSrc g S)) k v =
      iter g S k v := by
  apply Bool.eq_iff_iff.2
  rw [iter_iff, iter_iff]
  exact ⟨fun ⟨d, hd, hp⟩ => ⟨d, hd, (path_encode g S hn v d).1 hp⟩,
    fun ⟨d, hd, hp⟩ => ⟨d, hd, (path_encode g S hn v d).2 hp⟩⟩

/-- On a graph of at most 32 vertices, the program of `rounds` rounds returns the iterate
`iter rounds` of the graph: bounded depth, the vertices within `rounds - 1` edges. -/
theorem program_graph (rounds : Nat) (g : Graph) (S : VSet) (hn : g.n ≤ 32) :
    ∃ w, (program rounds).eval (encodeSrc g S :: encodeRows g) = some w ∧
      ∀ v, w.getLsbD v = iter g S rounds v :=
  ⟨_, program_eval rounds _ _ (encodeRows_length g),
    fun v => by rw [iterWord_bit, iter_encode g S hn]⟩

/-- On a graph of at most 32 vertices, the 32-round program returns the least fixed point of the
graph: bit `v` of its result is `v ∈ lfp g S`, that is, `v` is reachable (`lfp_iff_reachable`). -/
theorem program32_graph (g : Graph) (S : VSet) (hn : g.n ≤ 32) :
    ∃ w, (program 32).eval (encodeSrc g S :: encodeRows g) = some w ∧
      ∀ v, w.getLsbD v = lfp g S v := by
  obtain ⟨w, hw, hbit⟩ := program_graph 32 g S hn
  exact ⟨w, hw, fun v => by rw [hbit, iter_of_le g S hn]⟩

/-- The 33 words of `g` and `S` (`encodeSrc`, then `encodeRows`), or `none` when `g` has more
than 32 vertices: such a graph is rejected, not truncated. The generator encodes through this. -/
def encode? (g : Graph) (S : VSet) : Option (List (BitVec 32)) :=
  if g.n ≤ 32 then some (encodeSrc g S :: encodeRows g) else none

/-- The encoder rejects exactly the graphs of more than 32 vertices. -/
theorem encode?_eq_none_iff (g : Graph) (S : VSet) : encode? g S = none ↔ 32 < g.n := by
  unfold encode?
  by_cases hn : g.n ≤ 32
  · simp [hn]
  · simp [hn]; omega

/-- On every word list that the encoder returns, the 32-round program returns the least fixed
point of the graph. -/
theorem program32_encode? (g : Graph) (S : VSet) (ws : List (BitVec 32))
    (h : encode? g S = some ws) :
    ∃ w, (program 32).eval ws = some w ∧ ∀ v, w.getLsbD v = lfp g S v := by
  unfold encode? at h
  by_cases hn : g.n ≤ 32
  · simp only [hn, if_true, Option.some.injEq] at h
    subst h
    exact program32_graph g S hn
  · simp [hn] at h

/-- Negative control: with 31 rounds, the program misses the last vertex of the path of 32
vertices, which the least fixed point contains. -/
theorem program31_path32 :
    ∃ w, (program 31).eval (encodeSrc (pathGraph 32) (single 0) :: encodeRows (pathGraph 32)) =
      some w ∧ w.getLsbD 31 = false ∧ lfp (pathGraph 32) (single 0) 31 = true := by
  obtain ⟨w, hw, hbit⟩ := program_graph 31 (pathGraph 32) (single 0) (Nat.le_refl _)
  obtain ⟨h1, h2⟩ := pathGraph_iter_pred_ne 32 (by decide)
  exact ⟨w, hw, by rw [hbit]; exact h1, h2⟩

end ReachabilityLfp
