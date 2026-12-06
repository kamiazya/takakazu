import GraphRepresentations.Sparse
import Evidentc.Ir.Indexed
import Evidentc.Ir.IndexedLower

/-!
# The CSR validator and the counting-sort builder in the shared IR (H7, H8)

`validProgram n m` is the validator of an unweighted CSR of shape `(n, m)` as an indexed
program (`Evidentc.Ir.IndexedProgram`) over one array of `n + m + 2` words: the offsets
`state[0 … n]`, the columns `state[n + 1 … n + m]` and the result word `state[n + m + 1]`.

```
var ok = 1u;
let first = state[0];   ok = select(first == 0, ok, 0);
let last = state[n];    ok = select(last == m, ok, 0);
for i in 0..n { let lo = state[i]; let hi = state[i + 1]; ok = select(hi < lo, 0, ok); }
for p in 0..m { let x = state[p + n + 1]; ok = select(x < n, ok, 0); }
state[n + m + 1] = ok;
```

Every index is the counter of a loop plus a constant, or a constant, so the check of the IR
bounds it; no arithmetic is done on the words, so nothing wraps. `validProgram_run` proves, for
every `(n, m)` with `n + m + 2 < 2^32` and every array of that length, that the program leaves
the array with its last word replaced by `1` exactly when `Csr.validB false` holds for the CSR
that the array encodes (`decode`), and by `0` otherwise. `validRust_run` and `validWgsl_run`
carry it to the Rust and WGSL functions of the checked lowerings, for the shapes where the
lowering succeeds; that it succeeds is checked for three shapes (`shapes_checked`).

`buildProgram n m` is the counting sort of an unweighted edge list of shape `(n, m)` (H8), over
one array: the `2m` endpoints, the `n + 1` offsets, `n` fill positions and the `m` columns.
Indices read from the array are clamped explicitly (`select(u < n, u, n - 1)`), which the check
accepts and which is the identity on a valid edge list. Only that it is checked is shown here
(`shapes_checked`); that it computes the CSR is tested on the vectors.

This module depends on Lean core and evidentc.
-/

namespace GraphRepresentations

open Evidentc

def lit (k : Nat) : Ir.Expr := .lit (BitVec.ofNat 32 k)

/-- `ok := select(a op b, ok, 0)`. -/
def keep (op : Ir.CmpOp) (a b : Ir.Expr) : Ir.IStmt :=
  .stmt (.assign "ok" (.select op a b (.var "ok") (lit 0)))

def monoBody : List Ir.IStmt :=
  [.load "lo" (.var "i"), .load "hi" (.add (.var "i") (lit 1)),
   .stmt (.assign "ok" (.select .lt (.var "hi") (.var "lo") (lit 0) (.var "ok")))]

/-- The column test `x < bound`; the validator has `bound = n`. -/
def colBody (n bound : Nat) : List Ir.IStmt :=
  [.load "x" (.add (.var "p") (lit (n + 1))), keep .lt (.var "x") (lit bound)]

/-- The validator with the column test `x < bound` (`validProgram n m` is `bound = n`; the
negative control 13 is `bound = n + 1`). -/
def validProgramGen (n m bound : Nat) : Ir.IndexedProgram where
  len := n + m + 2
  body :=
    [.stmt (.decl "ok" (lit 1)),
     .load "first" (lit 0), keep .eq (.var "first") (lit 0),
     .load "last" (lit n), keep .eq (.var "last") (lit m),
     .loop "i" n monoBody,
     .loop "p" m (colBody n bound),
     .store (lit (n + m + 1)) (.var "ok")]

def validProgram (n m : Nat) : Ir.IndexedProgram := validProgramGen n m n

/-- The unweighted CSR that an array of the validator encodes. -/
def decode (n m : Nat) (s : List (BitVec 32)) : Csr :=
  ⟨n, (s.take (n + 1)).map BitVec.toNat, ((s.drop (n + 1)).take m).map BitVec.toNat, []⟩

def okw (b : Bool) : BitVec 32 := if b then 1 else 0

def monoB (s : List (BitVec 32)) (k : Nat) : Bool :=
  (List.range k).all fun i => decide ((s.getD i 0).toNat ≤ (s.getD (i + 1) 0).toNat)

def colsB (s : List (BitVec 32)) (n bound k : Nat) : Bool :=
  (List.range k).all fun p => decide ((s.getD (p + (n + 1)) 0).toNat < bound)

section Proof

variable (n m bound : Nat) (s : List (BitVec 32))

theorem toNat_lit {k : Nat} (h : k < 2 ^ 32) : (BitVec.ofNat 32 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem toNat_add_lit {k j : Nat} (h : k + j < 2 ^ 32) :
    (BitVec.ofNat 32 k + BitVec.ofNat 32 j).toNat = k + j := by
  rw [BitVec.toNat_add, toNat_lit (by omega), toNat_lit (by omega), Nat.mod_eq_of_lt h]

theorem load_at {k : Nat} (hk : k < s.length) (x : BitVec 32) (hx : x.toNat = k) :
    Oob.trap.load s x = some (s.getD k 0) := by
  subst hx
  rw [Oob.load_eq _ hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- The environment of the loops: the two loaded offsets and `ok`. -/
def env (f l : BitVec 32) (b : Bool) : Ir.Env := [("last", false, l), ("first", false, f), ("ok", true, okw b)]

theorem okw_lt (b : Bool) (x y : BitVec 32) :
    (if Ir.CmpOp.lt.apply y x then (BitVec.ofNat 32 0) else okw b) = okw (b && decide (x.toNat ≤ y.toNat)) := by
  simp only [Ir.CmpOp.apply, BitVec.ult, okw]
  by_cases h : y.toNat < x.toNat
  · simp [h, show ¬ x.toNat ≤ y.toNat by omega]
  · simp [h, show x.toNat ≤ y.toNat by omega]

theorem okw_keep (b c : Bool) : (if c then okw b else BitVec.ofNat 32 0) = okw (b && c) := by
  cases b <;> cases c <;> rfl

theorem monoIter (hl : s.length < 2 ^ 32) (f l : BitVec 32) (b : Bool) (k : Nat) (hk : k + 1 < s.length) :
    Ir.iLoopIter Oob.trap "i" monoBody k (env f l b, s) =
      some (env f l (b && decide ((s.getD k 0).toNat ≤ (s.getD (k + 1) 0).toNat)), s) := by
  have h1 := load_at s (k := k) (by omega) (BitVec.ofNat 32 k) (toNat_lit (by omega))
  have h2 := load_at s (k := k + 1) hk (BitVec.ofNat 32 k + BitVec.ofNat 32 1) (toNat_add_lit (by omega))
  simp only [Ir.iLoopIter, monoBody, Ir.execIStmts, Ir.IStmt.exec, Ir.Expr.eval, Ir.Env.lookup, Ir.Env.set,
    env, lit, Ir.Stmt.exec, Option.map_some', Option.bind_eq_bind, Option.some_bind, Option.pure_def,
    Function.comp_apply, if_true, if_false, h1, h2,
    show ("hi" = "i") = False by decide, show ("lo" = "i") = False by decide,
    show ("i" = "i") = True by decide, show ("hi" = "hi") = True by decide,
    show ("lo" = "lo") = True by decide, show ("hi" = "ok") = False by decide,
    show ("lo" = "ok") = False by decide, show ("i" = "ok") = False by decide,
    show ("last" = "ok") = False by decide, show ("first" = "ok") = False by decide,
    show ("ok" = "ok") = True by decide, show ("lo" = "hi") = False by decide,
    show ("i" = "hi") = False by decide, show ("i" = "lo") = False by decide]
  simp [okw_lt, dropScope]

theorem monoLoop (hl : s.length < 2 ^ 32) (f l : BitVec 32) (b : Bool) :
    ∀ k, k < s.length → forRange (Ir.iLoopIter Oob.trap "i" monoBody) k (env f l b, s) =
      some (env f l (b && monoB s k), s)
  | 0, _ => by simp [forRange_zero, monoB]
  | k + 1, hk => by
    rw [forRange_succ, monoLoop hl f l b k (by omega), Option.some_bind, monoIter s hl f l _ k hk]
    simp [monoB, List.range_succ, List.all_append, Bool.and_assoc]

theorem colIter (hl : s.length < 2 ^ 32) (hbd : bound < 2 ^ 32) (f l : BitVec 32) (b : Bool) (k : Nat)
    (hk : k + (n + 1) < s.length) :
    Ir.iLoopIter Oob.trap "p" (colBody n bound) k (env f l b, s) =
      some (env f l (b && decide ((s.getD (k + (n + 1)) 0).toNat < bound)), s) := by
  have h1 := load_at s (k := k + (n + 1)) hk (BitVec.ofNat 32 k + BitVec.ofNat 32 (n + 1)) (toNat_add_lit (by omega))
  have hn : (BitVec.ofNat 32 bound).toNat = bound := toNat_lit hbd
  simp only [Ir.iLoopIter, colBody, keep, Ir.execIStmts, Ir.IStmt.exec, Ir.Expr.eval, Ir.Env.lookup,
    Ir.Env.set, env, lit, Ir.Stmt.exec, Option.map_some', Option.bind_eq_bind, Option.some_bind,
    Option.pure_def, Function.comp_apply, if_true, if_false, h1,
    show ("x" = "p") = False by decide, show ("p" = "p") = True by decide,
    show ("x" = "x") = True by decide, show ("x" = "ok") = False by decide,
    show ("p" = "ok") = False by decide, show ("last" = "ok") = False by decide,
    show ("first" = "ok") = False by decide, show ("ok" = "ok") = True by decide]
  simp only [Ir.CmpOp.apply, BitVec.ult, hn, okw_keep]
  simp [dropScope]

theorem colLoop (hl : s.length < 2 ^ 32) (hbd : bound < 2 ^ 32) (f l : BitVec 32) (b : Bool) :
    ∀ k, k + (n + 1) ≤ s.length → forRange (Ir.iLoopIter Oob.trap "p" (colBody n bound)) k (env f l b, s) =
      some (env f l (b && colsB s n bound k), s)
  | 0, _ => by simp [forRange_zero, colsB]
  | k + 1, hk => by
    rw [forRange_succ, colLoop hl hbd f l b k (by omega), Option.some_bind, colIter n bound s hl hbd f l _ k (by omega)]
    simp [colsB, List.range_succ, List.all_append, Bool.and_assoc]

/-- The validator leaves the array with its last word replaced by the Boolean that the loops
compute. -/
theorem validProgram_exec (hl : s.length = n + m + 2) (hb : n + m + 2 < 2 ^ 32) (hbd : bound < 2 ^ 32) :
    (validProgramGen n m bound).run s = some (s.set (n + m + 1) (okw
      (decide ((s.getD 0 0).toNat = 0) && decide ((s.getD n 0).toNat = m) && monoB s n && colsB s n bound m))) := by
  have l0 := load_at s (k := 0) (by omega) (BitVec.ofNat 32 0) (toNat_lit (by omega))
  have ln := load_at s (k := n) (by omega) (BitVec.ofNat 32 n) (toNat_lit (by omega))
  have hm : (BitVec.ofNat 32 m).toNat = m := toNat_lit (by omega)
  have h0 : (BitVec.ofNat 32 0).toNat = 0 := rfl
  have e1 : ∀ x : BitVec 32, Ir.CmpOp.eq.apply x (BitVec.ofNat 32 0) = decide (x.toNat = 0) := by
    intro x; simp only [Ir.CmpOp.apply]; rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  have e2 : ∀ x : BitVec 32, Ir.CmpOp.eq.apply x (BitVec.ofNat 32 m) = decide (x.toNat = m) := by
    intro x; simp only [Ir.CmpOp.apply]; rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, hm]
  have pre : Ir.execIStmts Oob.trap ([], s)
      [.stmt (.decl "ok" (lit 1)), .load "first" (lit 0), keep .eq (.var "first") (lit 0),
        .load "last" (lit n), keep .eq (.var "last") (lit m)] =
      some (env (s.getD 0 0) (s.getD n 0) (decide ((s.getD 0 0).toNat = 0) && decide ((s.getD n 0).toNat = m)), s) := by
    simp only [Ir.execIStmts, Ir.IStmt.exec, Ir.Stmt.exec, Ir.Expr.eval, lit, keep, Option.map_some',
      Option.bind_eq_bind, Option.some_bind, Option.pure_def, l0, ln, Ir.Env.lookup, Ir.Env.set,
      Function.comp_apply, if_true, if_false, e1, e2,
      show ("first" = "ok") = False by decide, show ("ok" = "ok") = True by decide,
      show ("first" = "first") = True by decide, show ("last" = "last") = True by decide,
      show ("last" = "ok") = False by decide]
    simp only [env, okw, Bool.true_and]
    by_cases h0 : (s[0]?.getD 0#32).toNat = 0 <;> by_cases hn : (s[n]?.getD 0#32).toNat = m <;> simp [h0, hn]
  have hstore : Oob.trap.store s (BitVec.ofNat 32 (n + m + 1)) (okw
      (decide ((s.getD 0 0).toNat = 0) && decide ((s.getD n 0).toNat = m) && monoB s n && colsB s n bound m)) =
      some (s.set (n + m + 1) (okw
        (decide ((s.getD 0 0).toNat = 0) && decide ((s.getD n 0).toNat = m) && monoB s n && colsB s n bound m))) := by
    rw [Oob.store_eq _ (by rw [toNat_lit (by omega)]; omega), toNat_lit (by omega)]
  have body : (validProgramGen n m bound).body =
      [.stmt (.decl "ok" (lit 1)), .load "first" (lit 0), keep .eq (.var "first") (lit 0),
        .load "last" (lit n), keep .eq (.var "last") (lit m)] ++
      [.loop "i" n monoBody, .loop "p" m (colBody n bound), .store (lit (n + m + 1)) (.var "ok")] := rfl
  rw [Ir.IndexedProgram.run, Ir.IndexedProgram.runWith, if_pos (show s.length = (validProgramGen n m bound).len from hl),
    body, Ir.execIStmts_append, pre, Option.some_bind]
  simp only [Ir.execIStmts, Ir.IStmt.exec_loop, Option.bind_eq_bind]
  rw [monoLoop s (by omega) _ _ _ n (by omega), Option.some_bind, colLoop n bound s (by omega) hbd _ _ _ m (by omega),
    Option.some_bind]
  simp only [Ir.IStmt.exec, Ir.Expr.eval, lit, env, Ir.Env.lookup, Option.map_some', Option.bind_eq_bind,
    Option.some_bind, Option.pure_def, if_true, if_false, show ("last" = "ok") = False by decide,
    show ("first" = "ok") = False by decide, show ("ok" = "ok") = True by decide, hstore]

theorem ptr_decode (hl : n + 1 ≤ s.length) {i : Nat} (hi : i ≤ n) : (decode n m s).ptr i = (s.getD i 0).toNat := by
  simp [decode, Csr.ptr, List.getD_eq_getElem?_getD, List.getElem?_take, show i < n + 1 by omega,
    List.getElem?_eq_getElem (show i < s.length by omega)]

theorem col_decode (hl : s.length = n + m + 2) :
    (decode n m s).col = (List.range m).map fun p => (s.getD (p + (n + 1)) 0).toNat := by
  apply List.ext_getElem (by simp [decode]; omega)
  intro p h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp [decode, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p + (n + 1) < s.length by omega),
    Nat.add_comm]

/-- The Boolean of the loops is the validator of the decoded unweighted CSR. -/
theorem validB_decode (hl : s.length = n + m + 2) (hb : m < 2 ^ 32) :
    (decode n m s).validB false =
      (decide ((s.getD 0 0).toNat = 0) && decide ((s.getD n 0).toNat = m) && monoB s n && colsB s n n m) := by
  have hdn : (decode n m s).n = n := rfl
  have hval : (decode n m s).val = [] := rfl
  rw [Bool.eq_iff_iff, Csr.validB_iff]
  simp only [Csr.Valid, Bool.and_eq_true, decide_eq_true_eq, monoB, colsB, List.all_eq_true,
    List.mem_range, col_decode n m s hl, hdn, hval, List.length_nil, List.length_map, List.length_range]
  have hr : (decode n m s).rowPtr.length = n + 1 := by simp [decode]; omega
  have hp : ∀ i, i ≤ n → (decode n m s).ptr i = (s.getD i 0).toNat := fun i hi => ptr_decode n m s (by omega) hi
  constructor
  · rintro ⟨_, h0, hmono, hn, hcol, _⟩
    refine ⟨⟨⟨?_, ?_⟩, fun i hi => ?_⟩, fun p hp' => ?_⟩
    · rw [← hp 0 (Nat.zero_le _)]; exact h0
    · rw [← hp n (Nat.le_refl _)]; exact hn
    · rw [← hp i (by omega), ← hp (i + 1) (by omega)]; exact hmono i hi
    · exact hcol _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp', rfl⟩)
  · rintro ⟨⟨⟨h0, hn⟩, hmono⟩, hcol⟩
    refine ⟨hr, ?_, fun i hi => ?_, ?_, fun x hx => ?_, ?_⟩
    · rw [hp 0 (Nat.zero_le _)]; exact h0
    · rw [hp i (by omega), hp (i + 1) (by omega)]; exact hmono i hi
    · rw [hp n (Nat.le_refl _)]; exact hn
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hx
      exact hcol p (List.mem_range.mp hp')
    · simp

/-- H7: on every array of `n + m + 2` words, the validator replaces the last word by `1` exactly
when the decoded unweighted CSR is valid, and by `0` otherwise; the other words are unchanged. -/
theorem validProgram_run (hl : s.length = n + m + 2) (hb : n + m + 2 < 2 ^ 32) :
    (validProgram n m).run s = some (s.set (n + m + 1) (okw ((decode n m s).validB false))) := by
  rw [validProgram, validProgram_exec n m n s hl hb (by omega), validB_decode n m s hl (by omega)]

end Proof

def validFnName (n m : Nat) : String := s!"csr_valid_{n}_{m}"
def stateName : String := "state"

/-- H7 for the emitted Rust: whenever the checked lowering succeeds, the Rust function leaves
the validator's result in every array of the shape. -/
theorem validRust_run (n m : Nat) (hb : n + m + 2 < 2 ^ 32) (f : Rust.IndexedFnDef)
    (hf : (validProgram n m).toRust? (validFnName n m) stateName = .ok f) (s : List (BitVec 32))
    (hl : s.length = n + m + 2) : f.run s = some (s.set (n + m + 1) (okw ((decode n m s).validB false))) := by
  rw [Ir.IndexedProgram.toRust?_run _ _ _ f hf, validProgram_run n m s hl hb]

/-- H7 for the emitted WGSL, for every outcome of an out-of-bounds access. -/
theorem validWgsl_run (n m : Nat) (hb : n + m + 2 < 2 ^ 32) (f : Wgsl.IndexedFnDef)
    (hf : (validProgram n m).toWgsl? (validFnName n m) stateName = .ok f) (o : Oob) (s : List (BitVec 32))
    (hl : s.length = n + m + 2) : f.run o s = some (s.set (n + m + 1) (okw ((decode n m s).validB false))) := by
  rw [Ir.IndexedProgram.toWgsl?_run _ _ _ f hf o, validProgram_run n m s hl hb]

/-! ## The counting-sort builder (H8, tested) -/

/-- `select(e < k, e, k - 1)`: `e` clamped below `k`. -/
def clamp (e : Ir.Expr) (k : Nat) : Ir.Expr := .select .lt e (lit k) e (lit (k - 1))

/-- The counting sort over the array `[u0, v0, …, u(m-1), v(m-1), rowPtr (n + 1), fill (n),
col (m)]`, for `n ≥ 1` and `m ≥ 1`. -/
def buildProgram (n m : Nat) : Ir.IndexedProgram :=
  let R := 2 * m
  let F := R + n + 1
  let C := F + n
  { len := C + m
    body :=
      [.loop "e" m
        [.load "u1" (.mul (.var "e") (lit 2)),
         .stmt (.decl "cu1" (clamp (.var "u1") n)),
         .load "cnt" (.add (.var "cu1") (lit (R + 1))),
         .store (.add (.var "cu1") (lit (R + 1))) (.add (.var "cnt") (lit 1))],
       .loop "i" n
        [.load "a" (.add (.var "i") (lit R)),
         .load "b" (.add (.var "i") (lit (R + 1))),
         .store (.add (.var "i") (lit (R + 1))) (.add (.var "a") (.var "b"))],
       .loop "j" n
        [.load "f" (.add (.var "j") (lit R)),
         .store (.add (.var "j") (lit F)) (.var "f")],
       .loop "k" m
        [.load "u2" (.mul (.var "k") (lit 2)),
         .load "v2" (.add (.mul (.var "k") (lit 2)) (lit 1)),
         .stmt (.decl "cu2" (clamp (.var "u2") n)),
         .load "pos" (.add (.var "cu2") (lit F)),
         .stmt (.decl "cp" (clamp (.var "pos") m)),
         .store (.add (.var "cp") (lit C)) (.var "v2"),
         .store (.add (.var "cu2") (lit F)) (.add (.var "pos") (lit 1))]] }

def buildFnName (n m : Nat) : String := s!"csr_build_{n}_{m}"

/-- The shapes of the generated functions. -/
def shapes : List (Nat × Nat) := [(4, 8), (16, 64), (32, 128)]

/-- The checked lowerings accept the validator and the builder for each of the three shapes of
`shapes` (only these are checked). -/
theorem shapes_checked : shapes.all (fun (n, m) =>
    (validProgram n m).stateChecked stateName && (buildProgram n m).stateChecked stateName) = true := by
  decide

/-- The input array of the builder for an unweighted edge list of `n` vertices and `m` edges. -/
def buildInput (n : Nat) (es : List (Nat × Nat)) : List (BitVec 32) :=
  es.flatMap (fun e => [BitVec.ofNat 32 e.1, BitVec.ofNat 32 e.2]) ++
    List.replicate (2 * n + 1 + es.length) 0

/-- The offsets and the columns that the builder leaves in its array. -/
def buildOutput (n m : Nat) (out : List (BitVec 32)) : List Nat × List Nat :=
  (((out.drop (2 * m)).take (n + 1)).map BitVec.toNat, ((out.drop (2 * m + 2 * n + 1)).take m).map BitVec.toNat)

end GraphRepresentations
