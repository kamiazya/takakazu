import Evidentc.Ir.IndexedLower
import Evidentc.Ir.F32IndexedLower
import Evidentc.Ir.Rewrite
import Evidentc.Ir.F32Rewrite

/-!
# Rewrites of indexed and in-place programs that preserve their result

The rewrites of `Evidentc.Ir.Rewrite` (constant folding and shared subexpressions), extended to
the programs that read and write arrays, each proven to keep the result of the program:

* **`u32` indexed programs** (`IndexedProgram.rewrite`): constant folding of every expression
  (`iFoldStmts`, including loop bodies), and shared subexpressions within a run, a maximal
  sequence of declarations, loads and stores of one block, at the top level or in a loop body
  (`iShare`). No statement of a run assigns a variable, so an expression has the same value at
  every statement of the run as long as no declaration or load in between declares a name
  that it reads; an expression `e` that occurs at least twice among the expressions of a run
  (indices, stored values, declared values) is computed once, by a declaration `t = e`
  inserted before the first statement of the run that contains it, and every occurrence of
  `e` in the run from there on reads `t`. It applies only when `e` does not read `t`, no
  statement of the block from there on (deeply, loop bodies included) declares, reads or
  assigns `t` or is a scalar loop (`IStmt.uses`), and no statement of the run from there on
  declares a name that `e` reads (`shareHere`). The proof (`execIStmts_iShare`) runs the
  rewritten block next to the original one: after the inserted declaration, the environment
  is the original one with one more binding, of `t` (`Ins`), which no later statement reads;
  at the end of a loop body that binding is dropped with the body's scope, so the loop leaves
  the same state (`IStmt.exec_shareIn`). Where `e` has no value, the first statement that
  contains it has none either (`IStmt.exec_eq_none_of_contains`).

  **Reads and writes of the array.** Sharing replaces expressions (`Expr`), which read
  variables only, never the array: the IR reads the array only by `load`, a statement that
  binds the word to a name, and a load is never merged with another one. So two loads of the
  same index, with a store to that index between them, stay two loads; the negative control
  `mergeLoads` below shows that merging them would change the result. A store changes no
  variable, so it does not end a run.

  An index that reads a shared declaration is in range by the check: within its run, the
  check records the interval of a declaration (`IStmt.lets`, `Evidentc.Ir.Indexed`), so
  `let cse_0 = i + 1; state[cse_0]` is checked as `state[i + 1]` is.

  Each step (the folding, each sharing) is kept only when the program it gives passes
  `IndexedProgram.stateChecked` for the name of the array, so a program that passes it still
  does (`IndexedProgram.rewrite_stateChecked`), and the result is the same under every
  behavior out of range (`IndexedProgram.rewrite_runWith`); composed with the checked lowerings,
  the Rust and WGSL functions leave the words of the original program
  (`IndexedProgram.rewrite_toRust?_run`, `IndexedProgram.rewrite_toWgsl?_run`).

* **`f32` indexed programs** (`F32IndexedProgram.rewrite`): constant folding of the `u32`
  indices (`fFoldStmts`), kept only when the program stays `F32IndexedProgram.checked`, over
  every binary32 interface and every behavior out of range
  (`F32IndexedProgram.rewrite_runWith`). No shared subexpressions: an `f32` indexed program has
  no declaration of a computed value (`FIStmt` declares only loaded values and counters), so
  there is nothing to bind a shared expression to; and no `f32` folding (a checked stored
  value has no `f32` operation whose operands are all literals, `FExpr.checked`). After the
  folding, `F32IndexedProgram.rewriteDivPow2` also replaces the divisions of the stored values
  by a power of two with multiplications by its reciprocal (`FExpr.divPow2` of
  `Evidentc.Ir.F32Rewrite`), kept only when the program stays checked; this is proven over the
  interfaces of `DivByReciprocalLit`, so bit for bit in `Binary32.rne`, not over every one
  (`F32IndexedProgram.rewriteDivPow2_runWith`, `F32IndexedProgram.rewriteDivPow2_run`).

* **in-place programs** (`ArrayProgram.rewriteInPlace`): a state update lowered in place
  (`ArrayProgram.toRustInPlace?`, `toWgslInPlace?`) is an `ArrayProgram` whose parameters are
  read from the state array before the body and whose results are stored into it after the
  body, so every read of the array precedes every write. The rewrite is `ArrayProgram.rewrite`,
  Horner's form included, whose cost comparison is made on the array lowering, not in place,
  kept only when the rewritten program passes `ArrayProgram.inPlaceChecked` for the name of the
  array (which a name bound by sharing could otherwise declare)
  (`ArrayProgram.rewriteInPlace_inPlaceChecked`, `ArrayProgram.rewriteInPlace_eval`,
  `ArrayProgram.rewriteInPlace_toRustInPlace?_run`,
  `ArrayProgram.rewriteInPlace_toWgslInPlace?_run`).

The rewritten programs are named as in `Evidentc.Ir.Rewrite`: the first component of each
`rewrite` is a constant applied to the program (`IndexedProgram.rewritten`, ...), so that a
theorem about a program named by `def q := (p.rewrite state).1` is checked without evaluating
the rewrite in the kernel.

Searched before defining: Lean core v4.19.0 has `List.takeWhile_append_dropWhile`,
`List.drop_append_of_le_length` and `List.length_drop`, used below; no lemma on `Env.set` past
another binding (`Env` is this IR's own type), which is proven here.

This module depends on Lean core only.
-/

namespace Evidentc.Ir

/-! ## Constant folding of `u32` indexed programs -/

mutual
/-- Folding of the expressions of an indexed statement, and of the statements of a loop
body. -/
def IStmt.fold : IStmt → IStmt
  | .stmt s => .stmt s.fold
  | .load n e => .load n e.fold
  | .store e v => .store e.fold v.fold
  | .loop i c body => .loop i c (iFoldStmts body)

def iFoldStmts : List IStmt → List IStmt
  | [] => []
  | s :: ss => s.fold :: iFoldStmts ss
end

mutual
/-- The number of operations that folding the statement replaces by literals. -/
def IStmt.foldCount : IStmt → Nat
  | .stmt s => s.foldCount
  | .load _ e => e.ops - e.fold.ops
  | .store e v => (e.ops - e.fold.ops) + (v.ops - v.fold.ops)
  | .loop _ _ body => iFoldStmtsCount body

def iFoldStmtsCount : List IStmt → Nat
  | [] => 0
  | s :: ss => s.foldCount + iFoldStmtsCount ss
end

mutual
theorem IStmt.exec_fold (o : Oob) : ∀ (s : IStmt) (st : Env × List (BitVec 32)),
    s.fold.exec o st = s.exec o st
  | .stmt s, st => by simp only [IStmt.fold, IStmt.exec, Stmt.exec_fold]
  | .load n e, st => by simp only [IStmt.fold, IStmt.exec, Expr.eval_fold]
  | .store e v, st => by simp only [IStmt.fold, IStmt.exec, Expr.eval_fold]
  | .loop i c body, st => by
    have h : ∀ k st', iLoopIter o i (iFoldStmts body) k st' = iLoopIter o i body k st' := by
      intro k st'
      simp only [iLoopIter, execIStmts_iFoldStmts o body]
    simp only [IStmt.fold, IStmt.exec_loop]
    exact congrArg (fun step => forRange step c st) (funext fun k => funext fun st' => h k st')

/-- Folding keeps every run, in every state and under every behavior out of range. -/
theorem execIStmts_iFoldStmts (o : Oob) : ∀ (ss : List IStmt) (st : Env × List (BitVec 32)),
    execIStmts o st (iFoldStmts ss) = execIStmts o st ss
  | [], _ => rfl
  | s :: ss, st => by
    simp only [iFoldStmts, execIStmts, IStmt.exec_fold o s st]
    cases s.exec o st with
    | none => rfl
    | some st' => exact execIStmts_iFoldStmts o ss st'
end

/-- Folding of the body. -/
def IndexedProgram.foldConstants (p : IndexedProgram) : IndexedProgram := ⟨p.len, iFoldStmts p.body⟩

theorem IndexedProgram.runWith_foldConstants (o : Oob) (p : IndexedProgram) (s : List (BitVec 32)) :
    p.foldConstants.runWith o s = p.runWith o s := by
  simp only [IndexedProgram.runWith, IndexedProgram.foldConstants, execIStmts_iFoldStmts]

/-! ## Constant folding of the indices of `f32` indexed programs -/

mutual
/-- Folding of the index of a load or a store, and of the statements of a loop body. -/
def FIStmt.fold : FIStmt → FIStmt
  | .load n a e => .load n a e.fold
  | .store a e v => .store a e.fold v
  | .loop i c body => .loop i c (fFoldStmts body)

def fFoldStmts : List FIStmt → List FIStmt
  | [] => []
  | s :: ss => s.fold :: fFoldStmts ss
end

mutual
/-- The number of operations of the indices that folding replaces by literals. -/
def FIStmt.foldCount : FIStmt → Nat
  | .load _ _ e | .store _ e _ => e.ops - e.fold.ops
  | .loop _ _ body => fFoldStmtsCount body

def fFoldStmtsCount : List FIStmt → Nat
  | [] => 0
  | s :: ss => s.foldCount + fFoldStmtsCount ss
end

section F32Fold

variable {F : Type} (ops : Binary32Ops F)

mutual
theorem FIStmt.exec_fold (o : OobOf F) : ∀ (s : FIStmt) (st : FState F),
    s.fold.exec ops o st = s.exec ops o st
  | .load n a e, st => by simp only [FIStmt.fold, FIStmt.exec, Expr.eval_fold]
  | .store a e v, st => by simp only [FIStmt.fold, FIStmt.exec, Expr.eval_fold]
  | .loop i c body, st => by
    have h : ∀ k st', fLoopIter ops o i (fFoldStmts body) k st' = fLoopIter ops o i body k st' := by
      intro k st'
      simp only [fLoopIter, execFIStmts_fFoldStmts o body]
    simp only [FIStmt.fold, FIStmt.exec_loop]
    exact congrArg (fun step => forRange step c st) (funext fun k => funext fun st' => h k st')

theorem execFIStmts_fFoldStmts (o : OobOf F) : ∀ (ss : List FIStmt) (st : FState F),
    execFIStmts ops o st (fFoldStmts ss) = execFIStmts ops o st ss
  | [], _ => rfl
  | s :: ss, st => by
    simp only [fFoldStmts, execFIStmts, FIStmt.exec_fold o s st]
    cases s.exec ops o st with
    | none => rfl
    | some st' => exact execFIStmts_fFoldStmts o ss st'
end

end F32Fold

/-- Folding of the indices of the body. -/
def F32IndexedProgram.foldIndices (p : F32IndexedProgram) : F32IndexedProgram :=
  ⟨p.len, p.arrays, fFoldStmts p.body⟩

/-- The rewrite and its record, computed together: the folding of the indices, kept if the
result is checked. Use `F32IndexedProgram.rewrite`. -/
def F32IndexedProgram.rewriteCore (p : F32IndexedProgram) : F32IndexedProgram × Log :=
  if p.foldIndices.checked then (p.foldIndices, ⟨fFoldStmtsCount p.body, [], 0⟩) else (p, {})

/-- The rewritten program (`rewriteCore`), as a definition of its own: see
`ArrayProgram.rewrite`. -/
def F32IndexedProgram.rewritten (p : F32IndexedProgram) : F32IndexedProgram := p.rewriteCore.1

/-- The rewrite: the rewritten program, a constant applied to `p` (see `ArrayProgram.rewrite`),
and the record of what it applied. -/
def F32IndexedProgram.rewrite (p : F32IndexedProgram) : F32IndexedProgram × Log :=
  (p.rewritten, p.rewriteCore.2)

/-- The rewritten program leaves the same arrays, over every binary32 interface and under
every behavior out of range. -/
theorem F32IndexedProgram.rewrite_runWith {F : Type} (ops : Binary32Ops F) (o : OobOf F)
    (p : F32IndexedProgram) (arrs : List (List F)) :
    p.rewrite.1.runWith ops o arrs = p.runWith ops o arrs := by
  simp only [F32IndexedProgram.rewrite, F32IndexedProgram.rewritten, F32IndexedProgram.rewriteCore]
  split
  · simp only [F32IndexedProgram.runWith, F32IndexedProgram.foldIndices, execFIStmts_fFoldStmts]
  · rfl

theorem F32IndexedProgram.rewrite_checked (p : F32IndexedProgram) (h : p.checked = true) :
    p.rewrite.1.checked = true := by
  simp only [F32IndexedProgram.rewrite, F32IndexedProgram.rewritten, F32IndexedProgram.rewriteCore]
  split
  · next hf => exact hf
  · exact h

/-- Composed with the checked lowering: the Rust function lowered from the rewritten program
leaves the arrays of the original program. -/
theorem F32IndexedProgram.rewrite_toRust?_runWith {F : Type} (ops : Binary32Ops F) (name : String)
    (p : F32IndexedProgram) (f : Rust.FIndexedFnDef) (hf : p.rewrite.1.toRust? name = .ok f)
    (arrs : List (List F)) : f.run ops arrs = p.runWith ops OobOf.trap arrs := by
  rw [Ir.F32IndexedProgram.toRust?_runWith ops name _ f hf, F32IndexedProgram.rewrite_runWith]

/-- Composed with the checked lowering: the WGSL function lowered from the rewritten program
leaves the arrays of the original program, for every behavior out of range. -/
theorem F32IndexedProgram.rewrite_toWgsl?_runWith {F : Type} (ops : Binary32Ops F) (name : String)
    (p : F32IndexedProgram) (f : Wgsl.FIndexedFnDef) (hf : p.rewrite.1.toWgsl? name = .ok f)
    (o : OobOf F) (arrs : List (List F)) : f.run ops o arrs = p.runWith ops OobOf.trap arrs := by
  rw [Ir.F32IndexedProgram.toWgsl?_runWith ops name _ f hf, F32IndexedProgram.rewrite_runWith]

/-! ## Division by a power of two in `f32` indexed programs -/

mutual
/-- The divisions by a power of two of a stored value replaced (`FExpr.divPow2`), and those of
the statements of a loop body. -/
def FIStmt.divPow2 : FIStmt → FIStmt
  | .load n a e => .load n a e
  | .store a e v => .store a e v.divPow2
  | .loop i c body => .loop i c (fDivPow2Stmts body)

def fDivPow2Stmts : List FIStmt → List FIStmt
  | [] => []
  | s :: ss => s.divPow2 :: fDivPow2Stmts ss
end

mutual
/-- The number of divisions that `FIStmt.divPow2` replaces. -/
def FIStmt.divPow2Count : FIStmt → Nat
  | .load _ _ _ => 0
  | .store _ _ v => v.divPow2Count
  | .loop _ _ body => fDivPow2Count body

def fDivPow2Count : List FIStmt → Nat
  | [] => 0
  | s :: ss => s.divPow2Count + fDivPow2Count ss
end

section F32DivPow2

variable {F : Type} (ops : Binary32Ops F)

mutual
theorem FIStmt.exec_divPow2 (h : DivByReciprocalLit ops) (o : OobOf F) : ∀ (s : FIStmt) (st : FState F),
    s.divPow2.exec ops o st = s.exec ops o st
  | .load n a e, st => rfl
  | .store a e v, st => by
    simp only [FIStmt.divPow2, FIStmt.exec, FExpr.evalWith_divPow2 ops h]
  | .loop i c body, st => by
    have h' : ∀ k st', fLoopIter ops o i (fDivPow2Stmts body) k st' = fLoopIter ops o i body k st' := by
      intro k st'
      simp only [fLoopIter, execFIStmts_fDivPow2Stmts h o body]
    simp only [FIStmt.divPow2, FIStmt.exec_loop]
    exact congrArg (fun step => forRange step c st) (funext fun k => funext fun st' => h' k st')

theorem execFIStmts_fDivPow2Stmts (h : DivByReciprocalLit ops) (o : OobOf F) : ∀ (ss : List FIStmt) (st : FState F),
    execFIStmts ops o st (fDivPow2Stmts ss) = execFIStmts ops o st ss
  | [], _ => rfl
  | s :: ss, st => by
    simp only [fDivPow2Stmts, execFIStmts, FIStmt.exec_divPow2 h o s st]
    cases s.exec ops o st with
    | none => rfl
    | some st' => exact execFIStmts_fDivPow2Stmts h o ss st'
end

end F32DivPow2

/-- The divisions by a power of two of the body replaced. -/
def F32IndexedProgram.divPow2 (p : F32IndexedProgram) : F32IndexedProgram :=
  ⟨p.len, p.arrays, fDivPow2Stmts p.body⟩

/-- `F32IndexedProgram.rewriteCore` (the folding of the indices), then the division by powers
of two (`Evidentc.Ir.F32Rewrite`), applied when it replaces a division and the program it gives
is checked: the program, the record of the folding, and the number of divisions replaced. Use
`F32IndexedProgram.rewriteDivPow2`. -/
def F32IndexedProgram.rewriteDivPow2Core (p : F32IndexedProgram) : F32IndexedProgram × Log × Nat :=
  let r := p.rewriteCore
  if 0 < fDivPow2Count r.1.body && r.1.divPow2.checked then
    (r.1.divPow2, r.2, fDivPow2Count r.1.body)
  else (r.1, r.2, 0)

/-- The rewritten program (`rewriteDivPow2Core`), as a definition of its own. -/
def F32IndexedProgram.rewrittenDivPow2 (p : F32IndexedProgram) : F32IndexedProgram :=
  p.rewriteDivPow2Core.1

/-- The rewrite: the rewritten program, a constant applied to `p` (see `ArrayProgram.rewrite`),
the record of the folding and the number of divisions replaced. -/
def F32IndexedProgram.rewriteDivPow2 (p : F32IndexedProgram) : F32IndexedProgram × Log × Nat :=
  (p.rewrittenDivPow2, p.rewriteDivPow2Core.2)

/-- The rewritten program leaves the same arrays under every behavior out of range, over every
binary32 interface that divides by the rewritten literals as it multiplies by their reciprocals
(`DivByReciprocalLit`; `Binary32.rne` is one, `rne_divByReciprocalLit`). -/
theorem F32IndexedProgram.rewriteDivPow2_runWith {F : Type} (ops : Binary32Ops F)
    (h : DivByReciprocalLit ops) (o : OobOf F) (p : F32IndexedProgram) (arrs : List (List F)) :
    p.rewriteDivPow2.1.runWith ops o arrs = p.runWith ops o arrs := by
  simp only [F32IndexedProgram.rewriteDivPow2, F32IndexedProgram.rewrittenDivPow2,
    F32IndexedProgram.rewriteDivPow2Core]
  have hr : p.rewriteCore.1.runWith ops o arrs = p.runWith ops o arrs :=
    F32IndexedProgram.rewrite_runWith ops o p arrs
  split
  · rw [← hr]
    simp only [F32IndexedProgram.runWith, F32IndexedProgram.divPow2,
      execFIStmts_fDivPow2Stmts ops h o]
  · exact hr

/-- In the IR's semantics (`Binary32.rne`, an access out of range has no value), the rewritten
program leaves the same arrays, bit for bit. -/
theorem F32IndexedProgram.rewriteDivPow2_run (p : F32IndexedProgram)
    (arrs : List (List (BitVec 32))) : p.rewriteDivPow2.1.run arrs = p.run arrs :=
  F32IndexedProgram.rewriteDivPow2_runWith Binary32.rne rne_divByReciprocalLit OobOf.trap p arrs

theorem F32IndexedProgram.rewriteDivPow2_checked (p : F32IndexedProgram) (h : p.checked = true) :
    p.rewriteDivPow2.1.checked = true := by
  simp only [F32IndexedProgram.rewriteDivPow2, F32IndexedProgram.rewrittenDivPow2,
    F32IndexedProgram.rewriteDivPow2Core]
  split
  · next ha =>
    simp only [Bool.and_eq_true] at ha
    exact ha.2
  · exact F32IndexedProgram.rewrite_checked p h

/-- Composed with the checked lowering: the Rust function lowered from the rewritten program
leaves the arrays of the original program, over every interface of `rewriteDivPow2_runWith`. -/
theorem F32IndexedProgram.rewriteDivPow2_toRust?_runWith {F : Type} (ops : Binary32Ops F)
    (h : DivByReciprocalLit ops) (name : String) (p : F32IndexedProgram) (f : Rust.FIndexedFnDef)
    (hf : p.rewriteDivPow2.1.toRust? name = .ok f) (arrs : List (List F)) :
    f.run ops arrs = p.runWith ops OobOf.trap arrs := by
  rw [Ir.F32IndexedProgram.toRust?_runWith ops name _ f hf,
    F32IndexedProgram.rewriteDivPow2_runWith ops h]

/-- Composed with the checked lowering: the WGSL function lowered from the rewritten program
leaves the arrays of the original program, for every behavior out of range, over every
interface of `rewriteDivPow2_runWith` (a WGSL implementation is not one: see
`Evidentc.Ir.F32Rewrite`). -/
theorem F32IndexedProgram.rewriteDivPow2_toWgsl?_runWith {F : Type} (ops : Binary32Ops F)
    (h : DivByReciprocalLit ops) (name : String) (p : F32IndexedProgram) (f : Wgsl.FIndexedFnDef)
    (hf : p.rewriteDivPow2.1.toWgsl? name = .ok f) (o : OobOf F) (arrs : List (List F)) :
    f.run ops o arrs = p.runWith ops OobOf.trap arrs := by
  rw [Ir.F32IndexedProgram.toWgsl?_runWith ops name _ f hf,
    F32IndexedProgram.rewriteDivPow2_runWith ops h]

-- A loop that halves every element: `dst[i] = src[i] / 2` becomes `dst[i] = src[i] * 0.5`.
private def halveAll : F32IndexedProgram :=
  ⟨2, [("src", false), ("dst", true)],
    [.loop "i" 2 [.load "x" 0 (.var "i"), .store 1 (.var "i") (.div (.var "x") (.lit 2 0))]]⟩

#guard halveAll.checked
#guard halveAll.rewriteDivPow2.2 = ({}, 1)
#guard reprStr halveAll.rewriteDivPow2.1.body = reprStr
  [FIStmt.loop "i" 2 [.load "x" 0 (.var "i"), .store 1 (.var "i") (.mul (.var "x") (.lit 5 1))]]
#guard halveAll.rewriteDivPow2.1.run [[0x00000001, 0x80000003], [0, 0]] =
  halveAll.run [[0x00000001, 0x80000003], [0, 0]]

/-! ## In-place programs -/

/-- `ArrayProgram.rewrite`, kept if the rewritten program passes `inPlaceChecked` for the name
`state` of the array, and its record. Use `ArrayProgram.rewriteInPlace`. -/
def ArrayProgram.rewriteInPlaceCore (state : String) (p : ArrayProgram) : ArrayProgram × Log :=
  if p.rewrite.1.inPlaceChecked state then p.rewrite else (p, {})

/-- The rewritten program (`rewriteInPlaceCore`), as a definition of its own. -/
def ArrayProgram.rewrittenInPlace (state : String) (p : ArrayProgram) : ArrayProgram :=
  (p.rewriteInPlaceCore state).1

/-- The rewrite for the in-place lowering with the array named `state`: the rewritten
program, a constant applied to `p` (see `ArrayProgram.rewrite`), and its record. -/
def ArrayProgram.rewriteInPlace (state : String) (p : ArrayProgram) : ArrayProgram × Log :=
  (p.rewrittenInPlace state, (p.rewriteInPlaceCore state).2)

theorem ArrayProgram.rewriteInPlace_eval (state : String) (p : ArrayProgram) (args : List (BitVec 32)) :
    (p.rewriteInPlace state).1.eval args = p.eval args := by
  simp only [ArrayProgram.rewriteInPlace, ArrayProgram.rewrittenInPlace,
    ArrayProgram.rewriteInPlaceCore]
  split
  · exact ArrayProgram.rewrite_eval p args
  · rfl

theorem ArrayProgram.rewriteInPlace_inPlaceChecked (state : String) (p : ArrayProgram)
    (h : p.inPlaceChecked state = true) : (p.rewriteInPlace state).1.inPlaceChecked state = true := by
  simp only [ArrayProgram.rewriteInPlace, ArrayProgram.rewrittenInPlace,
    ArrayProgram.rewriteInPlaceCore]
  split
  · next hr => exact hr
  · exact h

/-- Composed with the checked in-place lowering: the Rust function leaves in the array the
words that the original program returns on the words of the array. -/
theorem ArrayProgram.rewriteInPlace_toRustInPlace?_run (name state : String) (p : ArrayProgram)
    (f : Rust.InPlaceFnDef) (hf : (p.rewriteInPlace state).1.toRustInPlace? name state = .ok f)
    (s : List (BitVec 32)) : f.run s = p.eval s := by
  rw [Ir.ArrayProgram.toRustInPlace?_run name state _ f hf, ArrayProgram.rewriteInPlace_eval]

/-- Composed with the checked in-place lowering: the WGSL function leaves in the array the
words that the original program returns on the words of the array. -/
theorem ArrayProgram.rewriteInPlace_toWgslInPlace?_run (name state : String) (p : ArrayProgram)
    (f : Wgsl.InPlaceFnDef) (hf : (p.rewriteInPlace state).1.toWgslInPlace? name state = .ok f)
    (s : List (BitVec 32)) : f.run s = p.eval s := by
  rw [Ir.ArrayProgram.toWgslInPlace?_run name state _ f hf, ArrayProgram.rewriteInPlace_eval]

/-! ## Shared subexpressions in a run of a `u32` indexed program -/

/-- The statement is part of a run: a declaration, a load or a store. -/
def IStmt.isRun : IStmt → Bool
  | .stmt (.decl ..) | .load .. | .store .. => true
  | _ => false

/-- The expressions of a statement of a run, in the order in which it evaluates them. -/
def IStmt.exprs : IStmt → List Expr
  | .stmt (.decl _ e) | .load _ e => [e]
  | .store e v => [e, v]
  | _ => []

/-- A statement of a run with every occurrence of `e` replaced by `x`; other statements are
unchanged. -/
def IStmt.replaceE (e x : Expr) : IStmt → IStmt
  | .stmt (.decl n r) => .stmt (.decl n (r.replace e x))
  | .load n r => .load n (r.replace e x)
  | .store r v => .store (r.replace e x) (v.replace e x)
  | s => s

mutual
/-- The statement declares, reads or assigns `t`, or is a scalar loop (which the check
rejects; it is treated as using every name). -/
def IStmt.uses (t : String) : IStmt → Bool
  | .stmt (.decl n e) | .stmt (.assign n e) | .load n e => n == t || e.reads t
  | .stmt (.loop ..) => true
  | .store e v => e.reads t || v.reads t
  | .loop i _ body => i == t || iUses t body

/-- Some statement `IStmt.uses` `t`. -/
def iUses (t : String) : List IStmt → Bool
  | [] => false
  | s :: ss => s.uses t || iUses t ss
end

/-- `e` can be shared under the name `t` at the head of the block `l`: the first statement is
part of a run and contains `e`, `e` occurs at least twice among the expressions of the run from
there on, `e` does not read `t`, no statement of the block from there on uses `t`, and no
statement of the run from there on declares a name that `e` reads. -/
def shareHere (e : Expr) (t : String) : List IStmt → Bool
  | [] => false
  | s :: ss =>
    let run := (s :: ss).takeWhile IStmt.isRun
    s.isRun && s.exprs.any (·.contains e) &&
      decide (2 ≤ ((run.flatMap IStmt.exprs).flatMap Expr.subterms).count e) &&
      !e.reads t && !iUses t (s :: ss) && run.all (fun s => s.declNames.all (!e.reads ·))

/-- `t = e` declared at the head of `l`, and `e` read from `t` in the run that follows. -/
def shareInsert (e : Expr) (t : String) (l : List IStmt) : List IStmt :=
  .stmt (.decl t e) ::
    ((l.takeWhile IStmt.isRun).map (IStmt.replaceE e (.var t)) ++ l.dropWhile IStmt.isRun)

mutual
/-- `e` shared under the name `t` at the first place of the block, or of a loop body in it,
where `shareHere` holds; `none` if there is none. -/
def iShare (e : Expr) (t : String) : List IStmt → Option (List IStmt)
  | [] => none
  | s :: ss =>
    if shareHere e t (s :: ss) then some (shareInsert e t (s :: ss))
    else match IStmt.shareIn e t s with
      | some s' => some (s' :: ss)
      | none => (iShare e t ss).map (s :: ·)

/-- `iShare` in the body of a loop. -/
def IStmt.shareIn (e : Expr) (t : String) : IStmt → Option IStmt
  | .loop i c body => (iShare e t body).map (.loop i c ·)
  | _ => none
end

/-! ### Environments with one more binding -/

/-- `x` is `y` with one more binding, of `t`, above the `N` innermost bindings, and the same
array. -/
def Ins (t : String) (N : Nat) (x y : Env × List (BitVec 32)) : Prop :=
  x.2 = y.2 ∧ ∃ a b mu v, x.1 = a ++ (t, mu, v) :: b ∧ y.1 = a ++ b ∧ b.length = N

theorem Env.lookup_ins {t m : String} {mu : Bool} {v : BitVec 32} (hm : m ≠ t) (b : Env) :
    ∀ a : Env, Env.lookup (a ++ (t, mu, v) :: b) m = Env.lookup (a ++ b) m
  | [] => by simp [Env.lookup, Ne.symm hm]
  | (k, mu', v') :: a => by
    simp only [List.cons_append, Env.lookup]
    split
    · rfl
    · exact Env.lookup_ins hm b a

theorem Ins.lookup {t : String} {N : Nat} {x y : Env × List (BitVec 32)} (h : Ins t N x y)
    {m : String} (hm : m ≠ t) : x.1.lookup m = y.1.lookup m := by
  obtain ⟨-, a, b, mu, v, hx, hy, -⟩ := h
  rw [hx, hy, Env.lookup_ins hm]

/-- An expression that does not read `t` has the same value on two environments that bind
every other name alike. -/
theorem Expr.eval_of_lookup_ne {t : String} {env' env : Env}
    (hl : ∀ m, m ≠ t → env'.lookup m = env.lookup m) :
    ∀ x : Expr, x.reads t = false → x.eval env' = x.eval env
  | .var n, h => by
    have hne : n ≠ t := fun h' => by simp [Expr.reads, h'] at h
    simp only [Expr.eval, hl n hne]
  | .lit _, _ => rfl
  | .xor a b, h | .and a b, h | .or a b, h | .add a b, h | .sub a b, h | .mul a b, h | .rem a b, h
  | .div a b, h | .shlBy a b, h | .shrBy a b, h => by
    simp only [Expr.reads, Bool.or_eq_false_iff] at h
    simp only [Expr.eval, Expr.eval_of_lookup_ne hl a h.1, Expr.eval_of_lookup_ne hl b h.2]
  | .not a, h | .shl a _, h | .shr a _, h | .rotl a _, h => by
    simp only [Expr.reads] at h
    simp only [Expr.eval, Expr.eval_of_lookup_ne hl a h]
  | .select _ a b c d, h => by
    simp only [Expr.reads, Bool.or_eq_false_iff] at h
    simp only [Expr.eval, Expr.eval_of_lookup_ne hl a h.1.1.1, Expr.eval_of_lookup_ne hl b h.1.1.2,
      Expr.eval_of_lookup_ne hl c h.1.2, Expr.eval_of_lookup_ne hl d h.2]

theorem Ins.eval {t : String} {N : Nat} {x y : Env × List (BitVec 32)} (h : Ins t N x y)
    {r : Expr} (hr : r.reads t = false) : r.eval x.1 = r.eval y.1 :=
  Expr.eval_of_lookup_ne (fun _ hm => h.lookup hm) r hr

theorem Env.length_set (n : String) (w : BitVec 32) : ∀ env : Env, (env.set n w).length = env.length
  | [] => rfl
  | (m, mu, v) :: env => by
    simp only [Env.set]
    split
    · rfl
    · simp [Env.length_set n w env]

theorem Env.set_ins {t n : String} {mu : Bool} {v w : BitVec 32} (hn : n ≠ t) :
    ∀ (a b : Env), ∃ a' b', (a ++ (t, mu, v) :: b).set n w = a' ++ (t, mu, v) :: b' ∧
      (a ++ b).set n w = a' ++ b' ∧ b'.length = b.length
  | [], b => ⟨[], b.set n w, by simp [Env.set, Ne.symm hn], rfl, Env.length_set n w b⟩
  | (k, mu', v') :: a, b => by
    by_cases hk : k = n
    · exact ⟨(k, mu', w) :: a, b, by simp [Env.set, hk], by simp [Env.set, hk], rfl⟩
    · obtain ⟨a', b', h1, h2, h3⟩ := Env.set_ins (mu := mu) (v := v) (w := w) hn a b
      exact ⟨(k, mu', v') :: a', b', by simp [Env.set, hk, h1], by simp [Env.set, hk, h2], h3⟩

theorem Ins.cons {t : String} {N : Nat} {x y : Env × List (BitVec 32)} (h : Ins t N x y)
    (p : String × Bool × BitVec 32) : Ins t N (p :: x.1, x.2) (p :: y.1, y.2) := by
  obtain ⟨h2, a, b, mu, v, hx, hy, hb⟩ := h
  exact ⟨h2, p :: a, b, mu, v, by rw [hx]; rfl, by rw [hy]; rfl, hb⟩

/-- At the end of a block, the scope of the block is dropped from both environments alike. -/
theorem Ins.dropScope {t : String} {N : Nat} {x y r' r : Env × List (BitVec 32)} (h : Ins t N x y)
    (hr : Ins t N r' r) (hl : y.1.length ≤ r.1.length) :
    Ins t N (Evidentc.dropScope x.1 r'.1, r'.2) (Evidentc.dropScope y.1 r.1, r.2) := by
  obtain ⟨-, a, b, mu, v, hx, hy, hb⟩ := h
  obtain ⟨h2, a2, b2, mu2, v2, hx2, hy2, hb2⟩ := hr
  have hk : a.length ≤ a2.length := by
    rw [hy, hy2, List.length_append, List.length_append] at hl
    omega
  refine ⟨h2, a2.drop (a2.length - a.length), b2, mu2, v2, ?_, ?_, hb2⟩
  · simp only [Evidentc.dropScope, hx, hx2, List.length_append, List.length_cons]
    rw [show a2.length + (b2.length + 1) - (a.length + (b.length + 1)) = a2.length - a.length by
      omega, List.drop_append_of_le_length (by omega)]
  · simp only [Evidentc.dropScope, hy, hy2, List.length_append]
    rw [show a2.length + b2.length - (a.length + b.length) = a2.length - a.length by omega,
      List.drop_append_of_le_length (by omega)]

/-- With one binding more above the `N` innermost ones, dropping down to at most `N` bindings
gives the same environment. -/
theorem Ins.dropScope_outer {t : String} {N : Nat} {x y : Env × List (BitVec 32)} (h : Ins t N x y)
    (outer : Env) (ho : outer.length ≤ N) : Evidentc.dropScope outer x.1 = Evidentc.dropScope outer y.1 := by
  obtain ⟨-, a, b, mu, v, hx, hy, hb⟩ := h
  simp only [Evidentc.dropScope, hx, hy, List.length_append, List.length_cons]
  rw [show a.length + (b.length + 1) - outer.length = (a ++ [(t, mu, v)]).length + (b.length - outer.length) by
      simp; omega,
    show a ++ (t, mu, v) :: b = (a ++ [(t, mu, v)]) ++ b by simp, List.drop_length_add_append,
    show a.length + b.length - outer.length = a.length + (b.length - outer.length) by omega,
    List.drop_length_add_append]

/-! ### Statements that do not use `t` keep `Ins` -/

theorem iUses_append (t : String) : ∀ (l₁ l₂ : List IStmt),
    iUses t (l₁ ++ l₂) = (iUses t l₁ || iUses t l₂)
  | [], _ => by simp [iUses]
  | s :: l₁, l₂ => by simp [iUses, iUses_append t l₁ l₂, Bool.or_assoc]

mutual
/-- A statement that does not use `t` runs alike on two states related by `Ins`. -/
theorem IStmt.exec_ins (o : Oob) {t : String} {N : Nat} : ∀ (s : IStmt) (x y : Env × List (BitVec 32)),
    s.uses t = false → Ins t N x y → Option.Rel (Ins t N) (s.exec o x) (s.exec o y)
  | .stmt (.decl n e), x, y, hu, h => by
    simp only [IStmt.uses, Bool.or_eq_false_iff] at hu
    simp only [IStmt.exec, Stmt.exec, h.eval hu.2, Option.bind_eq_bind]
    cases Expr.eval y.1 e with
    | none => exact .none
    | some w => exact .some (h.cons (n, true, w))
  | .stmt (.assign n e), x, y, hu, h => by
    simp only [IStmt.uses, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hu
    simp only [IStmt.exec, Stmt.exec, h.lookup hu.1, h.eval hu.2, Option.bind_eq_bind]
    cases Env.lookup y.1 n with
    | none => exact .none
    | some p =>
      obtain ⟨mu, _⟩ := p
      cases mu with
      | false => exact .none
      | true =>
        simp only [if_true, Option.bind_some]
        cases Expr.eval y.1 e with
        | none => exact .none
        | some w =>
          obtain ⟨h2, a, b, mu, v, hx, hy, hb⟩ := h
          obtain ⟨a', b', h1, h1', h3⟩ := Env.set_ins (mu := mu) (v := v) (w := w) hu.1 a b
          exact .some ⟨h2, a', b', mu, v, by simp [hx, h1], by simp [hy, h1'], h3 ▸ hb⟩
  | .stmt (.loop ..), _, _, hu, _ => by simp [IStmt.uses] at hu
  | .load n e, x, y, hu, h => by
    simp only [IStmt.uses, Bool.or_eq_false_iff] at hu
    simp only [IStmt.exec, h.eval hu.2, h.1, Option.bind_eq_bind]
    cases Expr.eval y.1 e with
    | none => exact .none
    | some k =>
      simp only [Option.bind_some]
      cases o.load y.2 k with
      | none => exact .none
      | some w => exact .some (by have := h.cons (n, false, w); rw [h.1] at this; exact this)
  | .store e v, x, y, hu, h => by
    simp only [IStmt.uses, Bool.or_eq_false_iff] at hu
    simp only [IStmt.exec, h.eval hu.1, h.eval hu.2, h.1, Option.bind_eq_bind]
    cases Expr.eval y.1 e with
    | none => exact .none
    | some k =>
      simp only [Option.bind_some]
      cases Expr.eval y.1 v with
      | none => exact .none
      | some w =>
        simp only [Option.bind_some]
        cases o.store y.2 k w with
        | none => exact .none
        | some arr => exact .some ⟨rfl, h.2⟩
  | .loop i c body, x, y, hu, h => by
    simp only [IStmt.uses, Bool.or_eq_false_iff] at hu
    rw [IStmt.exec_loop, IStmt.exec_loop]
    refine forRange_rel (Ins t N) _ _ (fun k a b hab => ?_) c x y h
    have hbody := execIStmts_ins o body _ _ hu.2 (hab.cons (i, false, BitVec.ofNat 32 k))
    simp only [iLoopIter]
    refine rel_map (rel_with hbody (P := fun _ => True) (fun _ _ => trivial)
      (fun r hr => execIStmts_ext o body _ r hr)) ?_
    intro r' r hrr
    obtain ⟨hr, -, d, r0, hd, hs⟩ := hrr
    have hl : b.1.length ≤ r.1.length := by
      rw [hd, List.length_append, Env.Same.length hs]
      simp
      omega
    exact Ins.dropScope hab hr hl

/-- Statements that do not use `t` run alike on two states related by `Ins`. -/
theorem execIStmts_ins (o : Oob) {t : String} {N : Nat} : ∀ (ss : List IStmt) (x y : Env × List (BitVec 32)),
    iUses t ss = false → Ins t N x y → Option.Rel (Ins t N) (execIStmts o x ss) (execIStmts o y ss)
  | [], _, _, _, h => .some h
  | s :: ss, x, y, hu, h => by
    simp only [iUses, Bool.or_eq_false_iff] at hu
    simp only [execIStmts, Option.bind_eq_bind]
    exact rel_bind (IStmt.exec_ins o s x y hu.1 h) fun x' y' h' => execIStmts_ins o ss x' y' hu.2 h'
end

/-! ### The run, with `e` read from `t` -/

theorem mem_takeWhile_imp {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: l, x, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · next hy =>
      rcases List.mem_cons.mp h with rfl | h
      · exact hy
      · exact mem_takeWhile_imp h
    · simp at h

/-- The statements of a run, with `e` read from `t`, run alike from a state with the binding of
`t` to the value of `e`, provided that they do not use `t` and declare no name that `e`
reads. -/
theorem execIStmts_replace (o : Oob) {e : Expr} {t : String} {N : Nat} {v : BitVec 32} :
    ∀ (run : List IStmt) (x y : Env × List (BitVec 32)), (∀ s ∈ run, s.isRun = true) →
      iUses t run = false → (∀ s ∈ run, ∀ n ∈ s.declNames, e.reads n = false) →
      Ins t N x y → (x.1.lookup t).map (·.2) = some v → e.eval y.1 = some v →
      Option.Rel (Ins t N) (execIStmts o x (run.map (IStmt.replaceE e (.var t)))) (execIStmts o y run)
  | [], _, _, _, _, _, h, _, _ => .some h
  | s :: run, x, y, hrun, hu, hd, h, ht, he => by
    simp only [iUses, Bool.or_eq_false_iff] at hu
    have hd' := hd s (List.mem_cons_self ..)
    have hl : ∀ m, m ≠ t → x.1.lookup m = y.1.lookup m := fun _ hm => h.lookup hm
    have ih := fun x' y' => execIStmts_replace (N := N) (v := v) o run x' y'
      (fun s' hs' => hrun s' (List.mem_cons_of_mem _ hs')) hu.2
      (fun s' hs' => hd s' (List.mem_cons_of_mem _ hs'))
    cases s with
    | stmt s =>
      cases s with
      | decl n r =>
        simp only [IStmt.uses, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hu
        have hen : e.reads n = false := hd' n (by simp [IStmt.declNames, Stmt.declNames])
        simp only [List.map_cons, IStmt.replaceE, execIStmts, IStmt.exec, Stmt.exec,
          Expr.eval_replace_of_lookup hl ht he r hu.1.2, Option.bind_eq_bind]
        cases Expr.eval y.1 r with
        | none => exact .none
        | some w =>
          exact ih _ _ (h.cons (n, true, w))
            (by simp [Env.lookup, hu.1.1, ht])
            (by rw [Expr.eval_cons_of_not_reads y.1 e hen]; exact he)
      | assign _ _ => simp [IStmt.isRun] at hrun
      | loop _ _ _ => simp [IStmt.isRun] at hrun
    | load n r =>
      simp only [IStmt.uses, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hu
      have hen : e.reads n = false := hd' n (by simp [IStmt.declNames])
      simp only [List.map_cons, IStmt.replaceE, execIStmts, IStmt.exec,
        Expr.eval_replace_of_lookup hl ht he r hu.1.2, h.1, Option.bind_eq_bind]
      cases Expr.eval y.1 r with
      | none => exact .none
      | some k =>
        simp only [Option.bind_some]
        cases o.load y.2 k with
        | none => exact .none
        | some w =>
          exact ih _ _ (by have := h.cons (n, false, w); rw [h.1] at this; exact this)
            (by simp [Env.lookup, hu.1.1, ht])
            (by rw [Expr.eval_cons_of_not_reads y.1 e hen]; exact he)
    | store r w =>
      simp only [IStmt.uses, Bool.or_eq_false_iff] at hu
      simp only [List.map_cons, IStmt.replaceE, execIStmts, IStmt.exec,
        Expr.eval_replace_of_lookup hl ht he r hu.1.1, Expr.eval_replace_of_lookup hl ht he w hu.1.2,
        h.1, Option.bind_eq_bind]
      cases Expr.eval y.1 r with
      | none => exact .none
      | some k =>
        simp only [Option.bind_some]
        cases Expr.eval y.1 w with
        | none => exact .none
        | some u =>
          simp only [Option.bind_some]
          cases o.store y.2 k u with
          | none => exact .none
          | some arr => exact ih _ _ ⟨rfl, h.2⟩ ht he
    | loop _ _ _ => simp [IStmt.isRun] at hrun

/-- A statement of a run that contains `e` has no value where `e` has none. -/
theorem IStmt.exec_eq_none_of_contains (o : Oob) {e : Expr} {st : Env × List (BitVec 32)}
    (he : e.eval st.1 = none) : ∀ s : IStmt, s.exprs.any (·.contains e) = true → s.exec o st = none
  | .stmt (.decl n r), h => by
    simp only [IStmt.exprs, List.any_cons, List.any_nil, Bool.or_false] at h
    simp [IStmt.exec, Stmt.exec, Expr.eval_eq_none_of_contains he r h]
  | .load n r, h => by
    simp only [IStmt.exprs, List.any_cons, List.any_nil, Bool.or_false] at h
    simp [IStmt.exec, Expr.eval_eq_none_of_contains he r h]
  | .store r w, h => by
    simp only [IStmt.exprs, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [IStmt.exec, Expr.eval_eq_none_of_contains he r h]
    · cases Expr.eval st.1 r <;> simp [IStmt.exec, Expr.eval_eq_none_of_contains he w h, *]
  | .stmt (.assign ..), h | .stmt (.loop ..), h | .loop .., h => by simp [IStmt.exprs] at h

/-- The block with `e` shared at its head runs as the block, with one more binding, of `t`,
above the bindings of the start. -/
theorem execIStmts_shareInsert (o : Oob) (e : Expr) (t : String) (l : List IStmt)
    (h : shareHere e t l = true) (st : Env × List (BitVec 32)) :
    Option.Rel (Ins t st.1.length) (execIStmts o st (shareInsert e t l)) (execIStmts o st l) := by
  cases l with
  | nil => simp [shareHere] at h
  | cons s ss =>
    simp only [shareHere, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨-, hc⟩, -⟩, het⟩, hu⟩, hd⟩ := h
    cases hv : e.eval st.1 with
    | none =>
      simp only [shareInsert, execIStmts, IStmt.exec, Stmt.exec, Option.bind_eq_bind, hv,
        Option.bind_none, Option.map_none, Option.bind_none]
      rw [IStmt.exec_eq_none_of_contains o hv s hc]
      exact .none
    | some v =>
      rw [← List.takeWhile_append_dropWhile (p := IStmt.isRun) (l := s :: ss)] at hu
      conv => rhs; rw [← List.takeWhile_append_dropWhile (p := IStmt.isRun) (l := s :: ss)]
      rw [iUses_append, Bool.or_eq_false_iff] at hu
      simp only [shareInsert, execIStmts, IStmt.exec, Stmt.exec, Option.bind_eq_bind, hv,
        Option.pure_def, Option.map_some, Option.bind_some, execIStmts_append]
      refine rel_bind (execIStmts_replace o _ _ _ (fun s hs => mem_takeWhile_imp hs) hu.1
        (fun s hs n hn => by simpa using hd s hs n hn)
        ⟨rfl, [], st.1, true, v, rfl, rfl, rfl⟩ (by simp [Env.lookup]) hv) ?_
      intro x y hxy
      exact execIStmts_ins o _ x y hu.2 hxy

/-! ### Sharing in a block and in loop bodies -/

/-- Two states with the same array whose environments agree once dropped to at most the
bindings of `st`. -/
def Agree (st x y : Env × List (BitVec 32)) : Prop :=
  x.2 = y.2 ∧ ∀ outer : Env, outer.length ≤ st.1.length → dropScope outer x.1 = dropScope outer y.1

theorem agree_refl (st : Env × List (BitVec 32)) :
    ∀ z : Option (Env × List (BitVec 32)), Option.Rel (Agree st) z z
  | none => .none
  | some _ => .some ⟨rfl, fun _ _ => rfl⟩

mutual
/-- Sharing in a block keeps its run: both have no value or both leave the same array, and
environments that agree once the block's own bindings are dropped. -/
theorem execIStmts_iShare (o : Oob) (e : Expr) (t : String) :
    ∀ (ss ss' : List IStmt), iShare e t ss = some ss' → ∀ st,
      Option.Rel (Agree st) (execIStmts o st ss') (execIStmts o st ss)
  | [], _, h, _ => by simp [iShare] at h
  | s :: ss, ss', h, st => by
    simp only [iShare] at h
    split at h
    · next hh =>
      cases h
      exact rel_mono (fun x y hxy => ⟨hxy.1, fun outer ho => hxy.dropScope_outer outer ho⟩)
        (execIStmts_shareInsert o e t (s :: ss) hh st)
    · split at h
      · next s' hs =>
        cases h
        simp only [execIStmts, IStmt.exec_shareIn o e t s s' hs st]
        exact agree_refl st _
      · cases hr : iShare e t ss with
        | none => simp [hr] at h
        | some ss'' =>
          simp only [hr, Option.map_some, Option.some.injEq] at h
          subst h
          simp only [execIStmts, Option.bind_eq_bind]
          cases hs : s.exec o st with
          | none => exact .none
          | some st' =>
            simp only [Option.bind_some]
            obtain ⟨d, r0, hd, hsame⟩ := IStmt.exec_ext o s st st' hs
            have hl : st.1.length ≤ st'.1.length := by
              rw [hd, List.length_append, Env.Same.length hsame]; omega
            exact rel_mono (fun x y hxy => ⟨hxy.1, fun outer ho => hxy.2 outer (by omega)⟩)
              (execIStmts_iShare o e t ss ss'' hr st')

/-- Sharing in a loop body keeps the run of the loop. -/
theorem IStmt.exec_shareIn (o : Oob) (e : Expr) (t : String) :
    ∀ (s s' : IStmt), s.shareIn e t = some s' → ∀ st, s'.exec o st = s.exec o st
  | .loop i c body, s', h, st => by
    simp only [IStmt.shareIn] at h
    cases hb : iShare e t body with
    | none => simp [hb] at h
    | some body' =>
      simp only [hb, Option.map_some, Option.some.injEq] at h
      subst h
      have hstep : ∀ k st', iLoopIter o i body' k st' = iLoopIter o i body k st' := by
        intro k st'
        simp only [iLoopIter]
        exact rel_map_eq (execIStmts_iShare o e t body body' hb _) fun x y hxy => by
          rw [hxy.2 st'.1 (by simp), hxy.1]
      rw [IStmt.exec_loop, IStmt.exec_loop]
      exact congrArg (fun step => forRange step c st) (funext fun k => funext fun st' => hstep k st')
  | .stmt _, _, h, _ | .load .., _, h, _ | .store .., _, h, _ => by simp [IStmt.shareIn] at h
end

/-- The program with `e` shared under the name `t` (`iShare`), if it applies. -/
def IndexedProgram.share (p : IndexedProgram) (e : Expr) (t : String) : Option IndexedProgram :=
  (iShare e t p.body).map (⟨p.len, ·⟩)

theorem IndexedProgram.runWith_share (o : Oob) (p q : IndexedProgram) (e : Expr) (t : String)
    (h : p.share e t = some q) (s : List (BitVec 32)) : q.runWith o s = p.runWith o s := by
  simp only [IndexedProgram.share] at h
  cases hb : iShare e t p.body with
  | none => simp [hb] at h
  | some b =>
    simp only [hb, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [IndexedProgram.runWith]
    split
    · exact rel_map_eq (execIStmts_iShare o e t p.body b hb ([], s)) fun x y hxy => hxy.1
    · rfl

/-! ### The pass -/

mutual
/-- The runs of the blocks inside a statement: those of a loop body. -/
def IStmt.runs : IStmt → List (List Expr)
  | .loop _ _ body => iRuns [] body
  | _ => []

/-- The expressions of every run of the block (`cur`: those of the run so far) and of the
blocks inside it, one list per run. -/
def iRuns (cur : List Expr) : List IStmt → List (List Expr)
  | [] => [cur]
  | s :: ss => if s.isRun then iRuns (cur ++ s.exprs) ss else cur :: (s.runs ++ iRuns [] ss)
end

/-- The non-leaf subexpressions that occur at least twice in the expressions of one run, each
once, largest first, and among those of the same size in the order of their first occurrence
(as `shareCandidates`). -/
def iShareCandidates (body : List IStmt) : List Expr :=
  let per := (iRuns [] body).flatMap fun es =>
    let all := es.flatMap Expr.subterms
    all.eraseDups.filter fun e => 2 ≤ all.count e
  (per.eraseDups.toArray.insertionSort (fun a b => b.ops < a.ops)).toList

/-- The number of non-leaf subexpressions of the runs: a bound on the number of sharings. -/
def iShareFuel (body : List IStmt) : Nat :=
  ((iRuns [] body).flatMap (·.flatMap Expr.subterms)).length

/-- The program with `e` shared under `t`, if it applies and the result passes
`stateChecked state`. -/
def IndexedProgram.shareChecked (state : String) (p : IndexedProgram) (t : String) (e : Expr) :
    Option IndexedProgram :=
  match p.share e t with
  | some q => if q.stateChecked state then some q else none
  | none => none

/-- Repeatedly share the first candidate (`iShareCandidates`) whose sharing applies and gives a
program that passes `stateChecked state`, binding the names `shareName k`,
`shareName (k + 1)`, ...; at most `fuel` times. Returns the program and the names bound. -/
def IndexedProgram.shareAll (state : String) (p : IndexedProgram) (k : Nat) :
    Nat → IndexedProgram × List String
  | 0 => (p, [])
  | fuel + 1 =>
    match (iShareCandidates p.body).findSome? (p.shareChecked state (shareName k)) with
    | some q =>
      let r := q.shareAll state (k + 1) fuel
      (r.1, shareName k :: r.2)
    | none => (p, [])

theorem findSome?_some {α β : Type} {f : α → Option β} {b : β} :
    ∀ {l : List α}, l.findSome? f = some b → ∃ a, f a = some b
  | [], h => by simp at h
  | a :: l, h => by
    simp only [List.findSome?] at h
    split at h
    · next b' hb => cases h; exact ⟨a, hb⟩
    · exact findSome?_some h

theorem IndexedProgram.shareChecked_some {state t : String} {p q : IndexedProgram} {e : Expr}
    (h : p.shareChecked state t e = some q) : p.share e t = some q ∧ q.stateChecked state = true := by
  simp only [IndexedProgram.shareChecked] at h
  split at h
  · next q' hq =>
    split at h
    · next hc => cases h; exact ⟨hq, hc⟩
    · cases h
  · cases h

theorem IndexedProgram.runWith_shareAll (o : Oob) (state : String) (s : List (BitVec 32)) :
    ∀ (fuel : Nat) (p : IndexedProgram) (k : Nat), (p.shareAll state k fuel).1.runWith o s = p.runWith o s
  | 0, _, _ => rfl
  | fuel + 1, p, k => by
    simp only [IndexedProgram.shareAll]
    split
    · next q hq =>
      obtain ⟨e, he⟩ := findSome?_some hq
      rw [IndexedProgram.runWith_shareAll o state s fuel q,
        IndexedProgram.runWith_share o p q e _ (IndexedProgram.shareChecked_some he).1]
    · rfl

theorem IndexedProgram.stateChecked_shareAll (state : String) :
    ∀ (fuel : Nat) (p : IndexedProgram) (k : Nat), p.stateChecked state = true →
      (p.shareAll state k fuel).1.stateChecked state = true
  | 0, _, _, h => h
  | fuel + 1, p, k, h => by
    simp only [IndexedProgram.shareAll]
    split
    · next q hq =>
      obtain ⟨e, he⟩ := findSome?_some hq
      exact IndexedProgram.stateChecked_shareAll state fuel q _ (IndexedProgram.shareChecked_some he).2
    · exact h

/-! ### The rewrite of a `u32` indexed program -/

/-- The rewrite for the lowerings with the array named `state`, and its record, computed
together: folding, kept if the result passes `stateChecked state`, then sharing (`shareAll`).
The record lists the bound names in the order of their declarations in the rewritten body
(`iDeclNames`), which is the order of the lowered code. Use `IndexedProgram.rewrite`. -/
def IndexedProgram.rewriteCore (state : String) (p : IndexedProgram) : IndexedProgram × Log :=
  let (p1, n) := if p.foldConstants.stateChecked state then (p.foldConstants, iFoldStmtsCount p.body)
    else (p, 0)
  let r := p1.shareAll state 0 (iShareFuel p1.body)
  (r.1, ⟨n, (iDeclNames r.1.body).filter r.2.contains, 0⟩)

/-- The rewritten program (`rewriteCore`), as a definition of its own: see `rewrite`. -/
def IndexedProgram.rewritten (state : String) (p : IndexedProgram) : IndexedProgram :=
  (p.rewriteCore state).1

/-- The rewrite (`rewriteCore`): the rewritten program, a constant applied to `p`, so that a
program named by `def q := (p.rewrite state).1` unfolds to `(p.rewrite state).1` in a few steps
and a theorem about it is checked without evaluating the rewrite (see `ArrayProgram.rewrite`),
and the record of what it applied. -/
def IndexedProgram.rewrite (state : String) (p : IndexedProgram) : IndexedProgram × Log :=
  (p.rewritten state, (p.rewriteCore state).2)

/-- The rewritten program leaves the same words in every array, under every behavior out of
range. -/
theorem IndexedProgram.rewrite_runWith (o : Oob) (state : String) (p : IndexedProgram)
    (s : List (BitVec 32)) : (p.rewrite state).1.runWith o s = p.runWith o s := by
  simp only [IndexedProgram.rewrite, IndexedProgram.rewritten, IndexedProgram.rewriteCore]
  split
  · rw [IndexedProgram.runWith_shareAll, IndexedProgram.runWith_foldConstants]
  · rw [IndexedProgram.runWith_shareAll]

theorem IndexedProgram.rewrite_run (state : String) (p : IndexedProgram) (s : List (BitVec 32)) :
    (p.rewrite state).1.run s = p.run s :=
  IndexedProgram.rewrite_runWith Oob.trap state p s

/-- A program that passes `stateChecked state` still does after the rewrite. -/
theorem IndexedProgram.rewrite_stateChecked (state : String) (p : IndexedProgram)
    (h : p.stateChecked state = true) : (p.rewrite state).1.stateChecked state = true := by
  simp only [IndexedProgram.rewrite, IndexedProgram.rewritten, IndexedProgram.rewriteCore]
  split
  · next hf => exact IndexedProgram.stateChecked_shareAll state _ _ _ hf
  · exact IndexedProgram.stateChecked_shareAll state _ _ _ h

/-- Composed with the checked lowering: the Rust function lowered from the rewritten program
leaves in the array the words that the original program leaves. -/
theorem IndexedProgram.rewrite_toRust?_run (name state : String) (p : IndexedProgram)
    (f : Rust.IndexedFnDef) (hf : (p.rewrite state).1.toRust? name state = .ok f)
    (s : List (BitVec 32)) : f.run s = p.run s := by
  rw [Ir.IndexedProgram.toRust?_run name state _ f hf, IndexedProgram.rewrite_run]

/-- Composed with the checked lowering: the WGSL function lowered from the rewritten program
leaves in the array the words that the original program leaves, for every behavior out of
range. -/
theorem IndexedProgram.rewrite_toWgsl?_run (name state : String) (p : IndexedProgram)
    (f : Wgsl.IndexedFnDef) (hf : (p.rewrite state).1.toWgsl? name state = .ok f) (o : Oob)
    (s : List (BitVec 32)) : f.run o s = p.run s := by
  rw [Ir.IndexedProgram.toWgsl?_run name state _ f hf, IndexedProgram.rewrite_run]

/-- What the record of an indexed program means, written into the manifest. -/
def IndexedProgram.rewriteNote : String :=
  "rewrites applied before lowering (Evidentc.Ir.IndexedRewrite), each proven to keep the words that the program leaves in the array, under every behavior of an access out of range (Evidentc.Ir.IndexedProgram.rewrite_runWith): fold_constants, the operations whose operands are all literals replaced by the literal of their value; share_subexpression, the subexpressions that occur more than once in a run of declarations, loads and stores of one block computed once, by a declaration of the names in bound, listed in the order of their declarations; loads are never merged"

/-! ## Checks on small programs -/

/-- Equal printed forms (`IStmt` has no decidable equality). -/
private def sameRepr {α : Type} [Repr α] (a b : α) : Bool := reprStr a == reprStr b

-- Folding in an indexed program, including a loop body.
#guard sameRepr
  ((IndexedProgram.mk 2 [.loop "i" 2 [.store (.var "i") (.xor (.lit 5) (.lit 3))]]).rewrite "state")
  ((⟨2, [.loop "i" 2 [.store (.var "i") (.lit 6)]]⟩ : IndexedProgram), (⟨1, [], 0⟩ : Log))

-- Sharing an index in a loop body: `i + 1` is read by a load and a store of one run; it is
-- computed once, and the index `cse_0` is in range by the bound that the check records for it.
private def shiftLeft : IndexedProgram :=
  ⟨4, [.loop "i" 3 [.load "x" (.add (.var "i") (.lit 1)), .store (.var "i") (.var "x"),
    .store (.add (.var "i") (.lit 1)) (.lit 0)]]⟩

#guard shiftLeft.stateChecked "state"
#guard sameRepr (shiftLeft.rewrite "state").1.body
  [IStmt.loop "i" 3 [.stmt (.decl "cse_0" (.add (.var "i") (.lit 1))), .load "x" (.var "cse_0"),
    .store (.var "i") (.var "x"), .store (.var "cse_0") (.lit 0)]]
#guard (shiftLeft.rewrite "state").2 = ⟨0, ["cse_0"], 0⟩
#guard (shiftLeft.rewrite "state").1.stateChecked "state"
#guard [[1, 2, 3, 4], [0, 0, 0, 0], [0xFFFFFFFF, 7, 9, 11]].all fun s =>
  (shiftLeft.rewrite "state").1.run s = shiftLeft.run s

-- The name of the array is not bound: with the array named `cse_0`, the sharing would declare
-- it, and the program is left as it was.
#guard (shiftLeft.rewrite "cse_0").2 = ⟨0, [], 0⟩

-- An assignment ends a run: `i + 1` is read before and after `y = x`, in two runs; it occurs
-- once in each, so nothing is shared.
private def twoRuns : IndexedProgram :=
  ⟨4, [.stmt (.decl "y" (.lit 0)), .loop "i" 3 [.load "x" (.add (.var "i") (.lit 1)),
    .stmt (.assign "y" (.xor (.var "x") (.var "y"))), .store (.add (.var "i") (.lit 1)) (.var "y")]]⟩

#guard twoRuns.stateChecked "state"
#guard (twoRuns.rewrite "state").2 = ⟨0, [], 0⟩

-- A bound recorded in a run is dropped at its end: `k` declared before an assignment does not
-- bound an index after it, so the program is rejected (as `state[k]` with no recorded bound).
#guard (IndexedProgram.mk 4 [.loop "i" 3 [.stmt (.decl "k" (.add (.var "i") (.lit 1))),
  .load "x" (.var "k"), .stmt (.decl "y" (.var "x")), .stmt (.assign "y" (.var "k")),
  .store (.var "k") (.var "y")]]).checked = false
#guard (IndexedProgram.mk 4 [.loop "i" 3 [.stmt (.decl "k" (.add (.var "i") (.lit 1))),
  .load "x" (.var "k"), .store (.var "k") (.var "x")]]).checked

-- In-place: a name bound by sharing that is the name of the array is not kept.
private def twiceInPlace : ArrayProgram :=
  ⟨["a", "b"], [], [.xor (.mul (.var "a") (.lit 5)) (.var "b"), .rotl (.mul (.var "a") (.lit 5)) 7]⟩

#guard twiceInPlace.inPlaceChecked "state" && twiceInPlace.inPlaceChecked "cse_0"
#guard (twiceInPlace.rewriteInPlace "state").2 = ⟨0, ["cse_0"], 0⟩
#guard (twiceInPlace.rewriteInPlace "cse_0") = (twiceInPlace, {})

-- `f32` indexed: an index of literals is folded.
#guard (F32IndexedProgram.mk 4 [("src", false), ("dst", true)]
    [.load "x" 0 (.add (.lit 1) (.lit 2)), .store 1 (.lit 0) (.var "x")]).rewrite.2 = ⟨1, [], 0⟩

/-! ## Negative controls

The theorems above are what makes the rewrites sound; these checks show that the samples
tell wrong rules apart. A test on samples is not a proof. -/

/-- Wrong: a load of the same index as an earlier load reads the earlier load's name, even
across a store to that index. The IR never merges loads (sharing replaces expressions, which
do not read the array). -/
private def mergeLoads : List IStmt → List IStmt
  | .load n e :: ss =>
    .load n e :: ss.map fun
      | .load m e' => if e' = e then .stmt (.decl m (.var n)) else .load m e'
      | s => s
  | ss => ss

private def readWriteRead : IndexedProgram :=
  ⟨2, [.load "a" (.lit 0), .store (.lit 0) (.add (.var "a") (.lit 1)), .load "b" (.lit 0),
    .store (.lit 1) (.var "b")]⟩

#guard readWriteRead.stateChecked "state"
#guard (IndexedProgram.mk 2 (mergeLoads readWriteRead.body)).run [5, 0] ≠ readWriteRead.run [5, 0]
#guard (readWriteRead.rewrite "state").1.run [5, 0] = readWriteRead.run [5, 0]

/-- Wrong: sharing past the end of a run, into the statements after an assignment that changes
what the expression reads. -/
private def assignedLater : IndexedProgram :=
  ⟨2, [.stmt (.decl "y" (.lit 0)), .store (.lit 0) (.add (.var "y") (.lit 1)),
    .stmt (.assign "y" (.lit 1)), .store (.lit 1) (.add (.var "y") (.lit 1))]⟩

private def shareAcross : IndexedProgram :=
  ⟨2, [.stmt (.decl "y" (.lit 0)), .stmt (.decl "cse_0" (.add (.var "y") (.lit 1))),
    .store (.lit 0) (.var "cse_0"), .stmt (.assign "y" (.lit 1)), .store (.lit 1) (.var "cse_0")]⟩

#guard shareAcross.run [0, 0] ≠ assignedLater.run [0, 0]
#guard (assignedLater.rewrite "state").1.run [0, 0] = assignedLater.run [0, 0]

end Evidentc.Ir
