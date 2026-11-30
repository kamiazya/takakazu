import Evidentc.Ir
import Evidentc.Target.Wgsl

/-!
# Lowering the straight-line IR to the WGSL AST

A program becomes one WGSL function (`Evidentc.Wgsl.U32FnDef`):

```
fn NAME(p1: u32, p2: u32) -> u32 {
    var v = e;   -- Ir.Stmt.decl
    v = e;       -- Ir.Stmt.assign
    return result;
}
```

Every operator maps to the same WGSL operator, a literal to a `u32` literal such as
`65535u`, and a shift amount `k` to the `u32` literal `ku`. The checked lowering also
requires the left operand of every shift to read a variable, so no shift is a
const-expression (see `Ir.Expr.checked`).

`Ir.Program.toWgsl_eval` proves that, for every checked program and every list of
arguments, the WGSL AST returns what the IR program returns (both `none` included).
`Ir.Program.toWgsl?` is the checked lowering the generator uses; `toWgsl?_eval` is the
same statement for its output, and `toWgsl?_ok_iff` says when it succeeds.
-/

namespace Evidentc

def Ir.Expr.toWgsl : Ir.Expr → Wgsl.Expr
  | .var n => .var n
  | .lit v => .lit v.toNat
  | .xor a b => .bin .xor a.toWgsl b.toWgsl
  | .shl a k => .bin .shl a.toWgsl (.lit k)
  | .shr a k => .bin .shr a.toWgsl (.lit k)

def Ir.Stmt.toWgsl : Ir.Stmt → Wgsl.Stmt
  | .decl n e => .varDecl n e.toWgsl
  | .assign n e => .assign n e.toWgsl

def Ir.Program.toWgsl (name : String) (p : Ir.Program) : Wgsl.U32FnDef where
  name := name
  params := p.params
  body := p.body.map Ir.Stmt.toWgsl
  result := p.result.toWgsl

theorem Ir.lookup_toWgsl (env : Wgsl.Env) (n : String) :
    Wgsl.Env.lookup env n = Ir.Env.lookup env n := by
  induction env with
  | nil => rfl
  | cons b env ih =>
    obtain ⟨m, mu, v⟩ := b
    simp only [Wgsl.Env.lookup, Ir.Env.lookup, ih]

theorem Ir.set_toWgsl (env : Wgsl.Env) (n : String) (w : BitVec 32) :
    Wgsl.Env.set env n w = Ir.Env.set env n w := by
  induction env with
  | nil => rfl
  | cons b env ih =>
    obtain ⟨m, mu, v⟩ := b
    simp only [Wgsl.Env.set, Ir.Env.set, ih]

theorem Ir.Expr.toWgsl_eval (env : Ir.Env) :
    ∀ e : Ir.Expr, e.checked = true → Wgsl.Expr.eval env e.toWgsl = Ir.Expr.eval env e
  | .var n, _ => by
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, Ir.lookup_toWgsl]
  | .lit v, _ => by
    simp [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, v.isLt]
  | .xor a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, a.toWgsl_eval env h.1,
      b.toWgsl_eval env h.2, Wgsl.BinOp.apply]
    rfl
  | .shl a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1 (by decide)
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, a.toWgsl_eval env h.2, hk,
      if_true, Wgsl.BinOp.apply]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x <<< (BitVec.ofNat 32 k).toNat)
        else none) = some (x <<< k)
      rw [Ir.shiftAmount k h.1.1, if_pos h.1.1]
  | .shr a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1 (by decide)
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, a.toWgsl_eval env h.2, hk,
      if_true, Wgsl.BinOp.apply]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x >>> (BitVec.ofNat 32 k).toNat)
        else none) = some (x >>> k)
      rw [Ir.shiftAmount k h.1.1, if_pos h.1.1]

theorem Ir.Stmt.toWgsl_exec (env : Ir.Env) (s : Ir.Stmt) (h : s.expr.checked = true) :
    Wgsl.Stmt.exec env s.toWgsl = Ir.Stmt.exec env s := by
  cases s with
  | decl n e =>
    simp only [Ir.Stmt.toWgsl, Wgsl.Stmt.exec, Ir.Stmt.exec, e.toWgsl_eval env h]
  | assign n e =>
    simp only [Ir.Stmt.toWgsl, Wgsl.Stmt.exec, Ir.Stmt.exec, e.toWgsl_eval env h,
      Ir.lookup_toWgsl, Ir.set_toWgsl]

theorem Ir.execStmts_toWgsl (ss : List Ir.Stmt) (h : ∀ s ∈ ss, s.expr.checked = true)
    (env : Ir.Env) : Wgsl.execStmts env (ss.map Ir.Stmt.toWgsl) = Ir.execStmts env ss := by
  induction ss generalizing env with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, Wgsl.execStmts, Ir.execStmts,
      Ir.Stmt.toWgsl_exec env s (h s (List.mem_cons_self ..))]
    cases Ir.Stmt.exec env s with
    | none => rfl
    | some env' => exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) env'

/-- For every checked program and every list of arguments, the WGSL AST returns what the
IR program returns. -/
theorem Ir.Program.toWgsl_eval (name : String) (p : Ir.Program) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.toWgsl name).eval args = p.eval args := by
  simp only [Ir.Program.checked, Bool.and_eq_true, List.all_eq_true] at h
  simp only [Wgsl.U32FnDef.eval, Ir.Program.eval, Ir.Program.toWgsl]
  split
  · show (Wgsl.execStmts (Ir.paramEnv p.params args) _ >>= _) = _
    rw [Ir.execStmts_toWgsl _ h.1]
    cases Ir.execStmts (Ir.paramEnv p.params args) p.body with
    | none => rfl
    | some env => exact p.result.toWgsl_eval env h.2
  · rfl

/-- The checked lowering: refuses a program with a shift of 32 or more, or with a shift
whose left operand reads no variable. -/
def Ir.Program.toWgsl? (name : String) (p : Ir.Program) : Except String Wgsl.U32FnDef :=
  if p.checked then .ok (p.toWgsl name)
  else .error "a shift amount is 32 or more, or a shift has no variable operand"

/-- Whenever the checked lowering succeeds, the WGSL AST returns what the IR program
returns, on every list of arguments. -/
theorem Ir.Program.toWgsl?_eval (name : String) (p : Ir.Program) (f : Wgsl.U32FnDef)
    (hf : p.toWgsl? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args := by
  unfold Ir.Program.toWgsl? at hf
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_eval name h args
  · cases hf

/-- The checked lowering succeeds exactly on checked programs. -/
theorem Ir.Program.toWgsl?_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, p.toWgsl? name = .ok f) ↔ p.checked = true := by
  unfold Ir.Program.toWgsl?
  constructor
  · intro ⟨f, hf⟩
    split at hf
    · assumption
    · cases hf
  · intro h
    rw [if_pos h]
    exact ⟨_, rfl⟩

end Evidentc
