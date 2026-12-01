import Evidentc.Ir
import Evidentc.Target.Rust

/-!
# Lowering the straight-line IR to the Rust AST

A program becomes one Rust function (`Evidentc.Rust.U32FnDef`):

```
pub fn NAME(p1: u32, p2: u32) -> u32 {
    let mut v = e;   -- Ir.Stmt.decl
    v = e;           -- Ir.Stmt.assign
    result
}
```

`^`, `<<` and `>>` map to the same Rust operator, `+` and `*` to the method calls
`a.wrapping_add(b)` and `a.wrapping_mul(b)`, a rotation to `a.rotate_left(k)`, a literal
to its value, and a shift or rotation amount `k` to the integer literal `k`. The checked
lowering requires the left operand of `+`, `*` and a rotation to read a variable, so the
receiver of every method call has type `u32` (see `Ir.Expr.checked`).

`Ir.Program.toRust_eval` proves that, for every checked program and every list of
arguments, the Rust AST returns what the IR program returns (both `none` included).
`Ir.Program.toRust?` is the checked lowering the generator uses; `toRust?_eval` is the
same statement for its output, and `toRust?_ok_iff` says when it succeeds.
-/

namespace Evidentc

def Ir.Expr.toRust : Ir.Expr → Rust.Expr
  | .var n => .var n
  | .lit v => .lit v.toNat
  | .xor a b => .bin .xor a.toRust b.toRust
  | .shl a k => .bin .shl a.toRust (.lit k)
  | .shr a k => .bin .shr a.toRust (.lit k)
  | .add a b => .method .wrappingAdd a.toRust b.toRust
  | .mul a b => .method .wrappingMul a.toRust b.toRust
  | .rotl a k => .method .rotateLeft a.toRust (.lit k)

def Ir.Stmt.toRust : Ir.Stmt → Rust.Stmt
  | .decl n e => .letMut n e.toRust
  | .assign n e => .assign n e.toRust

def Ir.Program.toRust (name : String) (p : Ir.Program) : Rust.U32FnDef where
  name := name
  params := p.params
  body := p.body.map Ir.Stmt.toRust
  result := p.result.toRust

theorem Ir.lookup_toRust (env : Rust.Env) (n : String) :
    Rust.Env.lookup env n = Ir.Env.lookup env n := by
  induction env with
  | nil => rfl
  | cons b env ih =>
    obtain ⟨m, mu, v⟩ := b
    simp only [Rust.Env.lookup, Ir.Env.lookup, ih]

theorem Ir.set_toRust (env : Rust.Env) (n : String) (w : BitVec 32) :
    Rust.Env.set env n w = Ir.Env.set env n w := by
  induction env with
  | nil => rfl
  | cons b env ih =>
    obtain ⟨m, mu, v⟩ := b
    simp only [Rust.Env.set, Ir.Env.set, ih]

theorem Ir.Expr.hasVar_toRust : ∀ e : Ir.Expr, e.toRust.hasVar = e.hasVar
  | .var _ | .lit _ => rfl
  | .xor a b | .add a b | .mul a b => by
    simp only [Ir.Expr.toRust, Rust.Expr.hasVar, Ir.Expr.hasVar, a.hasVar_toRust, b.hasVar_toRust]
  | .shl a _ | .shr a _ | .rotl a _ => by
    simp only [Ir.Expr.toRust, Rust.Expr.hasVar, Ir.Expr.hasVar, a.hasVar_toRust, Bool.or_false]

theorem Ir.Expr.toRust_eval (env : Ir.Env) :
    ∀ e : Ir.Expr, e.checked = true → Rust.Expr.eval env e.toRust = Ir.Expr.eval env e
  | .var n, _ => by
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, Ir.lookup_toRust]
  | .lit v, _ => by
    simp [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, v.isLt]
  | .xor a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h.1,
      b.toRust_eval env h.2, Rust.BinOp.apply]
    rfl
  | .shl a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1 (by decide)
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h.2, hk,
      if_true, Rust.BinOp.apply]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x <<< (BitVec.ofNat 32 k).toNat)
        else none) = some (x <<< k)
      rw [Ir.shiftAmount k h.1.1, if_pos h.1.1]
  | .shr a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1 (by decide)
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h.2, hk,
      if_true, Rust.BinOp.apply]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x >>> (BitVec.ofNat 32 k).toNat)
        else none) = some (x >>> k)
      rw [Ir.shiftAmount k h.1.1, if_pos h.1.1]
  | .add a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.hasVar_toRust, h.1.1, if_true,
      a.toRust_eval env h.1.2, b.toRust_eval env h.2, Rust.Method.apply]
    rfl
  | .mul a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.hasVar_toRust, h.1.1, if_true,
      a.toRust_eval env h.1.2, b.toRust_eval env h.2, Rust.Method.apply]
    rfl
  | .rotl a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1.2 (by decide)
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.hasVar_toRust, h.1.2, if_true,
      a.toRust_eval env h.2, hk]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x.rotateLeft (BitVec.ofNat 32 k).toNat)
        else none) = some (x.rotateLeft k)
      rw [Ir.shiftAmount k h.1.1.2, if_pos h.1.1.2]

theorem Ir.Stmt.toRust_exec (env : Ir.Env) (s : Ir.Stmt) (h : s.expr.checked = true) :
    Rust.Stmt.exec env s.toRust = Ir.Stmt.exec env s := by
  cases s with
  | decl n e =>
    simp only [Ir.Stmt.toRust, Rust.Stmt.exec, Ir.Stmt.exec, e.toRust_eval env h]
  | assign n e =>
    simp only [Ir.Stmt.toRust, Rust.Stmt.exec, Ir.Stmt.exec, e.toRust_eval env h,
      Ir.lookup_toRust, Ir.set_toRust]

theorem Ir.execStmts_toRust (ss : List Ir.Stmt) (h : ∀ s ∈ ss, s.expr.checked = true)
    (env : Ir.Env) : Rust.execStmts env (ss.map Ir.Stmt.toRust) = Ir.execStmts env ss := by
  induction ss generalizing env with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, Rust.execStmts, Ir.execStmts,
      Ir.Stmt.toRust_exec env s (h s (List.mem_cons_self ..))]
    cases Ir.Stmt.exec env s with
    | none => rfl
    | some env' => exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) env'

/-- For every checked program and every list of arguments, the Rust AST returns what the
IR program returns. -/
theorem Ir.Program.toRust_eval (name : String) (p : Ir.Program) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.toRust name).eval args = p.eval args := by
  simp only [Ir.Program.checked, Bool.and_eq_true, List.all_eq_true] at h
  simp only [Rust.U32FnDef.eval, Ir.Program.eval, Ir.Program.toRust]
  split
  · show (Rust.execStmts (Ir.paramEnv p.params args) _ >>= _) = _
    rw [Ir.execStmts_toRust _ h.1]
    cases Ir.execStmts (Ir.paramEnv p.params args) p.body with
    | none => rfl
    | some env => exact p.result.toRust_eval env h.2
  · rfl

/-- The checked lowering: refuses a program that is not `Ir.Program.checked`: one with a
shift of 32 or more, a rotation by 0 or by 32 or more, or a shift, rotation, `+` or `*`
whose left operand reads no variable. -/
def Ir.Program.toRust? (name : String) (p : Ir.Program) : Except String Rust.U32FnDef :=
  if p.checked then .ok (p.toRust name)
  else .error Ir.Program.uncheckedMessage

/-- Whenever the checked lowering succeeds, the Rust AST returns what the IR program
returns, on every list of arguments. -/
theorem Ir.Program.toRust?_eval (name : String) (p : Ir.Program) (f : Rust.U32FnDef)
    (hf : p.toRust? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args := by
  unfold Ir.Program.toRust? at hf
  split at hf
  · next h =>
    cases hf
    exact p.toRust_eval name h args
  · cases hf

/-- The checked lowering succeeds exactly on checked programs. -/
theorem Ir.Program.toRust?_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, p.toRust? name = .ok f) ↔ p.checked = true := by
  unfold Ir.Program.toRust?
  constructor
  · intro ⟨f, hf⟩
    split at hf
    · assumption
    · cases hf
  · intro h
    rw [if_pos h]
    exact ⟨_, rfl⟩

end Evidentc
