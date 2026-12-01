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

`^`, `<<`, `>>`, `+` and `*` map to the same WGSL operator (on `u32`, `+` and `*` wrap),
a literal to a `u32` literal such as `65535u`, and a shift amount `k` to the `u32`
literal `ku`. WGSL has no rotation operator; a rotation of `a` left by `k` becomes
`(a << ku) ^ (a >> (32 - k)u)`, which equals it when `0 < k < 32`
(`Ir.rotateLeft_eq_xor`). The checked lowering also requires the left operand of every
shift, rotation, `+` and `*` to read a variable, so none of them is a const-expression
(see `Ir.Expr.checked`). `Ir.Program.toWgsl_noConstArith` proves this for every checked
program (`Evidentc.Wgsl.U32FnDef.noConstArith`): every `+` and `*` of the WGSL AST has an
operand that reads a variable, so no overflow of a const-expression can arise, and `+` and
`*` wrap at run time. A `+` or `*` of two const-expressions also has no value under
`Evidentc.Wgsl.Expr.eval`.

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
  | .add a b => .bin .add a.toWgsl b.toWgsl
  | .mul a b => .bin .mul a.toWgsl b.toWgsl
  | .rotl a k => .bin .xor (.bin .shl a.toWgsl (.lit k)) (.bin .shr a.toWgsl (.lit (32 - k)))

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

theorem Ir.Expr.hasVar_toWgsl : ∀ e : Ir.Expr, e.toWgsl.hasVar = e.hasVar
  | .var _ | .lit _ => rfl
  | .xor a b | .add a b | .mul a b => by
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.hasVar, Ir.Expr.hasVar, a.hasVar_toWgsl, b.hasVar_toWgsl]
  | .shl a _ | .shr a _ => by
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.hasVar, Ir.Expr.hasVar, a.hasVar_toWgsl, Bool.or_false]
  | .rotl a _ => by
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.hasVar, Ir.Expr.hasVar, a.hasVar_toWgsl, Bool.or_false,
      Bool.or_self]

theorem Ir.Expr.toWgsl_eval (env : Ir.Env) :
    ∀ e : Ir.Expr, e.checked = true → Wgsl.Expr.eval env e.toWgsl = Ir.Expr.eval env e
  | .var n, _ => by
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, Ir.lookup_toWgsl]
  | .lit v, _ => by
    simp [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, v.isLt]
  | .xor a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h.1,
      b.toWgsl_eval env h.2, Wgsl.BinOp.apply]
    rfl
  | .shl a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1 (by decide)
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h.2, hk, if_true,
      Wgsl.BinOp.apply]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x <<< (BitVec.ofNat 32 k).toNat)
        else none) = some (x <<< k)
      rw [Ir.shiftAmount k h.1.1, if_pos h.1.1]
  | .shr a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1 (by decide)
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h.2, hk, if_true,
      Wgsl.BinOp.apply]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x >>> (BitVec.ofNat 32 k).toNat)
        else none) = some (x >>> k)
      rw [Ir.shiftAmount k h.1.1, if_pos h.1.1]
  | .add a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, a.hasVar_toWgsl, h.1.1, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, Ir.Expr.eval,
      a.toWgsl_eval env h.1.2, b.toWgsl_eval env h.2, Wgsl.BinOp.apply]
    rfl
  | .mul a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, a.hasVar_toWgsl, h.1.1, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, Ir.Expr.eval,
      a.toWgsl_eval env h.1.2, b.toWgsl_eval env h.2, Wgsl.BinOp.apply]
    rfl
  | .rotl a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1.2 (by decide)
    have hk' : 32 - k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le 32 k) (by decide)
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h.2, hk, hk', if_true]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (do
          let l ← Wgsl.BinOp.apply .shl x (BitVec.ofNat 32 k)
          let r ← Wgsl.BinOp.apply .shr x (BitVec.ofNat 32 (32 - k))
          Wgsl.BinOp.apply .xor l r) = some (x.rotateLeft k)
      have hs : 32 - k < 32 := by omega
      simp only [Wgsl.BinOp.apply, Ir.shiftAmount k h.1.1.2, Ir.shiftAmount (32 - k) hs,
        if_pos h.1.1.2, if_pos hs, Option.bind_eq_bind, Option.some_bind,
        Ir.rotateLeft_eq_xor x k h.1.1.2]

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

/-- In the lowering of a checked expression, no `+` or `*` is a const-expression. -/
theorem Ir.Expr.toWgsl_noConstArith :
    ∀ e : Ir.Expr, e.checked = true → e.toWgsl.noConstArith = true
  | .var _, _ | .lit _, _ => rfl
  | .xor a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h.1, b.toWgsl_noConstArith h.2,
      Bool.and_self]
  | .shl a _, h | .shr a _, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h.2, Bool.and_true]
  | .add a b, h | .mul a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, a.hasVar_toWgsl, h.1.1, Bool.or_true,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h.1.2, b.toWgsl_noConstArith h.2,
      Bool.and_self]
  | .rotl a _, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h.2, Bool.and_true]

/-- In the WGSL AST lowered from a checked program, no `+` or `*` is a const-expression, so
no overflow of a const-expression can arise: each `+` and `*` has an operand that reads a
variable (a parameter or a `var`), and wraps at run time. -/
theorem Ir.Program.toWgsl_noConstArith (name : String) (p : Ir.Program) (h : p.checked = true) :
    (p.toWgsl name).noConstArith = true := by
  simp only [Ir.Program.checked, Bool.and_eq_true, List.all_eq_true] at h
  simp only [Wgsl.U32FnDef.noConstArith, Ir.Program.toWgsl, Bool.and_eq_true, List.all_eq_true,
    List.mem_map]
  refine ⟨?_, p.result.toWgsl_noConstArith h.2⟩
  rintro _ ⟨s, hs, rfl⟩
  cases s with
  | decl _ e | assign _ e => exact e.toWgsl_noConstArith (h.1 _ hs)

/-- The checked lowering: refuses a program that is not `Ir.Program.checked`: one with a
shift of 32 or more, a rotation by 0 or by 32 or more, or a shift, rotation, `+` or `*`
whose left operand reads no variable. -/
def Ir.Program.toWgsl? (name : String) (p : Ir.Program) : Except String Wgsl.U32FnDef :=
  if p.checked then .ok (p.toWgsl name)
  else .error Ir.Program.uncheckedMessage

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

/-- Whenever the checked lowering succeeds, no `+` or `*` of the WGSL AST is a
const-expression. -/
theorem Ir.Program.toWgsl?_noConstArith (name : String) (p : Ir.Program) (f : Wgsl.U32FnDef)
    (hf : p.toWgsl? name = .ok f) : f.noConstArith = true := by
  unfold Ir.Program.toWgsl? at hf
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_noConstArith name h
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
