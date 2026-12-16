import Reference.Ir
import Evidentc.Target.Wgsl

/-!
# Lowering the core IR to the WGSL AST

The WGSL AST, its semantics and its printer are in the shared library
(`Evidentc.Wgsl`, module `Evidentc.Target.Wgsl`); this file holds only the lowering of
the core IR of this reference model to it and the proofs about that lowering.

An IR program becomes

```
fn NAME(state: u32) -> u32 {
    var x = state;
    x = x ^ (x << ku);   -- one statement per instruction, `>>` for a right shift
    return x;
}
```

The left operand of every shift is the variable `x`, never a constant, and the shift
amount is a `u32` literal (a const-expression).

`Ir.Program.toWgsl_eval` proves that the WGSL AST denotes the IR program when every
shift is below 32, and `Ir.Program.toWgsl_eval_none` that the WGSL semantics gives no
value otherwise. `wgslStepOf` is the checked lowering the generator uses: it refuses a
model with a shift of 32 or more. `wgslStepOf_eval` composes both lowerings with
`Ir.eval_lower`, and `xorshift32Wgsl_eval` is the instance for the published model.
-/

namespace Reference

open Evidentc.Wgsl

def Ir.Dir.toWgsl : Ir.Dir → BinOp
  | .left => .shl
  | .right => .shr

/-- `x = x ^ (x << ku);` or `x = x ^ (x >> ku);` -/
def Ir.Instr.toWgsl (i : Ir.Instr) : Stmt :=
  .assign "x" (.bin .xor (.var "x") (.bin i.dir.toWgsl (.var "x") (.lit i.shift)))

def Ir.Program.toWgsl (name : String) (p : Ir.Program) : FnDef where
  name := name
  param := "state"
  paramTy := .u32
  retTy := .u32
  body := .varDecl "x" (.var "state") :: p.map Ir.Instr.toWgsl
  result := .var "x"

/-- The environment inside the function body after `var x = state;`. -/
def wgslBodyEnv (s v : BitVec 32) : Env := [("x", true, v), ("state", false, s)]

theorem Ir.Instr.toWgsl_exec (i : Ir.Instr) (h : i.shift < 32) (s v : BitVec 32) :
    i.toWgsl.exec (wgslBodyEnv s v) = some (wgslBodyEnv s (i.eval v)) := by
  have hlt : i.shift < 2 ^ 32 := Nat.lt_trans h (by decide)
  have hnat : (BitVec.ofNat 32 i.shift).toNat = i.shift := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rcases i with ⟨d, k⟩
  cases d <;>
    simp_all [Ir.Instr.toWgsl, Ir.Instr.eval, Ir.Dir.toWgsl, Stmt.exec, Expr.eval, wgslBodyEnv,
      Env.lookup, Env.set, BinOp.apply, BinOp.canOverflow] <;>
    simp [Nat.mod_eq_of_lt hlt, h]

theorem Ir.Instr.toWgsl_exec_none (i : Ir.Instr) (h : ¬ i.shift < 32) (s v : BitVec 32) :
    i.toWgsl.exec (wgslBodyEnv s v) = none := by
  rcases i with ⟨d, k⟩
  simp only at h
  by_cases hlt : k < 2 ^ 32
  · have hnat : (BitVec.ofNat 32 k).toNat = k := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    cases d <;>
      simp [Ir.Instr.toWgsl, Ir.Dir.toWgsl, Stmt.exec, Expr.eval, wgslBodyEnv,
        Env.lookup, BinOp.apply, BinOp.canOverflow, hlt, hnat, h]
  · have hlt' : ¬ k < 4294967296 := hlt
    cases d <;>
      simp [Ir.Instr.toWgsl, Ir.Dir.toWgsl, Stmt.exec, Expr.eval, wgslBodyEnv, Env.lookup,
        BinOp.apply, BinOp.canOverflow, hlt']

theorem execStmts_toWgsl (p : Ir.Program) (h : Ir.Program.ShiftsBelow p) (s v : BitVec 32) :
    execStmts (wgslBodyEnv s v) (p.map Ir.Instr.toWgsl) = some (wgslBodyEnv s (p.eval v)) := by
  induction p generalizing v with
  | nil => rfl
  | cons i p ih =>
    have hi : i.shift < 32 := h i (List.mem_cons_self ..)
    have hp : Ir.Program.ShiftsBelow p := fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, execStmts, Ir.Instr.toWgsl_exec i hi, Option.bind_eq_bind,
      Option.bind_some]
    exact ih hp _

theorem execStmts_toWgsl_none (p : Ir.Program) (h : ¬ Ir.Program.ShiftsBelow p)
    (s v : BitVec 32) : execStmts (wgslBodyEnv s v) (p.map Ir.Instr.toWgsl) = none := by
  induction p generalizing v with
  | nil => exact absurd (fun _ hj => nomatch hj) h
  | cons i p ih =>
    simp only [List.map_cons, execStmts, Option.bind_eq_bind]
    by_cases hi : i.shift < 32
    · rw [Ir.Instr.toWgsl_exec i hi, Option.bind_some]
      apply ih
      intro hp
      apply h
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hp j hj
    · rw [Ir.Instr.toWgsl_exec_none i hi, Option.bind_none]

/-- If every shift is below 32, the WGSL AST returns the IR program's value on every
input. -/
theorem Ir.Program.toWgsl_eval (name : String) (p : Ir.Program) (h : Ir.Program.ShiftsBelow p)
    (x : BitVec 32) : (p.toWgsl name).eval x = some (p.eval x) := by
  have := execStmts_toWgsl p h x x
  simp only [Ir.Program.toWgsl, FnDef.eval, execStmts, Stmt.exec, Expr.eval, Env.lookup,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, ite_true]
  show (execStmts (wgslBodyEnv x x) _ >>= _) = _
  rw [this]
  rfl

/-- If some shift is 32 or more, the WGSL semantics gives no value (a const-expression
shift amount of 32 or more on `u32` is a shader-creation error). -/
theorem Ir.Program.toWgsl_eval_none (name : String) (p : Ir.Program)
    (h : ¬ Ir.Program.ShiftsBelow p) (x : BitVec 32) : (p.toWgsl name).eval x = none := by
  have := execStmts_toWgsl_none p h x x
  simp only [Ir.Program.toWgsl, FnDef.eval, execStmts, Stmt.exec, Expr.eval, Env.lookup,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, ite_true]
  show (execStmts (wgslBodyEnv x x) _ >>= _) = _
  rw [this]
  rfl

/-- For every operation list whose shifts are all below 32, the WGSL AST of its core IR
program returns `evalOps` on every input. -/
theorem Ir.lower_toWgsl_eval (name : String) (ops : List Op) (h : ∀ op ∈ ops, op.shift < 32)
    (x : BitVec 32) : ((Ir.lower ops).toWgsl name).eval x = some (evalOps ops x) := by
  rw [Ir.Program.toWgsl_eval _ _ (Ir.lower_shiftsBelow ops h), Ir.eval_lower]

/-- The checked lowering from a model to the WGSL function `xorshift32_step`. -/
def wgslStepOf (ops : List Op) : Except String FnDef :=
  let p := Ir.lower ops
  if p.ShiftsBelow then .ok (p.toWgsl "xorshift32_step")
  else .error "a shift amount is 32 or more; WGSL rejects such a constant shift on u32"

/-- Claim `wgsl_ast_denotes_model`: whenever the checked lowering succeeds, the WGSL AST
returns the model's value on every input. -/
theorem wgslStepOf_eval (ops : List Op) (f : FnDef) (hf : wgslStepOf ops = .ok f)
    (x : BitVec 32) : f.eval x = some (evalOps ops x) := by
  dsimp only [wgslStepOf] at hf
  split at hf
  · next h =>
    cases hf
    rw [Ir.Program.toWgsl_eval _ _ h, Ir.eval_lower]
  · cases hf

/-- The checked lowering succeeds exactly when every shift of the model is below 32. -/
theorem wgslStepOf_ok_iff (ops : List Op) :
    (∃ f, wgslStepOf ops = .ok f) ↔ ∀ op ∈ ops, op.shift < 32 := by
  dsimp only [wgslStepOf]
  constructor
  · intro ⟨f, hf⟩ op hop
    split at hf
    · next h => exact Ir.lowerOp_shift op ▸ h _ (List.mem_map_of_mem hop)
    · cases hf
  · intro h
    rw [if_pos (Ir.lower_shiftsBelow ops h)]
    exact ⟨_, rfl⟩

/-- The WGSL AST of the published model. -/
def xorshift32Wgsl : FnDef := (Ir.lower xorshift32).toWgsl "xorshift32_step"

theorem wgslStepOf_xorshift32 : wgslStepOf xorshift32 = .ok xorshift32Wgsl := by
  dsimp only [wgslStepOf, xorshift32Wgsl]
  rw [if_pos (by decide)]

/-- Part of claim `wgsl_ast_denotes_model`: the WGSL AST emitted for `xorshift32` returns
`Reference.step x` on every input `x`. -/
theorem xorshift32Wgsl_eval (x : BitVec 32) : xorshift32Wgsl.eval x = some (step x) :=
  wgslStepOf_eval xorshift32 _ wgslStepOf_xorshift32 x

end Reference
