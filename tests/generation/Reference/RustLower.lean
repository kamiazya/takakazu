import Reference.Ir
import Evidentc.Target.Rust

/-!
# Lowering the core IR to the Rust AST

The Rust AST, its semantics and its printer are in the shared library
(`Evidentc.Rust`, module `Evidentc.Target.Rust`); this file holds only the lowering of
the core IR of this reference model to it and the proofs about that lowering.

An IR program becomes

```
pub fn NAME(state: u32) -> u32 {
    let mut x = state;
    x ^= x << k;   -- one statement per instruction, `>>` for a right shift
    x
}
```

`Ir.Program.toRust_eval` proves that the Rust AST denotes the IR program when every
shift is below 32, and `Ir.Program.toRust_eval_none` that the Rust semantics gives no
value otherwise. `rustStepOf` is the checked lowering the generator uses: it refuses a
model with a shift of 32 or more. `rustStepOf_eval` composes both lowerings with
`Ir.eval_lower`, and `xorshift32Rust_eval` is the instance for the published model.
-/

namespace Reference

open Evidentc.Rust

def Ir.Dir.toRust : Ir.Dir → BinOp
  | .left => .shl
  | .right => .shr

/-- `x ^= x << k;` or `x ^= x >> k;` -/
def Ir.Instr.toRust (i : Ir.Instr) : Stmt :=
  .opAssign .xor "x" (.bin i.dir.toRust (.var "x") (.lit i.shift))

def Ir.Program.toRust (name : String) (p : Ir.Program) : FnDef where
  name := name
  param := "state"
  paramTy := .u32
  retTy := .u32
  body := .letMut "x" (.var "state") :: p.map Ir.Instr.toRust
  result := .var "x"

/-- The environment inside the function body after `let mut x = state;`. -/
def bodyEnv (s v : BitVec 32) : Env := [("x", true, v), ("state", false, s)]

theorem Ir.Instr.toRust_exec (i : Ir.Instr) (h : i.shift < 32) (s v : BitVec 32) :
    i.toRust.exec (bodyEnv s v) = some (bodyEnv s (i.eval v)) := by
  have hlt : i.shift < 2 ^ 32 := Nat.lt_trans h (by decide)
  have hnat : (BitVec.ofNat 32 i.shift).toNat = i.shift := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rcases i with ⟨d, k⟩
  cases d <;>
    simp_all [Ir.Instr.toRust, Ir.Instr.eval, Ir.Dir.toRust, Stmt.exec, Expr.eval, bodyEnv,
      Env.lookup, Env.set, BinOp.apply] <;>
    simp [Nat.mod_eq_of_lt hlt, h]

theorem Ir.Instr.toRust_exec_none (i : Ir.Instr) (h : ¬ i.shift < 32) (s v : BitVec 32) :
    i.toRust.exec (bodyEnv s v) = none := by
  rcases i with ⟨d, k⟩
  simp only at h
  by_cases hlt : k < 2 ^ 32
  · have hnat : (BitVec.ofNat 32 k).toNat = k := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    cases d <;>
      simp_all [Ir.Instr.toRust, Ir.Dir.toRust, Stmt.exec, Expr.eval, bodyEnv,
        Env.lookup, BinOp.apply] <;>
      omega
  · have hlt' : ¬ k < 4294967296 := hlt
    cases d <;>
      simp [Ir.Instr.toRust, Ir.Dir.toRust, Stmt.exec, Expr.eval, bodyEnv, Env.lookup, hlt']

theorem execStmts_toRust (p : Ir.Program) (h : Ir.Program.ShiftsBelow p) (s v : BitVec 32) :
    execStmts (bodyEnv s v) (p.map Ir.Instr.toRust) = some (bodyEnv s (p.eval v)) := by
  induction p generalizing v with
  | nil => rfl
  | cons i p ih =>
    have hi : i.shift < 32 := h i (List.mem_cons_self ..)
    have hp : Ir.Program.ShiftsBelow p := fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, execStmts, Ir.Instr.toRust_exec i hi, Option.bind_eq_bind,
      Option.bind_some]
    exact ih hp _

theorem execStmts_toRust_none (p : Ir.Program) (h : ¬ Ir.Program.ShiftsBelow p) (s v : BitVec 32) :
    execStmts (bodyEnv s v) (p.map Ir.Instr.toRust) = none := by
  induction p generalizing v with
  | nil => exact absurd (fun _ hj => nomatch hj) h
  | cons i p ih =>
    simp only [List.map_cons, execStmts, Option.bind_eq_bind]
    by_cases hi : i.shift < 32
    · rw [Ir.Instr.toRust_exec i hi, Option.bind_some]
      apply ih
      intro hp
      apply h
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hp j hj
    · rw [Ir.Instr.toRust_exec_none i hi, Option.bind_none]

/-- If every shift is below 32, the Rust AST returns the IR
program's value on every input. -/
theorem Ir.Program.toRust_eval (name : String) (p : Ir.Program) (h : Ir.Program.ShiftsBelow p)
    (x : BitVec 32) : (p.toRust name).eval x = some (p.eval x) := by
  have := execStmts_toRust p h x x
  simp only [Ir.Program.toRust, FnDef.eval, execStmts, Stmt.exec, Expr.eval, Env.lookup,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, ite_true]
  show (execStmts (bodyEnv x x) _ >>= _) = _
  rw [this]
  rfl

/-- If some shift is 32 or more, the Rust semantics gives no value (rustc rejects a
constant shift of 32 or more on `u32`). -/
theorem Ir.Program.toRust_eval_none (name : String) (p : Ir.Program) (h : ¬ Ir.Program.ShiftsBelow p)
    (x : BitVec 32) : (p.toRust name).eval x = none := by
  have := execStmts_toRust_none p h x x
  simp only [Ir.Program.toRust, FnDef.eval, execStmts, Stmt.exec, Expr.eval, Env.lookup,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, ite_true]
  show (execStmts (bodyEnv x x) _ >>= _) = _
  rw [this]
  rfl

/-- The checked lowering from a model to the Rust function `xorshift32_step`. -/
def rustStepOf (ops : List Op) : Except String FnDef :=
  let p := Ir.lower ops
  if p.ShiftsBelow then .ok (p.toRust "xorshift32_step")
  else .error "a shift amount is 32 or more; Rust rejects such a shift on u32"

/-- Claim `rust_ast_denotes_model`: whenever the checked lowering succeeds, the Rust AST
returns the model's value on every input. -/
theorem rustStepOf_eval (ops : List Op) (f : FnDef) (hf : rustStepOf ops = .ok f)
    (x : BitVec 32) : f.eval x = some (evalOps ops x) := by
  dsimp only [rustStepOf] at hf
  split at hf
  · next h =>
    cases hf
    rw [Ir.Program.toRust_eval _ _ h, Ir.eval_lower]
  · cases hf

/-- The checked lowering succeeds exactly when every shift of the model is below 32. -/
theorem rustStepOf_ok_iff (ops : List Op) :
    (∃ f, rustStepOf ops = .ok f) ↔ ∀ op ∈ ops, op.shift < 32 := by
  dsimp only [rustStepOf]
  constructor
  · intro ⟨f, hf⟩ op hop
    split at hf
    · next h => exact Ir.lowerOp_shift op ▸ h _ (List.mem_map_of_mem hop)
    · cases hf
  · intro h
    rw [if_pos (Ir.lower_shiftsBelow ops h)]
    exact ⟨_, rfl⟩

/-- The Rust AST of the published model. -/
def xorshift32Rust : FnDef := (Ir.lower xorshift32).toRust "xorshift32_step"

theorem rustStepOf_xorshift32 : rustStepOf xorshift32 = .ok xorshift32Rust := by
  dsimp only [rustStepOf, xorshift32Rust]
  rw [if_pos (by decide)]

/-- Part of claim `rust_ast_denotes_model`: the Rust AST emitted for `xorshift32` returns
`Reference.step x` on every input `x`. -/
theorem xorshift32Rust_eval (x : BitVec 32) : xorshift32Rust.eval x = some (step x) :=
  rustStepOf_eval xorshift32 _ rustStepOf_xorshift32 x

end Reference
