import OverflowPolicy.Signed

/-!
# The functions as IR programs, and their check

This module defines the programs and decides their check; `OverflowPolicy.Kernel` proves what
they compute (`*_eval`) and lowers them to Rust and WGSL. Each function is an IR program over
the parameters `a` and `b` (or `x`), with an empty body and the expressions of
`OverflowPolicy.Lower` and `OverflowPolicy.Signed` as its result or results.

The functions:

* `u32_wrapping_add`, `u32_saturating_add`, `u32_checked_add` (`[value, ok]`) and
  `u32_widening_add` (`[lo, hi]`): the four policies on `u32` operands. `u32_wrapping_add` is
  also the wrapping `i32` sum of the bits (`i32Wrapping_eval`);
* `i32_saturating_add`, `i32_checked_add` and `i32_widening_add`: the signed policies on the
  bits of `i32` operands;
* `u32_to_i32_saturating`, `i32_to_u32_saturating` and `sign_cast_checked` (`[value, ok]`, the
  checked conversion in both directions): the boundary between the two;
* `byte_checked_add` and `byte_saturating_add`: the checked sum and the sum saturated at `255`
  of the low bytes of the operands, where `fits` removes the comparison of the `u32` sum
  (`byte_checked_never_fails`), and `byte_saturating_add_full`, the same function written with
  the comparison, for the cost of the check (`cost.json`).
-/

namespace OverflowPolicy

open Evidentc Evidentc.Ir

/-! ## Programs of two and one parameters -/

/-- The environment of `a` and `b`. -/
def env2 (a b : BitVec 32) : Env := [("a", false, a), ("b", false, b)]

/-- The environment of `x`. -/
def env1 (a : BitVec 32) : Env := [("x", false, a)]

def prog2 (e : Expr) : Program := { params := ["a", "b"], body := [], result := e }
def arr2 (es : List Expr) : ArrayProgram := { params := ["a", "b"], body := [], results := es }
def prog1 (e : Expr) : Program := { params := ["x"], body := [], result := e }
def arr1 (es : List Expr) : ArrayProgram := { params := ["x"], body := [], results := es }

theorem prog2_eval (e : Expr) (a b : BitVec 32) : (prog2 e).eval [a, b] = e.eval (env2 a b) := by
  simp [prog2, Program.eval, paramEnv, execStmts, env2]

theorem arr2_eval (es : List Expr) (a b : BitVec 32) :
    (arr2 es).eval [a, b] = es.mapM (Expr.eval (env2 a b)) := by
  simp [arr2, ArrayProgram.eval, paramEnv, execStmts, env2]

theorem prog1_eval (e : Expr) (a : BitVec 32) : (prog1 e).eval [a] = e.eval (env1 a) := by
  simp [prog1, Program.eval, paramEnv, execStmts, env1]

theorem arr1_eval (es : List Expr) (a : BitVec 32) :
    (arr1 es).eval [a] = es.mapM (Expr.eval (env1 a)) := by
  simp [arr1, ArrayProgram.eval, paramEnv, execStmts, env1]

theorem eval_a (a b : BitVec 32) : (Expr.var "a").eval (env2 a b) = some a := rfl
theorem eval_b (a b : BitVec 32) : (Expr.var "b").eval (env2 a b) = some b := by
  simp [Expr.eval, env2, Env.lookup]
theorem eval_x (a : BitVec 32) : (Expr.var "x").eval (env1 a) = some a := rfl

def va : Expr := .var "a"
def vb : Expr := .var "b"
def vx : Expr := .var "x"

/-- The low byte of `e`. -/
def byte (e : Expr) : Expr := .and e (.lit 0xFF)

/-! ## The programs -/

def u32WrappingAdd : Program := prog2 (wrapping va vb)
def u32SaturatingAdd : Program := prog2 (saturating va vb)
def u32CheckedAdd : ArrayProgram := arr2 (checked va vb)
def u32WideningAdd : ArrayProgram := arr2 (widening va vb)
def i32SaturatingAdd : Program := prog2 (i32Saturating va vb)
def i32CheckedAdd : ArrayProgram := arr2 (i32Checked va vb)
def i32WideningAdd : ArrayProgram := arr2 (i32Widening va vb)
def u32ToI32Saturating : Program := prog1 (toI32Saturating vx)
def i32ToU32Saturating : Program := prog1 (toU32Saturating vx)
def signCastChecked : ArrayProgram := arr1 (castChecked vx)

/-- The checked sum of the low bytes: `fits` removes the comparison. -/
def byteCheckedAdd : ArrayProgram := arr2 (checked (byte va) (byte vb))

/-- `select(s < 256, s, 255)` of the saturating `u32` sum `s` of the low bytes. -/
def clamp255 (s : Expr) : Expr := .select .lt s (.lit 256) s (.lit 255)

/-- The sum of the low bytes saturated at `255`: the `u32` sum saturated by `saturating`, whose
comparison `fits` removes, then clamped to `255`. -/
def byteSaturatingAdd : Program := prog2 (clamp255 (saturating (byte va) (byte vb)))

/-- The same function with the comparison of the `u32` sum kept (`saturatingFull`). -/
def byteSaturatingAddFull : Program := prog2 (clamp255 (saturatingFull (byte va) (byte vb)))

/-! ## The check

`Ir.Program.checked` asks, among other things, that every parameter name is a valid identifier
in both targets (`Target.validName`), which compares it with every keyword and reserved word of
Rust and WGSL. Deciding it for each program by evaluation repeats those comparisons and costs
memory; they are decided once for the three names (`validName_a`, ...), and the check of a
program of this file reduces to the checks of its expressions (`prog2_checked`, ...). -/

theorem validName_a : Target.validName "a" = true := by decide
theorem validName_b : Target.validName "b" = true := by decide
theorem validName_x : Target.validName "x" = true := by decide

theorem prog2_checked (e : Expr) : (prog2 e).checked = (e.checked && e.within ["a", "b"]) := by
  simp [prog2, Program.checked, stmtsChecked, declNames, validName_a, validName_b,
    Program.valuesRead, Ir.valuesRead, Ir.inScope]

theorem arr2_checked (es : List Expr) :
    (arr2 es).checked = (es.all (·.checked) && !es.isEmpty && es.all (·.within ["a", "b"])) := by
  simp [arr2, ArrayProgram.checked, stmtsChecked, declNames, validName_a, validName_b,
    ArrayProgram.valuesRead, Ir.valuesRead, Ir.inScope]

theorem prog1_checked (e : Expr) : (prog1 e).checked = (e.checked && e.within ["x"]) := by
  simp [prog1, Program.checked, stmtsChecked, declNames, validName_x, Program.valuesRead,
    Ir.valuesRead, Ir.inScope]

theorem arr1_checked (es : List Expr) :
    (arr1 es).checked = (es.all (·.checked) && !es.isEmpty && es.all (·.within ["x"])) := by
  simp [arr1, ArrayProgram.checked, stmtsChecked, declNames, validName_x,
    ArrayProgram.valuesRead, Ir.valuesRead, Ir.inScope]

theorem programs_checked :
    u32WrappingAdd.checked = true ∧ u32SaturatingAdd.checked = true ∧ u32CheckedAdd.checked = true ∧
      u32WideningAdd.checked = true ∧ i32SaturatingAdd.checked = true ∧
      i32CheckedAdd.checked = true ∧ i32WideningAdd.checked = true ∧
      u32ToI32Saturating.checked = true ∧ i32ToU32Saturating.checked = true ∧
      signCastChecked.checked = true ∧ byteCheckedAdd.checked = true ∧
      byteSaturatingAdd.checked = true ∧ byteSaturatingAddFull.checked = true := by
  simp only [u32WrappingAdd, u32SaturatingAdd, u32CheckedAdd, u32WideningAdd, i32SaturatingAdd,
    i32CheckedAdd, i32WideningAdd, u32ToI32Saturating, i32ToU32Saturating, signCastChecked,
    byteCheckedAdd, byteSaturatingAdd, byteSaturatingAddFull, prog2_checked, arr2_checked,
    prog1_checked, arr1_checked]
  decide

/-! ## What the bound analysis decides -/

/-- Without a bound on the operands, the comparison is kept: `u32_checked_add` is the full
lowering. -/
theorem u32_check_kept : fits va vb = false ∧ u32CheckedAdd = arr2 (checkedFull va vb) := by
  have h : fits va vb = false := by decide
  exact ⟨h, by simp only [u32CheckedAdd, checked, checkedWith, h, Bool.false_eq_true, if_false]⟩

/-- With the operands masked to their low bytes, the sum is at most `510`, and the comparison is
removed: `byte_checked_add` returns `[x + y, 1]`, and `byte_saturating_add` saturates the `u32`
sum with no comparison. -/
theorem byte_check_removed : fits (byte va) (byte vb) = true ∧
    byteCheckedAdd = arr2 [.add (byte va) (byte vb), .lit 1] ∧
    byteSaturatingAdd = prog2 (clamp255 (.add (byte va) (byte vb))) := by
  have h : fits (byte va) (byte vb) = true := by decide
  exact ⟨h, by simp only [byteCheckedAdd, checked, checkedWith, h, if_true],
    by simp only [byteSaturatingAdd, saturating, wrapping, h, if_true]⟩

end OverflowPolicy
