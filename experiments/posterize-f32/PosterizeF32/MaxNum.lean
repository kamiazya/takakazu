import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# `maxNum` and `minNum` of two `f32` values in Rust and WGSL

Two `f32` programs of the evidentc library's IR (`Evidentc.Ir.F32Program`) with two parameters
`a` and `b`: `maxNumProgram`, whose result is `maxNum(a, b)` (`Evidentc.Ir.FExpr.maxNum`), and
`minNumProgram`, whose result is `minNum(a, b)` (`Evidentc.Ir.FExpr.minNum`): the larger and
the smaller operand, or the other operand when one is a NaN, quiet or signalling, as the
documentation of Rust 1.97.1 describes `f32::max` and `f32::min` ("If exactly one of the
arguments is NaN (quiet or signaling), then the other argument is returned"). They are not
IEEE 754-2008 maxNum and minNum, which give a NaN on a signalling NaN (see
`Evidentc.Ir.FExpr.maxNum`). Neither is an operation of the IR: each is three comparisons and
choices (`selectLt`), two of which test whether `a` is a NaN.

`PosterizeF32.program` writes its clamp with `Evidentc.Ir.FExpr.max` and `Evidentc.Ir.FExpr.min`,
which keep the first operand on a NaN (`Kernel.lean`), so that a NaN `x` stays a NaN on purpose,
where Rust's `x.max(0.0)` would give `0`; it does not use maxNum. With a literal operand the
order of the operands decides what a NaN gives. With two
variables no order of the operands of `max` gives Rust's result, since `max(NaN, y)` must be
`y` and `max(x, NaN)` must be `x`. These programs are that case.

In `Binary32.rne` the value is `b` when `a` is a NaN, `a` when only `b` is, and otherwise the
larger (smaller) by `Binary32.lt`, and `a` on two zeros of either sign (`maxNumProgram_eval`,
`minNumProgram_eval`, from `Evidentc.Ir.FExpr.maxNum_eval` and `Evidentc.Ir.FExpr.minNum_eval`).
`maxNumRust`, `minNumRust`, `maxNumWgsl` and `minNumWgsl` are the outputs of the checked lowerings,
and the theorems `*_evalF32` prove that each AST returns the program's value in the library's
semantics of the target, over every binary32 interface `ops`, on every argument.

The mutated programs `maxPlainProgram`, `maxPlainSwapProgram` and `minPlainProgram`
(`FExpr.max a b`, `FExpr.max b a` and `FExpr.min a b` in place of `maxNum` and `minNum`) are the
negative controls of check.sh.

This module depends on Lean core and evidentc only.
-/

namespace PosterizeF32

open Evidentc Evidentc.Ir

/-- `maxNum(a, b)`. -/
def maxNumProgram : F32Program where
  params := [("a", .f32), ("b", .f32)]
  body := []
  decls := []
  result := FExpr.maxNum (.var "a") (.var "b")

/-- `minNum(a, b)`. -/
def minNumProgram : F32Program where
  params := [("a", .f32), ("b", .f32)]
  body := []
  decls := []
  result := FExpr.minNum (.var "a") (.var "b")

/-- Negative control: `max(a, b)`, `b` if `a < b` and `a` otherwise, in place of `maxNum`. -/
def maxPlainProgram : F32Program := { maxNumProgram with result := FExpr.max (.var "a") (.var "b") }

/-- Negative control: `max(b, a)`, the other order of the operands, in place of `maxNum`; with
`maxPlainProgram` it shows that neither order gives `maxNum` on two variables. -/
def maxPlainSwapProgram : F32Program :=
  { maxNumProgram with result := FExpr.max (.var "b") (.var "a") }

/-- Negative control: `min(a, b)`, `b` if `b < a` and `a` otherwise, in place of `minNum`. -/
def minPlainProgram : F32Program := { minNumProgram with result := FExpr.min (.var "a") (.var "b") }

theorem maxNumProgram_checked : maxNumProgram.checked = true := by decide

theorem minNumProgram_checked : minNumProgram.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- The value of `maxNumProgram` over `ops`. -/
def maxNumValue (x y : F) : F :=
  if ops.lt x y then y else if ops.lt x (ops.ofDecimal 1 0) then x
  else if ops.lt (ops.ofDecimal 0 0) x then x else y

/-- The value of `minNumProgram` over `ops`. -/
def minNumValue (x y : F) : F :=
  if ops.lt y x then y else if ops.lt x (ops.ofDecimal 1 0) then x
  else if ops.lt (ops.ofDecimal 0 0) x then x else y

theorem maxNumProgram_evalWith (x y : F) :
    maxNumProgram.evalWith ops [.inr x, .inr y] = some (maxNumValue ops x y) := rfl

theorem minNumProgram_evalWith (x y : F) :
    minNumProgram.evalWith ops [.inr x, .inr y] = some (minNumValue ops x y) := rfl

end Value

/-- **`maxNumProgram` in `Binary32.rne`**: `b` if `a` is a NaN, `a` if only `b` is, otherwise `b`
if `a < b` and `a` if not; so `a` on two zeros, whatever their signs. -/
theorem maxNumProgram_eval (x y : BitVec 32) :
    maxNumProgram.eval [.inr x, .inr y] =
      some (if Binary32.isNaN x then y else if Binary32.isNaN y then x
        else if Binary32.lt x y then y else x) :=
  FExpr.maxNum_eval (fenv := [("a", x), ("b", y)]) [] (.var "a") (.var "b") rfl rfl

/-- **`minNumProgram` in `Binary32.rne`**: `b` if `a` is a NaN, `a` if only `b` is, otherwise `b`
if `b < a` and `a` if not; so `a` on two zeros, whatever their signs. -/
theorem minNumProgram_eval (x y : BitVec 32) :
    minNumProgram.eval [.inr x, .inr y] =
      some (if Binary32.isNaN x then y else if Binary32.isNaN y then x
        else if Binary32.lt y x then y else x) :=
  FExpr.minNum_eval (fenv := [("a", x), ("b", y)]) [] (.var "a") (.var "b") rfl rfl

/-- The names of the emitted functions. -/
def maxNumName : String := "max_num"
def minNumName : String := "min_num"

/-- The Rust ASTs of the functions. -/
def maxNumRust : Rust.F32FnDef := maxNumProgram.toRust maxNumName
def minNumRust : Rust.F32FnDef := minNumProgram.toRust minNumName

/-- The WGSL ASTs of the functions. -/
def maxNumWgsl : Wgsl.F32FnDef := maxNumProgram.toWgsl maxNumName
def minNumWgsl : Wgsl.F32FnDef := minNumProgram.toWgsl minNumName

theorem maxNumProgram_toRust? : maxNumProgram.toRust? maxNumName = .ok maxNumRust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos maxNumProgram_checked]
  rfl

theorem minNumProgram_toRust? : minNumProgram.toRust? minNumName = .ok minNumRust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos minNumProgram_checked]
  rfl

theorem maxNumProgram_toWgsl? : maxNumProgram.toWgsl? maxNumName = .ok maxNumWgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos maxNumProgram_checked]
  rfl

theorem minNumProgram_toWgsl? : minNumProgram.toWgsl? minNumName = .ok minNumWgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos minNumProgram_checked]
  rfl

/-- The Rust AST of `maxNum` returns the program's value over every binary32 interface. -/
theorem maxNumRust_evalF32 {F : Type} (ops : Binary32Ops F) (x y : F) :
    maxNumRust.evalF32 ops [.inr x, .inr y] = some (maxNumValue ops x y) := by
  rw [Ir.F32Program.toRust?_eval ops maxNumName maxNumProgram maxNumRust maxNumProgram_toRust?,
    maxNumProgram_evalWith]

/-- The Rust AST of `minNum` returns the program's value over every binary32 interface. -/
theorem minNumRust_evalF32 {F : Type} (ops : Binary32Ops F) (x y : F) :
    minNumRust.evalF32 ops [.inr x, .inr y] = some (minNumValue ops x y) := by
  rw [Ir.F32Program.toRust?_eval ops minNumName minNumProgram minNumRust minNumProgram_toRust?,
    minNumProgram_evalWith]

/-- The WGSL AST of `maxNum` returns the program's value over every binary32 interface. -/
theorem maxNumWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x y : F) :
    maxNumWgsl.evalF32 ops [.inr x, .inr y] = some (maxNumValue ops x y) := by
  rw [Ir.F32Program.toWgsl?_eval ops maxNumName maxNumProgram maxNumWgsl maxNumProgram_toWgsl?,
    maxNumProgram_evalWith]

/-- The WGSL AST of `minNum` returns the program's value over every binary32 interface. -/
theorem minNumWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x y : F) :
    minNumWgsl.evalF32 ops [.inr x, .inr y] = some (minNumValue ops x y) := by
  rw [Ir.F32Program.toWgsl?_eval ops minNumName minNumProgram minNumWgsl minNumProgram_toWgsl?,
    minNumProgram_evalWith]

/-- No comparison of the WGSL ASTs is a const-expression. -/
theorem maxNumWgsl_noConstArith : maxNumWgsl.noConstArith = true :=
  maxNumProgram.toWgsl?_noConstArith maxNumName maxNumWgsl maxNumProgram_toWgsl?

theorem minNumWgsl_noConstArith : minNumWgsl.noConstArith = true :=
  minNumProgram.toWgsl?_noConstArith minNumName minNumWgsl minNumProgram_toWgsl?

-- The printed functions: comparisons and choices, not f32::max, f32::min or WGSL's max and min.
#guard maxNumRust.print = "pub fn max_num(a: f32, b: f32) -> f32 {\n    if (a) < (b) { b } else { if (a) < (1.) { a } else { if (0.) < (a) { a } else { b } } }\n}"
#guard minNumRust.print = "pub fn min_num(a: f32, b: f32) -> f32 {\n    if (b) < (a) { b } else { if (a) < (1.) { a } else { if (0.) < (a) { a } else { b } } }\n}"
#guard maxNumWgsl.print = "fn max_num(a: f32, b: f32) -> f32 {\n    return select(select(select(b, a, (0.) < (a)), a, (a) < (1.)), b, (a) < (b));\n}"
#guard minNumWgsl.print = "fn min_num(a: f32, b: f32) -> f32 {\n    return select(select(select(b, a, (0.) < (a)), a, (a) < (1.)), b, (b) < (a));\n}"

end PosterizeF32
