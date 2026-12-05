import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Posterization of an `f32` value in Rust and WGSL

The model is the posterization of a value `x` (such as a colour channel) to five levels,
`trunc(clamp(x, 0, 1) * 4) * 0.25`, written as the `f32` program `program` of the evidentc
library's IR (`Evidentc.Ir.F32Program`). The clamp is `min(max(x, 0), 1)`, with `max` and `min`
the choices on the `f32` comparison of the IR (`Evidentc.Ir.FExpr.max`, `Evidentc.Ir.FExpr.min`,
both `Evidentc.Ir.FExpr.selectLt`), bound by declarations so that each is computed once:
`m = max(x, 0)`, `c = min(m, 1)`. Its value over every binary32 interface is `value ops x`
(`program_evalWith`), and in the IR's semantics `value Binary32.rne x` (`program_eval`).

`posterizeRust` and `posterizeWgsl` are the outputs of the checked lowerings of the evidentc
library (`Evidentc.Ir.F32Program.toRust?`, `Evidentc.Ir.F32Program.toWgsl?`), which print the
comparison and the choice that define `max` and `min` (`if (x) < (0.) { 0. } else { x }`,
`select(x, 0., (x) < (0.))`), not Rust's `f32::max` and `f32::min` or WGSL's `max` and `min`.
`posterizeRust_evalF32` and `posterizeWgsl_evalF32` prove that each AST returns `value ops x`
in the library's semantics of the target (`Evidentc.Rust.F32FnDef.evalF32`,
`Evidentc.Wgsl.F32FnDef.evalF32`), over every binary32 interface `ops`, on every argument.

On a NaN, `max` and `min` keep their first operand (`Evidentc.Binary32.lt_of_isNaN_left`), so a
NaN `x` gives a NaN, and the two zeros keep their signs, so `-0` gives `-0` (`value_examples`);
Rust's `f32::max` and `f32::min` would return `0` for a NaN, and exchanging the operands of
`max` or `min` changes the result on a NaN or on `-0`, which the negative controls of check.sh
(mutated lowerings, `PosterizeF32.Mutant`) show the vectors catch.

This module depends on Lean core and evidentc only.
-/

namespace PosterizeF32

open Evidentc Evidentc.Ir

/-- `posterize(x) = trunc(clamp(x, 0, 1) * 4) * 0.25`, with `m = max(x, 0)` and
`c = min(m, 1)`. -/
def program : F32Program where
  params := [("x", .f32)]
  body := []
  decls := [("m", FExpr.max (.var "x") (.lit 0 0)), ("c", FExpr.min (.var "m") (.lit 1 0))]
  result := .mul (.trunc (.mul (.var "c") (.lit 4 0))) (.lit 25 2)

theorem program_checked : program.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- `max(x, 0)`: `0` if `x < 0`, otherwise `x`. -/
def maxVal (x : F) : F := if ops.lt x (ops.ofDecimal 0 0) then ops.ofDecimal 0 0 else x

/-- `min(m, 1)`: `1` if `1 < m`, otherwise `m`. -/
def minVal (m : F) : F := if ops.lt (ops.ofDecimal 1 0) m then ops.ofDecimal 1 0 else m

/-- The program's value over `ops`, written with its operations. -/
def value (x : F) : F :=
  ops.mul (ops.trunc (ops.mul (minVal ops (maxVal ops x)) (ops.ofDecimal 4 0))) (ops.ofDecimal 25 2)

/-- The program's value over every binary32 interface is `value`, on every argument. -/
theorem program_evalWith (x : F) : program.evalWith ops [.inr x] = some (value ops x) := rfl

end Value

/-- The IR's value of the program on every bit pattern `x`: `value` over `Binary32.rne`. -/
theorem program_eval (x : BitVec 32) : program.eval [.inr x] = some (value Binary32.rne x) :=
  program_evalWith Binary32.rne x

/-- The value on the special values, decided by the kernel: a NaN gives the model's NaN, `-0`
gives `-0`, `+∞` gives `1` and `-∞` gives `+0`; `0.5` gives `0.5`, `0.7` gives `0.5`, and `0.75`,
`1` and `2` give `0.75`, `1` and `1`. -/
theorem value_examples :
    value Binary32.rne 0x7FC00000 = Binary32.nan ∧ value Binary32.rne 0xFFC00001 = Binary32.nan ∧
    value Binary32.rne 0x80000000 = 0x80000000 ∧ value Binary32.rne 0x00000000 = 0x00000000 ∧
    value Binary32.rne 0x7F800000 = 0x3F800000 ∧ value Binary32.rne 0xFF800000 = 0x00000000 ∧
    value Binary32.rne 0x3F000000 = 0x3F000000 ∧ value Binary32.rne 0x3F333333 = 0x3F000000 ∧
    value Binary32.rne 0x3F400000 = 0x3F400000 ∧ value Binary32.rne 0x3F800000 = 0x3F800000 ∧
    value Binary32.rne 0x40000000 = 0x3F800000 := by
  decide +kernel

/-- The name of the emitted function. -/
def fnName : String := "posterize"

/-- The Rust AST of the function. -/
def posterizeRust : Rust.F32FnDef := program.toRust fnName

/-- The WGSL AST of the function. -/
def posterizeWgsl : Wgsl.F32FnDef := program.toWgsl fnName

theorem program_toRust? : program.toRust? fnName = .ok posterizeRust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? fnName = .ok posterizeWgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- The Rust AST returns the program's value over every binary32 interface. -/
theorem posterizeRust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    posterizeRust.evalF32 ops [.inr x] = some (value ops x) := by
  rw [Ir.F32Program.toRust?_eval ops fnName program posterizeRust program_toRust?,
    program_evalWith]

/-- The WGSL AST returns the program's value over every binary32 interface. -/
theorem posterizeWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    posterizeWgsl.evalF32 ops [.inr x] = some (value ops x) := by
  rw [Ir.F32Program.toWgsl?_eval ops fnName program posterizeWgsl program_toWgsl?,
    program_evalWith]

/-- No `*` or `trunc` of the WGSL AST is a const-expression. -/
theorem posterizeWgsl_noConstArith : posterizeWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith fnName posterizeWgsl program_toWgsl?

-- The printed functions: the comparison and the choice, not a built-in min or max.
#guard posterizeRust.print =
  "pub fn posterize(x: f32) -> f32 {\n    let m: f32 = if (x) < (0.) { 0. } else { x };\n" ++
  "    let c: f32 = if (1.) < (m) { 1. } else { m };\n    (((c) * (4.)).trunc()) * (0.25)\n}"

end PosterizeF32
