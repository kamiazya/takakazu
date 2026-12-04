import PosterizeF32.SelectRust
import PosterizeF32.SelectWgsl

/-!
# Posterization of an `f32` value in Rust and WGSL

The model is the posterization of a value `x` (such as a colour channel) to five levels,
`trunc(clamp(x, 0, 1) * 4) * 0.25`, written as the program `program` of this experiment's
sibling IR (`PosterizeF32.SProgram`: the `f32` expressions of the evidentc library with a
comparison and a choice). The clamp is `min(max(x, 0), 1)`, with `max` and `min` the choices on
the comparison (`SExpr.max`, `SExpr.min`), bound by declarations so that each is computed once:
`m = max(x, 0)`, `c = min(m, 1)`. Its value over every interface with a comparison is
`value ops x` (`program_evalWith`), and in IEEE 754 binary32 `value CmpOps.rne x`
(`program_eval`).

`posterizeRust` and `posterizeWgsl` are the outputs of the checked lowerings of the sibling IR
(`SProgram.toRust?`, `SProgram.toWgsl?`), which lower the leaves by the evidentc library and
print the comparison and the choice that define `max` and `min`
(`if (x) < (0.) { 0. } else { x }`, `select(x, 0., (x) < (0.))`), not Rust's `f32::max` and
`f32::min` or WGSL's `max` and `min`. `posterizeRust_evalF32` and `posterizeWgsl_evalF32` prove
that each AST returns `value ops x`, in the library's semantics of the target extended by the
comparison (`RustSel`, `WgslSel`), over every interface `ops`, on every argument.

On a NaN, `max` and `min` keep their first operand (`F32Cmp.lt_of_isNaN_left`), so a NaN `x`
gives a NaN, and the two zeros keep their signs, so `-0` gives `-0` (`value_examples`); Rust's
`f32::max` and `f32::min` would return `0` for a NaN, and exchanging the operands of `max` or
`min` changes the result on a NaN or on `-0`, which the negative controls of check.sh (mutated
lowerings, `PosterizeF32.Mutant`) show the vectors catch.

This module depends on Lean core and evidentc only.
-/

namespace PosterizeF32

open Evidentc Evidentc.Ir

/-- `posterize(x) = trunc(clamp(x, 0, 1) * 4) * 0.25`, with `m = max(x, 0)` and
`c = min(m, 1)`. -/
def program : SProgram where
  params := [("x", .f32)]
  decls := [("m", SExpr.max (.leaf (.var "x")) (.leaf (.lit 0 0))),
    ("c", SExpr.min (.leaf (.var "m")) (.leaf (.lit 1 0)))]
  result := .leaf (.mul (.trunc (.mul (.var "c") (.lit 4 0))) (.lit 25 2))

theorem program_checked : program.checked = true := by decide

section Value

variable {F : Type} (ops : CmpOps F)

/-- `max(x, 0)`: `0` if `x < 0`, otherwise `x`. -/
def maxVal (x : F) : F := if ops.lt x (ops.ofDecimal 0 0) then ops.ofDecimal 0 0 else x

/-- `min(m, 1)`: `1` if `1 < m`, otherwise `m`. -/
def minVal (m : F) : F := if ops.lt (ops.ofDecimal 1 0) m then ops.ofDecimal 1 0 else m

/-- The program's value over `ops`, written with its operations. -/
def value (x : F) : F :=
  ops.mul (ops.trunc (ops.mul (minVal ops (maxVal ops x)) (ops.ofDecimal 4 0))) (ops.ofDecimal 25 2)

/-- The program's value over every interface is `value`, on every argument. -/
theorem program_evalWith (x : F) : program.evalWith ops [.inr x] = some (value ops x) := rfl

end Value

/-- The value of the program on every bit pattern `x`: `value` over `CmpOps.rne`. -/
theorem program_eval (x : BitVec 32) : program.eval [.inr x] = some (value CmpOps.rne x) :=
  program_evalWith CmpOps.rne x

/-- The value on the special values, decided by the kernel: a NaN gives the model's NaN, `-0`
gives `-0`, `+∞` gives `1` and `-∞` gives `+0`; `0.5` gives `0.5`, `0.7` gives `0.5`, and `0.75`,
`1` and `2` give `0.75`, `1` and `1`. -/
theorem value_examples :
    value CmpOps.rne 0x7FC00000 = Binary32.nan ∧ value CmpOps.rne 0xFFC00001 = Binary32.nan ∧
    value CmpOps.rne 0x80000000 = 0x80000000 ∧ value CmpOps.rne 0x00000000 = 0x00000000 ∧
    value CmpOps.rne 0x7F800000 = 0x3F800000 ∧ value CmpOps.rne 0xFF800000 = 0x00000000 ∧
    value CmpOps.rne 0x3F000000 = 0x3F000000 ∧ value CmpOps.rne 0x3F333333 = 0x3F000000 ∧
    value CmpOps.rne 0x3F400000 = 0x3F400000 ∧ value CmpOps.rne 0x3F800000 = 0x3F800000 ∧
    value CmpOps.rne 0x40000000 = 0x3F800000 := by
  decide +kernel

/-- The name of the emitted function. -/
def fnName : String := "posterize"

/-- The Rust AST of the function. -/
def posterizeRust : Rust.F32FnDef := program.toRust fnName

/-- The WGSL AST of the function. -/
def posterizeWgsl : Wgsl.F32FnDef := program.toWgsl fnName

theorem program_toRust? : program.toRust? fnName = .ok posterizeRust := by
  unfold SProgram.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? fnName = .ok posterizeWgsl := by
  unfold SProgram.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- The Rust AST returns the program's value over every interface, in the Rust semantics
extended by the comparison (`RustSel.fnEval`). -/
theorem posterizeRust_evalF32 {F : Type} (ops : CmpOps F) (x : F) :
    RustSel.fnEval ops posterizeRust [.inr x] = some (value ops x) := by
  rw [SProgram.toRust?_eval ops fnName program posterizeRust program_toRust?,
    program_evalWith]

/-- The WGSL AST returns the program's value over every interface, in the WGSL semantics
extended by the comparison (`WgslSel.fnEval`). -/
theorem posterizeWgsl_evalF32 {F : Type} (ops : CmpOps F) (x : F) :
    WgslSel.fnEval ops posterizeWgsl [.inr x] = some (value ops x) := by
  rw [SProgram.toWgsl?_eval ops fnName program posterizeWgsl program_toWgsl?,
    program_evalWith]

/-- No `*` or `trunc` of the WGSL AST is a const-expression. -/
theorem posterizeWgsl_noConstArith : posterizeWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith fnName posterizeWgsl program_toWgsl?

-- The printed functions: the comparison and the choice, not a built-in min or max.
#guard posterizeRust.print =
  "pub fn posterize(x: f32) -> f32 {\n    let m: f32 = if (x) < (0.) { 0. } else { x };\n" ++
  "    let c: f32 = if (1.) < (m) { 1. } else { m };\n    (((c) * (4.)).trunc()) * (0.25)\n}"

end PosterizeF32
