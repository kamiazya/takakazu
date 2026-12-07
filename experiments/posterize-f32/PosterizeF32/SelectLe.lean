import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# `step` and `selectLe` of `f32` values in Rust and WGSL

Two `f32` programs of the evidentc library's IR (`Evidentc.Ir.F32Program`): `stepProgram`, with
one parameter `x`, whose result is `step(0.5, x)` (`Evidentc.Ir.FExpr.step`: `1.0` if
`0.5 ≤ x`, otherwise `0.0`), and `selectLeProgram`, with two parameters `x` and `y`, whose result
is `selectLe x y 1.0 0.0` (`Evidentc.Ir.FExpr.selectLe`: `1.0` if `x ≤ y`, otherwise `0.0`). Both
are definitions on `selectLt` in the library, with `≤` IEEE 754 compareQuietLessEqual in
`Binary32.rne` (`Evidentc.Binary32.le`: false when an operand is a NaN, true on two zeros of
either sign); their values in `Binary32.rne` are stated by `stepProgram_eval` and
`selectLeProgram_eval`, from the library's `Evidentc.Ir.FExpr.step_rne` and
`Evidentc.Ir.FExpr.selectLe_rne`.

`stepRust`, `selectLeRust`, `stepWgsl` and `selectLeWgsl` are the outputs of the checked
lowerings of the evidentc library (`Evidentc.Ir.F32Program.toRust?`,
`Evidentc.Ir.F32Program.toWgsl?`), which print the comparisons and choices of `selectLt`, never
Rust's `<=` or WGSL's built-in `step`. The theorems `stepRust_evalF32`, `selectLeRust_evalF32`,
`stepWgsl_evalF32` and `selectLeWgsl_evalF32` prove that each AST returns the program's value in
the library's semantics of the target, over every binary32 interface `ops`, on every argument.

This module depends on Lean core and evidentc only.
-/

namespace PosterizeF32

open Evidentc Evidentc.Ir

/-- `step(0.5, x)`. -/
def stepProgram : F32Program where
  params := [("x", .f32)]
  body := []
  decls := []
  result := FExpr.step (.lit 5 1) (.var "x")

/-- `1.0` if `x ≤ y`, otherwise `0.0`. -/
def selectLeProgram : F32Program where
  params := [("x", .f32), ("y", .f32)]
  body := []
  decls := []
  result := FExpr.selectLe (.var "x") (.var "y") (.lit 1 0) (.lit 0 0)

theorem stepProgram_checked : stepProgram.checked = true := by decide

theorem selectLeProgram_checked : selectLeProgram.checked = true := by decide

/-- The value of `stepProgram` in `Binary32.rne`: `1.0` if `0.5 ≤ x` (`Binary32.le`), otherwise
`+0`, on every bit pattern `x`. -/
theorem stepProgram_eval (x : BitVec 32) :
    stepProgram.eval [.inr x] =
      some (if Binary32.le 0x3F000000 x then 0x3F800000 else 0x00000000) := by
  have h5 : (FExpr.lit 5 1).evalWith Binary32.rne [] [("x", x)] = some 0x3F000000 := by
    show some (Binary32.rne.ofDecimal 5 1) = _
    decide +kernel
  show (FExpr.step (.lit 5 1) (.var "x")).evalWith Binary32.rne [] [("x", x)] = _
  rw [FExpr.step_rne, h5]
  rfl

/-- The value of `selectLeProgram` in `Binary32.rne`: `1.0` if `x ≤ y` (`Binary32.le`),
otherwise `+0`, on every pair of bit patterns. -/
theorem selectLeProgram_eval (x y : BitVec 32) :
    selectLeProgram.eval [.inr x, .inr y] =
      some (if Binary32.le x y then 0x3F800000 else 0x00000000) := by
  have h1 : (FExpr.lit 1 0).evalWith Binary32.rne [] [("x", x), ("y", y)] = some 0x3F800000 := by
    show some (Binary32.rne.ofDecimal 1 0) = _
    decide +kernel
  have h0 : (FExpr.lit 0 0).evalWith Binary32.rne [] [("x", x), ("y", y)] = some 0x00000000 := by
    show some (Binary32.rne.ofDecimal 0 0) = _
    decide +kernel
  show (FExpr.selectLe (.var "x") (.var "y") (.lit 1 0) (.lit 0 0)).evalWith Binary32.rne []
    [("x", x), ("y", y)] = _
  rw [FExpr.selectLe_rne, h1, h0]
  rfl

/-- The values in `Binary32.rne` at the boundaries, decided by the kernel. `step(0.5, x)` is `+0`
on a NaN `x` and `1.0` on `x = 0.5` and on `+∞`; `selectLe x y 1.0 0.0` is `1.0` on
`(+0, -0)` and `(-0, +0)`, and `+0` when `x` or `y` is a NaN. -/
theorem select_le_examples :
    stepProgram.eval [.inr 0x7FC00000] = some 0x00000000 ∧
    stepProgram.eval [.inr 0x3F000000] = some 0x3F800000 ∧
    stepProgram.eval [.inr 0x7F800000] = some 0x3F800000 ∧
    selectLeProgram.eval [.inr 0x00000000, .inr 0x80000000] = some 0x3F800000 ∧
    selectLeProgram.eval [.inr 0x80000000, .inr 0x00000000] = some 0x3F800000 ∧
    selectLeProgram.eval [.inr 0x7FC00000, .inr 0x3F800000] = some 0x00000000 ∧
    selectLeProgram.eval [.inr 0x3F800000, .inr 0x7FC00000] = some 0x00000000 := by
  decide +kernel

/-- The names of the emitted functions. -/
def stepName : String := "step_of"
def selectLeName : String := "select_le"

/-- The Rust ASTs of the functions. -/
def stepRust : Rust.F32FnDef := stepProgram.toRust stepName
def selectLeRust : Rust.F32FnDef := selectLeProgram.toRust selectLeName

/-- The WGSL ASTs of the functions. -/
def stepWgsl : Wgsl.F32FnDef := stepProgram.toWgsl stepName
def selectLeWgsl : Wgsl.F32FnDef := selectLeProgram.toWgsl selectLeName

theorem stepProgram_toRust? : stepProgram.toRust? stepName = .ok stepRust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos stepProgram_checked]
  rfl

theorem selectLeProgram_toRust? : selectLeProgram.toRust? selectLeName = .ok selectLeRust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos selectLeProgram_checked]
  rfl

theorem stepProgram_toWgsl? : stepProgram.toWgsl? stepName = .ok stepWgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos stepProgram_checked]
  rfl

theorem selectLeProgram_toWgsl? : selectLeProgram.toWgsl? selectLeName = .ok selectLeWgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos selectLeProgram_checked]
  rfl

/-- The Rust AST of `step` returns the program's value over every binary32 interface. -/
theorem stepRust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    stepRust.evalF32 ops [.inr x] = stepProgram.evalWith ops [.inr x] :=
  Ir.F32Program.toRust?_eval ops stepName stepProgram stepRust stepProgram_toRust? [.inr x]

/-- The Rust AST of `select_le` returns the program's value over every binary32 interface. -/
theorem selectLeRust_evalF32 {F : Type} (ops : Binary32Ops F) (x y : F) :
    selectLeRust.evalF32 ops [.inr x, .inr y] = selectLeProgram.evalWith ops [.inr x, .inr y] :=
  Ir.F32Program.toRust?_eval ops selectLeName selectLeProgram selectLeRust
    selectLeProgram_toRust? [.inr x, .inr y]

/-- The WGSL AST of `step` returns the program's value over every binary32 interface. -/
theorem stepWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    stepWgsl.evalF32 ops [.inr x] = stepProgram.evalWith ops [.inr x] :=
  Ir.F32Program.toWgsl?_eval ops stepName stepProgram stepWgsl stepProgram_toWgsl? [.inr x]

/-- The WGSL AST of `select_le` returns the program's value over every binary32 interface. -/
theorem selectLeWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x y : F) :
    selectLeWgsl.evalF32 ops [.inr x, .inr y] = selectLeProgram.evalWith ops [.inr x, .inr y] :=
  Ir.F32Program.toWgsl?_eval ops selectLeName selectLeProgram selectLeWgsl
    selectLeProgram_toWgsl? [.inr x, .inr y]

/-- No comparison or choice of the WGSL ASTs is a const-expression. -/
theorem stepWgsl_noConstArith : stepWgsl.noConstArith = true :=
  stepProgram.toWgsl?_noConstArith stepName stepWgsl stepProgram_toWgsl?

theorem selectLeWgsl_noConstArith : selectLeWgsl.noConstArith = true :=
  selectLeProgram.toWgsl?_noConstArith selectLeName selectLeWgsl selectLeProgram_toWgsl?

-- The printed functions: comparisons `<` and choices, not Rust's `<=` or WGSL's `step`.
#guard stepRust.print = "pub fn step_of(x: f32) -> f32 {\n    if (x) < (0.5) { 0. } else { if (x) < (1.) { 1. } else { if (0.) < (x) { 1. } else { 0. } } }\n}"
#guard selectLeRust.print = "pub fn select_le(x: f32, y: f32) -> f32 {\n    if (y) < (x) { 0. } else { if (x) < (1.) { if (y) < (1.) { 1. } else { if (0.) < (y) { 1. } else { 0. } } } else { if (0.) < (x) { if (y) < (1.) { 1. } else { if (0.) < (y) { 1. } else { 0. } } } else { 0. } } }\n}"
#guard stepWgsl.print = "fn step_of(x: f32) -> f32 {\n    return select(select(select(0., 1., (0.) < (x)), 1., (x) < (1.)), 0., (x) < (0.5));\n}"
#guard selectLeWgsl.print = "fn select_le(x: f32, y: f32) -> f32 {\n    return select(select(select(0., select(select(0., 1., (0.) < (y)), 1., (y) < (1.)), (0.) < (x)), select(select(0., 1., (0.) < (y)), 1., (y) < (1.)), (x) < (1.)), 0., (y) < (x));\n}"

end PosterizeF32
