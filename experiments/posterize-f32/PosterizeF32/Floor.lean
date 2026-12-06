import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# `floor` and `fract` of an `f32` value in Rust and WGSL

Two `f32` programs of the evidentc library's IR (`Evidentc.Ir.F32Program`) with one parameter
`x`: `floorProgram`, whose result is `floor(x)` (`Evidentc.Ir.FExpr.floor`, `Binary32.floor` in
`Binary32.rne`: rounded toward negative infinity, exact), and `fractProgram`, whose result is
`fract(x)` (`Evidentc.Ir.FExpr.fract`, the subtraction `x - floor(x)` rounded once). Their
values over every binary32 interface are `floorValue ops x` and `fractValue ops x`
(`floorProgram_evalWith`, `fractProgram_evalWith`).

`floorRust`, `fractRust`, `floorWgsl` and `fractWgsl` are the outputs of the checked lowerings
of the evidentc library (`Evidentc.Ir.F32Program.toRust?`, `Evidentc.Ir.F32Program.toWgsl?`):
`x.floor()` and `x - x.floor()` in Rust, `floor(x)` and `x - floor(x)` in WGSL, never Rust's
`f32::fract` (which is `x - x.trunc()`, with the sign of `x`) or WGSL's built-in `fract`. The
theorems `floorRust_evalF32`, `fractRust_evalF32`, `floorWgsl_evalF32` and `fractWgsl_evalF32`
prove that each AST returns the program's value in the library's semantics of the target, over
every binary32 interface `ops`, on every argument.

`fract` is defined on every bit pattern but is not always exact: for a negative `x` near zero the
difference `x - floor(x) = 1 - |x|` is not a binary32 value and is rounded, and `x` in
`[-2^-25, 0)` gives `1.0` (`values_examples`). check.sh counts the inputs on which it rounds
over all `2^32` bit patterns (a test, not a proof).

The mutated programs `floorTruncProgram` (`trunc` in place of `floor`) and `fractTruncProgram`
(`x - trunc(x)`, what Rust's `f32::fract` computes) are the negative controls of check.sh.

This module depends on Lean core and evidentc only.
-/

namespace PosterizeF32

open Evidentc Evidentc.Ir

/-- `floor(x)`. -/
def floorProgram : F32Program where
  params := [("x", .f32)]
  body := []
  decls := []
  result := .floor (.var "x")

/-- `fract(x) = x - floor(x)`. -/
def fractProgram : F32Program where
  params := [("x", .f32)]
  body := []
  decls := []
  result := FExpr.fract (.var "x")

/-- Negative control: `trunc(x)` in place of `floor(x)`. -/
def floorTruncProgram : F32Program := { floorProgram with result := .trunc (.var "x") }

/-- Negative control: `x - trunc(x)` (Rust's `f32::fract`) in place of `x - floor(x)`. -/
def fractTruncProgram : F32Program :=
  { fractProgram with result := .sub (.var "x") (.trunc (.var "x")) }

theorem floorProgram_checked : floorProgram.checked = true := by decide

theorem fractProgram_checked : fractProgram.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- The value of `floorProgram` over `ops`. -/
def floorValue (x : F) : F := ops.floor x

/-- The value of `fractProgram` over `ops`. -/
def fractValue (x : F) : F := ops.sub x (ops.floor x)

theorem floorProgram_evalWith (x : F) :
    floorProgram.evalWith ops [.inr x] = some (floorValue ops x) := rfl

theorem fractProgram_evalWith (x : F) :
    fractProgram.evalWith ops [.inr x] = some (fractValue ops x) := rfl

end Value

/-- The values in `Binary32.rne` at the boundaries, decided by the kernel. `floor`: `-0` gives
`-0`, `-0.5` gives `-1`, `-2.5` gives `-3`, the smallest negative subnormal gives `-1`,
`-(2^23 - 0.5)` gives `-2^23`, `-(2^23 + 2)` and `2^23 + 2` give themselves, `-∞` gives `-∞`, a
NaN gives the model's NaN. `fract`: `-0` and `+0` give `+0`, `-0.5` and `-2.5` give `0.5`,
`2.75` gives `0.75`, `-2^-25` gives `1` (the difference `1 - 2^-25` is a tie, rounded to even),
the next value below it gives `1 - 2^-24`, `-(2^23 + 2)` gives `+0`, and `±∞` and a NaN give the
model's NaN. -/
theorem values_examples :
    floorValue Binary32.rne 0x80000000 = 0x80000000 ∧
    floorValue Binary32.rne 0xBF000000 = 0xBF800000 ∧
    floorValue Binary32.rne 0xC0200000 = 0xC0400000 ∧
    floorValue Binary32.rne 0x80000001 = 0xBF800000 ∧
    floorValue Binary32.rne 0xCAFFFFFF = 0xCB000000 ∧
    floorValue Binary32.rne 0xCB000001 = 0xCB000001 ∧
    floorValue Binary32.rne 0x4B000001 = 0x4B000001 ∧
    floorValue Binary32.rne 0xFF800000 = 0xFF800000 ∧
    floorValue Binary32.rne 0x7FC00000 = Binary32.nan ∧
    fractValue Binary32.rne 0x80000000 = 0x00000000 ∧
    fractValue Binary32.rne 0x00000000 = 0x00000000 ∧
    fractValue Binary32.rne 0xBF000000 = 0x3F000000 ∧
    fractValue Binary32.rne 0xC0200000 = 0x3F000000 ∧
    fractValue Binary32.rne 0x40300000 = 0x3F400000 ∧
    fractValue Binary32.rne 0xB3000000 = 0x3F800000 ∧
    fractValue Binary32.rne 0xB3000001 = 0x3F7FFFFF ∧
    fractValue Binary32.rne 0xCB000001 = 0x00000000 ∧
    fractValue Binary32.rne 0x7F800000 = Binary32.nan ∧
    fractValue Binary32.rne 0xFF800000 = Binary32.nan ∧
    fractValue Binary32.rne 0xFFC00001 = Binary32.nan := by
  decide +kernel

/-- The names of the emitted functions. -/
def floorName : String := "floor_of"
def fractName : String := "fract_of"

/-- The Rust ASTs of the functions. -/
def floorRust : Rust.F32FnDef := floorProgram.toRust floorName
def fractRust : Rust.F32FnDef := fractProgram.toRust fractName

/-- The WGSL ASTs of the functions. -/
def floorWgsl : Wgsl.F32FnDef := floorProgram.toWgsl floorName
def fractWgsl : Wgsl.F32FnDef := fractProgram.toWgsl fractName

theorem floorProgram_toRust? : floorProgram.toRust? floorName = .ok floorRust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos floorProgram_checked]
  rfl

theorem fractProgram_toRust? : fractProgram.toRust? fractName = .ok fractRust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos fractProgram_checked]
  rfl

theorem floorProgram_toWgsl? : floorProgram.toWgsl? floorName = .ok floorWgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos floorProgram_checked]
  rfl

theorem fractProgram_toWgsl? : fractProgram.toWgsl? fractName = .ok fractWgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos fractProgram_checked]
  rfl

/-- The Rust AST of `floor` returns the program's value over every binary32 interface. -/
theorem floorRust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    floorRust.evalF32 ops [.inr x] = some (floorValue ops x) := by
  rw [Ir.F32Program.toRust?_eval ops floorName floorProgram floorRust floorProgram_toRust?,
    floorProgram_evalWith]

/-- The Rust AST of `fract` returns the program's value over every binary32 interface. -/
theorem fractRust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    fractRust.evalF32 ops [.inr x] = some (fractValue ops x) := by
  rw [Ir.F32Program.toRust?_eval ops fractName fractProgram fractRust fractProgram_toRust?,
    fractProgram_evalWith]

/-- The WGSL AST of `floor` returns the program's value over every binary32 interface. -/
theorem floorWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    floorWgsl.evalF32 ops [.inr x] = some (floorValue ops x) := by
  rw [Ir.F32Program.toWgsl?_eval ops floorName floorProgram floorWgsl floorProgram_toWgsl?,
    floorProgram_evalWith]

/-- The WGSL AST of `fract` returns the program's value over every binary32 interface. -/
theorem fractWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    fractWgsl.evalF32 ops [.inr x] = some (fractValue ops x) := by
  rw [Ir.F32Program.toWgsl?_eval ops fractName fractProgram fractWgsl fractProgram_toWgsl?,
    fractProgram_evalWith]

/-- No `floor` or `-` of the WGSL ASTs is a const-expression. -/
theorem floorWgsl_noConstArith : floorWgsl.noConstArith = true :=
  floorProgram.toWgsl?_noConstArith floorName floorWgsl floorProgram_toWgsl?

theorem fractWgsl_noConstArith : fractWgsl.noConstArith = true :=
  fractProgram.toWgsl?_noConstArith fractName fractWgsl fractProgram_toWgsl?

-- The printed functions: `floor` and the subtraction, not `f32::fract` or WGSL's `fract`.
#guard floorRust.print = "pub fn floor_of(x: f32) -> f32 {\n    x.floor()\n}"
#guard fractRust.print = "pub fn fract_of(x: f32) -> f32 {\n    (x) - (x.floor())\n}"
#guard floorWgsl.print = "fn floor_of(x: f32) -> f32 {\n    return floor(x);\n}"
#guard fractWgsl.print = "fn fract_of(x: f32) -> f32 {\n    return (x) - (floor(x));\n}"

end PosterizeF32
