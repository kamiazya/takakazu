import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The length of a 2-D vector in Rust and WGSL

The model is the Euclidean length `√(x² + y²)` of the vector `(x, y)`, written as an `f32`
program of the shared IR (`program`): `x * x + y * y`, then its square root (`Ir.FExpr.sqrt`),
each operation rounded once in binary32 with round-to-nearest-even (`Evidentc.Binary32.rne`;
the square root is `Evidentc.Binary32.sqrt`). There is no shared subexpression to compute
once, so the program is lowered as written, without the rewrites of
`Evidentc.Ir.F32Program.rewrite`.

`lengthRust` and `lengthWgsl` are the outputs of the checked lowerings of the evidentc library
(`Evidentc.Ir.F32Program.toRust?`, `Evidentc.Ir.F32Program.toWgsl?`). `lengthRust_evalF32` and
`lengthWgsl_evalF32` prove that each AST returns `sqrt(x * x + y * y)` over every binary32
interface `ops` (`Evidentc.Binary32Ops`), on every pair of arguments; with `Binary32.rne` this
is the IR's value (`program_eval`). Whether `f32::sqrt` and WGSL's `sqrt` are the operation
`ops.sqrt` of one interface is not proven here: the generator records it as assumed claims.
`VectorLength.Bound` proves the error bound over ℝ (with mathlib).

This module depends on Lean core and evidentc only.
-/

namespace VectorLength

open Evidentc Evidentc.Ir

/-- The name of the emitted function. -/
def fnName : String := "vector_length"

/-- `√(x * x + y * y)` on two `f32` parameters. -/
def program : Ir.F32Program where
  params := [("x", .f32), ("y", .f32)]
  body := []
  decls := []
  result := .sqrt (.add (.mul (.var "x") (.var "x")) (.mul (.var "y") (.var "y")))

theorem program_checked : program.checked = true := by decide

/-- The program over every binary32 interface: `sqrt(x * x + y * y)`, four roundings. -/
theorem program_evalWith {F : Type} (ops : Binary32Ops F) (x y : F) :
    program.evalWith ops [.inr x, .inr y] = some (ops.sqrt (ops.add (ops.mul x x) (ops.mul y y))) :=
  rfl

/-- The IR's value: binary32 with round-to-nearest-even, on every pair of bit patterns. -/
theorem program_eval (x y : BitVec 32) :
    program.eval [.inr x, .inr y] =
      some (Binary32.sqrt (Binary32.add (Binary32.mul x x) (Binary32.mul y y))) :=
  rfl

/-- The Rust AST of the function. -/
def lengthRust : Rust.F32FnDef := program.toRust fnName

/-- The WGSL AST of the function. -/
def lengthWgsl : Wgsl.F32FnDef := program.toWgsl fnName

theorem program_toRust? : program.toRust? fnName = .ok lengthRust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? fnName = .ok lengthWgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- The Rust AST returns `sqrt(x * x + y * y)` over every binary32 interface. -/
theorem lengthRust_evalF32 {F : Type} (ops : Binary32Ops F) (x y : F) :
    lengthRust.evalF32 ops [.inr x, .inr y] = some (ops.sqrt (ops.add (ops.mul x x) (ops.mul y y))) := by
  rw [Ir.F32Program.toRust?_eval ops fnName program lengthRust program_toRust?, program_evalWith]

/-- The WGSL AST returns `sqrt(x * x + y * y)` over every binary32 interface. -/
theorem lengthWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x y : F) :
    lengthWgsl.evalF32 ops [.inr x, .inr y] = some (ops.sqrt (ops.add (ops.mul x x) (ops.mul y y))) := by
  rw [Ir.F32Program.toWgsl?_eval ops fnName program lengthWgsl program_toWgsl?, program_evalWith]

/-- No `+`, `*` or `sqrt` of the WGSL AST is a const-expression. -/
theorem lengthWgsl_noConstArith : lengthWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith fnName lengthWgsl program_toWgsl?

end VectorLength
