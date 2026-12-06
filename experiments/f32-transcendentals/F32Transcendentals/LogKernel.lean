import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import F32Transcendentals.Log

/-!
# The natural logarithm in Rust and WGSL

The model is `ln x` on an `f32` argument, written as the `f32` program
`F32Transcendentals.Log.program` of the shared IR (see `F32Transcendentals/Log.lean`). Its
value in the IR's semantics is `F32Transcendentals.Log.value Binary32.rne`
(`F32Transcendentals.Log.program_eval`), and its error bound against `Real.log` is
`ExpF32.LogBound.log_f32_error` (in `experiments/exp-f32`, with mathlib).

`logRust` and `logWgsl` are the outputs of the checked lowerings of the evidentc library.
`logRust_evalF32` and `logWgsl_evalF32` prove that each AST returns
`F32Transcendentals.Log.value ops x` over every binary32 interface `ops`, on every argument.
Whether Rust's and WGSL's operations are those of one interface is not proven here: the
generator records it as assumed claims.

This module depends on Lean core and evidentc only.
-/

namespace F32Transcendentals

open Evidentc Evidentc.Ir

/-- The name of the emitted function. -/
def logFnName : String := "log_f32"

/-- The Rust AST of the function. -/
def logRust : Rust.F32FnDef := Log.program.toRust logFnName

/-- The WGSL AST of the function. -/
def logWgsl : Wgsl.F32FnDef := Log.program.toWgsl logFnName

theorem log_toRust? : Log.program.toRust? logFnName = .ok logRust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos Log.program_checked]
  rfl

theorem log_toWgsl? : Log.program.toWgsl? logFnName = .ok logWgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos Log.program_checked]
  rfl

/-- The Rust AST returns the program's value over every binary32 interface. -/
theorem logRust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    logRust.evalF32 ops [.inr x] = some (Log.value ops x) := by
  rw [Ir.F32Program.toRust?_eval ops logFnName Log.program logRust log_toRust?,
    Log.program_evalWith]

/-- The WGSL AST returns the program's value over every binary32 interface. -/
theorem logWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    logWgsl.evalF32 ops [.inr x] = some (Log.value ops x) := by
  rw [Ir.F32Program.toWgsl?_eval ops logFnName Log.program logWgsl log_toWgsl?,
    Log.program_evalWith]

/-- No `+`, `-`, `*`, `/` or `trunc` of the WGSL AST is a const-expression. -/
theorem logWgsl_noConstArith : logWgsl.noConstArith = true :=
  Log.program.toWgsl?_noConstArith logFnName logWgsl log_toWgsl?

end F32Transcendentals
