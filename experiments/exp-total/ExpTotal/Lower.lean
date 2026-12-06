import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import ExpTotal.Program

/-!
# `exp_total` in Rust and WGSL (H10)

`rust` and `wgsl` are the outputs of the checked lowerings of the evidentc library on
`ExpTotal.program`. `rust_evalF32` and `wgsl_evalF32` prove that each AST returns
`ExpTotal.value ops x` over every binary32 interface `ops`, on every argument. Whether Rust's
and WGSL's operations are those of one interface is not proven here: the generator records it as
assumed claims.

This module depends on Lean core and evidentc only.
-/

namespace ExpTotal

open Evidentc Evidentc.Ir

/-- The name of the emitted function. -/
def fnName : String := "exp_total"

def rust : Rust.F32FnDef := program.toRust fnName
def wgsl : Wgsl.F32FnDef := program.toWgsl fnName

theorem toRust?_eq : program.toRust? fnName = .ok rust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos program_checked]
  rfl

theorem toWgsl?_eq : program.toWgsl? fnName = .ok wgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- **H10**: the Rust AST returns the program's value over every binary32 interface. -/
theorem rust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    rust.evalF32 ops [.inr x] = value ops x := by
  rw [Ir.F32Program.toRust?_eval ops fnName program rust toRust?_eq, program_evalWith]

/-- **H10**: the WGSL AST returns the program's value over every binary32 interface. -/
theorem wgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    wgsl.evalF32 ops [.inr x] = value ops x := by
  rw [Ir.F32Program.toWgsl?_eval ops fnName program wgsl toWgsl?_eq, program_evalWith]

/-- No `+`, `-`, `*`, `/` or `trunc` of the WGSL AST is a const-expression. -/
theorem wgsl_noConstArith : wgsl.noConstArith = true :=
  program.toWgsl?_noConstArith fnName wgsl toWgsl?_eq

end ExpTotal
