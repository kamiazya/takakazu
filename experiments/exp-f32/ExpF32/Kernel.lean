import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Ir.Exp

/-!
# The exponential function in Rust and WGSL

The model is `e^x` on an `f32` argument, written as the `f32` program `Evidentc.Ir.Exp.program`
of the shared IR: an argument reduction with `trunc`, a conversion to `u32` and a bit cast, a
polynomial in Horner's form, and a scaling by `2^k` (see `Evidentc/Ir/Exp.lean`). Its value in
the IR's semantics is `Evidentc.Ir.Exp.value Binary32.rne` (`Evidentc.Ir.Exp.program_eval`),
and its error bound against `Real.exp` is `Binary32Real.exp_f32_error`
(`experiments/binary32-real`, with mathlib).

`expRust` and `expWgsl` are the outputs of the checked lowerings of the evidentc library
(`Evidentc.Ir.F32Program.toRust?`, `Evidentc.Ir.F32Program.toWgsl?`). `expRust_evalF32` and
`expWgsl_evalF32` prove that each AST returns `Evidentc.Ir.Exp.value ops x` over every binary32
interface `ops` (`Evidentc.Binary32Ops`), on every argument; with `Binary32.rne` this is the
IR's value. Whether `f32::trunc`, `as u32` and `f32::from_bits`, and WGSL's `trunc`, `u32` and
`bitcast<f32>`, are the operations of one interface is not proven here: the generator records
it as assumed claims. The program has no shared subexpression for the rewrite of
`Evidentc.Ir.F32Program.rewrite` to compute once, so it is lowered as written.

This module depends on Lean core and evidentc only.
-/

namespace ExpF32

open Evidentc Evidentc.Ir

/-- The name of the emitted function. -/
def fnName : String := "exp_f32"

/-- The Rust AST of the function. -/
def expRust : Rust.F32FnDef := Exp.program.toRust fnName

/-- The WGSL AST of the function. -/
def expWgsl : Wgsl.F32FnDef := Exp.program.toWgsl fnName

theorem program_toRust? : Exp.program.toRust? fnName = .ok expRust := by
  unfold Ir.F32Program.toRust?
  rw [if_pos Exp.program_checked]
  rfl

theorem program_toWgsl? : Exp.program.toWgsl? fnName = .ok expWgsl := by
  unfold Ir.F32Program.toWgsl?
  rw [if_pos Exp.program_checked]
  rfl

/-- The Rust AST returns the program's value over every binary32 interface. -/
theorem expRust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    expRust.evalF32 ops [.inr x] = Exp.value ops x := by
  rw [Ir.F32Program.toRust?_eval ops fnName Exp.program expRust program_toRust?,
    Exp.program_evalWith]

/-- The WGSL AST returns the program's value over every binary32 interface. -/
theorem expWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    expWgsl.evalF32 ops [.inr x] = Exp.value ops x := by
  rw [Ir.F32Program.toWgsl?_eval ops fnName Exp.program expWgsl program_toWgsl?,
    Exp.program_evalWith]

/-- No `+`, `-`, `*` or `trunc` of the WGSL AST is a const-expression. -/
theorem expWgsl_noConstArith : expWgsl.noConstArith = true :=
  Exp.program.toWgsl?_noConstArith fnName expWgsl program_toWgsl?

end ExpF32
