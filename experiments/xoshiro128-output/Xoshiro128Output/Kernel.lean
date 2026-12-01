import Xoshiro128Output.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The xoshiro128 output kernels in Rust and WGSL

`plusPlusRust`, `plusPlusWgsl`, `starStarRust` and `starStarWgsl` are the outputs of the
checked lowerings of the evidentc library (`Evidentc.Ir.Program.toRust?`,
`Evidentc.Ir.Program.toWgsl?`) on `plusPlusProgram` and `starStarProgram`. In Rust the
wrapping `+` and `*` and the rotation become `wrapping_add`, `wrapping_mul` and
`rotate_left`; in WGSL they become the `u32` operators `+` and `*`, and two shifts and an
xor. The theorems below compose the lowering theorems (`Ir.Program.toRust?_eval`,
`Ir.Program.toWgsl?_eval`) with `plusPlusProgram_eval` and `starStarProgram_eval`: each AST
returns the reference on every input. None of them trusts `Lean.ofReduceBool`.
-/

namespace Xoshiro128Output

open Evidentc

def plusPlusFnName : String := "xoshiro128pp_output"

def starStarFnName : String := "xoshiro128ss_output"

/-- The Rust AST of the xoshiro128++ output function. -/
def plusPlusRust : Rust.U32FnDef := plusPlusProgram.toRust plusPlusFnName

/-- The WGSL AST of the xoshiro128++ output function. -/
def plusPlusWgsl : Wgsl.U32FnDef := plusPlusProgram.toWgsl plusPlusFnName

/-- The Rust AST of the xoshiro128** output function. -/
def starStarRust : Rust.U32FnDef := starStarProgram.toRust starStarFnName

/-- The WGSL AST of the xoshiro128** output function. -/
def starStarWgsl : Wgsl.U32FnDef := starStarProgram.toWgsl starStarFnName

theorem plusPlusProgram_toRust? : plusPlusProgram.toRust? plusPlusFnName = .ok plusPlusRust := by
  unfold Ir.Program.toRust?
  rw [if_pos plusPlusProgram_checked]
  rfl

theorem plusPlusProgram_toWgsl? : plusPlusProgram.toWgsl? plusPlusFnName = .ok plusPlusWgsl := by
  unfold Ir.Program.toWgsl?
  rw [if_pos plusPlusProgram_checked]
  rfl

theorem starStarProgram_toRust? : starStarProgram.toRust? starStarFnName = .ok starStarRust := by
  unfold Ir.Program.toRust?
  rw [if_pos starStarProgram_checked]
  rfl

theorem starStarProgram_toWgsl? : starStarProgram.toWgsl? starStarFnName = .ok starStarWgsl := by
  unfold Ir.Program.toWgsl?
  rw [if_pos starStarProgram_checked]
  rfl

/-- The Rust AST of the xoshiro128++ output function returns the reference on every input. -/
theorem plusPlusRust_eval (s0 s3 : BitVec 32) :
    plusPlusRust.eval [s0, s3] = some (plusPlus s0 s3) := by
  rw [plusPlusProgram.toRust?_eval plusPlusFnName plusPlusRust plusPlusProgram_toRust?,
    plusPlusProgram_eval]

/-- The WGSL AST of the xoshiro128++ output function returns the reference on every input. -/
theorem plusPlusWgsl_eval (s0 s3 : BitVec 32) :
    plusPlusWgsl.eval [s0, s3] = some (plusPlus s0 s3) := by
  rw [plusPlusProgram.toWgsl?_eval plusPlusFnName plusPlusWgsl plusPlusProgram_toWgsl?,
    plusPlusProgram_eval]

/-- The Rust AST of the xoshiro128** output function returns the reference on every input. -/
theorem starStarRust_eval (s1 : BitVec 32) : starStarRust.eval [s1] = some (starStar s1) := by
  rw [starStarProgram.toRust?_eval starStarFnName starStarRust starStarProgram_toRust?,
    starStarProgram_eval]

/-- The WGSL AST of the xoshiro128** output function returns the reference on every input. -/
theorem starStarWgsl_eval (s1 : BitVec 32) : starStarWgsl.eval [s1] = some (starStar s1) := by
  rw [starStarProgram.toWgsl?_eval starStarFnName starStarWgsl starStarProgram_toWgsl?,
    starStarProgram_eval]

end Xoshiro128Output
