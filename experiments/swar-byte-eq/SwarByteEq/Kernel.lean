import SwarByteEq.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The SWAR byte comparison in Rust and WGSL

`byteEqRust` and `byteEqWgsl` are the outputs of the checked lowerings of the evidentc library
(`Evidentc.Ir.Program.toRust?`, `Evidentc.Ir.Program.toWgsl?`) on `program`. Both use `^`, `&`,
`|` and `>>` as operators; the complement becomes `^ 4294967295` (`Evidentc.Ir.not_eq_xor_allOnes`),
`+` and `*` become `wrapping_add` and `wrapping_mul` in Rust and the `u32` operators in WGSL.
The theorems below compose the lowering theorems (`Ir.Program.toRust?_eval`,
`Ir.Program.toWgsl?_eval`) with `program_eval`: each AST returns the reference mask on every pair
of words. They trust `Lean.ofReduceBool` through `program_eval` (`bv_decide`).
-/

namespace SwarByteEq

open Evidentc

def fnName : String := "byte_eq_mask"

/-- The Rust AST of the byte comparison. -/
def byteEqRust : Rust.U32FnDef := program.toRust fnName

/-- The WGSL AST of the byte comparison. -/
def byteEqWgsl : Wgsl.U32FnDef := program.toWgsl fnName

theorem program_toRust? : program.toRust? fnName = .ok byteEqRust := by
  unfold Ir.Program.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? fnName = .ok byteEqWgsl := by
  unfold Ir.Program.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- The Rust AST returns the reference mask on every pair of words. -/
theorem byteEqRust_eval (w c : BitVec 32) :
    byteEqRust.eval [w, c] = some ((matchMask w (c.setWidth 8)).setWidth 32) := by
  rw [program.toRust?_eval fnName byteEqRust program_toRust?, program_eval]

/-- The WGSL AST returns the reference mask on every pair of words. -/
theorem byteEqWgsl_eval (w c : BitVec 32) :
    byteEqWgsl.eval [w, c] = some ((matchMask w (c.setWidth 8)).setWidth 32) := by
  rw [program.toWgsl?_eval fnName byteEqWgsl program_toWgsl?, program_eval]

/-- Every `+` and `*` of the WGSL AST has an operand that reads a variable, so none is a
const-expression. -/
theorem byteEqWgsl_noConstArith : byteEqWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith fnName byteEqWgsl program_toWgsl?

end SwarByteEq
