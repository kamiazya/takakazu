import Crc16.Model
import Crc16.RustLower
import Crc16.WgslLower

/-!
# The CRC kernel in Rust and WGSL

`crcRust` and `crcWgsl` are the outputs of the checked lowerings on `crcProgram`.
`crcRust_eval` and `crcWgsl_eval` compose the lowering theorems
(`Ir.Program.toRust?_eval`, `Ir.Program.toWgsl?_eval`) with `crcProgram_eval`: each AST
returns `crcMagicId magic id` on every `magic` and `id`. Through `crcProgram_eval` they
trust `Lean.ofReduceBool` (`bv_decide`).
-/

namespace Crc16

open Evidentc

def crcFnName : String := "crc16_ccitt_false_magic_id"

/-- The Rust AST of the kernel. -/
def crcRust : Rust.U32FnDef := crcProgram.toRust crcFnName

/-- The WGSL AST of the kernel. -/
def crcWgsl : Wgsl.U32FnDef := crcProgram.toWgsl crcFnName

theorem crcProgram_toRust? : crcProgram.toRust? crcFnName = .ok crcRust := by
  unfold Ir.Program.toRust?
  rw [if_pos crcProgram_checked]
  rfl

theorem crcProgram_toWgsl? : crcProgram.toWgsl? crcFnName = .ok crcWgsl := by
  unfold Ir.Program.toWgsl?
  rw [if_pos crcProgram_checked]
  rfl

/-- The Rust AST of the kernel returns the reference CRC on every input. -/
theorem crcRust_eval (magic id : BitVec 32) :
    crcRust.eval [magic, id] = some (crcMagicId magic id) := by
  rw [crcProgram.toRust?_eval crcFnName crcRust crcProgram_toRust?, crcProgram_eval]

/-- The WGSL AST of the kernel returns the reference CRC on every input. -/
theorem crcWgsl_eval (magic id : BitVec 32) :
    crcWgsl.eval [magic, id] = some (crcMagicId magic id) := by
  rw [crcProgram.toWgsl?_eval crcFnName crcWgsl crcProgram_toWgsl?, crcProgram_eval]

end Crc16
