import Crc16.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The CRC kernel in Rust and WGSL

`crcRust` and `crcWgsl` are the outputs of the checked lowerings on `crcProgram`.
`crcRust_eval` and `crcWgsl_eval` compose the lowering theorems
(`Ir.Program.toRust?_eval`, `Ir.Program.toWgsl?_eval`) with `crcProgram_eval`: each AST
returns `crcMagicId magic id` on every `magic` and `id`. Through `crcProgram_eval` they
trust `Lean.ofReduceBool` (`bv_decide`).

The straight-line IR and its lowerings live in the evidentc library (`Evidentc.Ir`,
`Evidentc.Ir.RustLower`, `Evidentc.Ir.WgslLower`). The theorems `Crc16.Ir.Program.toRust_eval`
and the five after it restate the lowering theorems of that library under the names that
the crate's manifest cites; each is proven by the library theorem of the same suffix.
-/

namespace Crc16

open Evidentc

/-! ## The lowering theorems, under the names the manifest cites -/

theorem Ir.Program.toRust_eval (name : String) (p : Ir.Program) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.toRust name).eval args = p.eval args :=
  Evidentc.Ir.Program.toRust_eval name p h args

theorem Ir.Program.toRust?_eval (name : String) (p : Ir.Program) (f : Rust.U32FnDef)
    (hf : p.toRust? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args :=
  Evidentc.Ir.Program.toRust?_eval name p f hf args

theorem Ir.Program.toRust?_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, p.toRust? name = .ok f) ↔ p.checked = true :=
  Evidentc.Ir.Program.toRust?_ok_iff name p

theorem Ir.Program.toWgsl_eval (name : String) (p : Ir.Program) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.toWgsl name).eval args = p.eval args :=
  Evidentc.Ir.Program.toWgsl_eval name p h args

theorem Ir.Program.toWgsl?_eval (name : String) (p : Ir.Program) (f : Wgsl.U32FnDef)
    (hf : p.toWgsl? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args :=
  Evidentc.Ir.Program.toWgsl?_eval name p f hf args

theorem Ir.Program.toWgsl?_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, p.toWgsl? name = .ok f) ↔ p.checked = true :=
  Evidentc.Ir.Program.toWgsl?_ok_iff name p

/-! ## The kernel -/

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
