import ChipWord.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The chip-word kernel in Rust and WGSL

`chipWordRust`, `chipWordWgsl`, `state32Rust` and `state32Wgsl` are the outputs of the
checked lowerings of the evidentc library (`Evidentc.Ir.Program.toRust?`,
`Evidentc.Ir.Program.toWgsl?`) on `chipWordProgram` and `state32Program`. The theorems below
compose the lowering theorems (`Ir.Program.toRust?_eval`, `Ir.Program.toWgsl?_eval`) with
`chipWordProgram_eval` and `state32Program_eval`: each AST returns the reference on every
seed. `chipWordRust_eval` and `chipWordWgsl_eval` trust `Lean.ofReduceBool` through
`wAcc_eq_chips` (`bv_decide`); `state32Rust_eval` and `state32Wgsl_eval` do not.
-/

namespace ChipWord

open Evidentc

def chipWordFnName : String := "xorshift32_chip_word"

def state32FnName : String := "xorshift32_state32"

/-- The Rust AST of the chip-word function. -/
def chipWordRust : Rust.U32FnDef := chipWordProgram.toRust chipWordFnName

/-- The WGSL AST of the chip-word function. -/
def chipWordWgsl : Wgsl.U32FnDef := chipWordProgram.toWgsl chipWordFnName

/-- The Rust AST of the state function. -/
def state32Rust : Rust.U32FnDef := state32Program.toRust state32FnName

/-- The WGSL AST of the state function. -/
def state32Wgsl : Wgsl.U32FnDef := state32Program.toWgsl state32FnName

theorem chipWordProgram_toRust? : chipWordProgram.toRust? chipWordFnName = .ok chipWordRust := by
  unfold Ir.Program.toRust?
  rw [if_pos chipWordProgram_checked]
  rfl

theorem chipWordProgram_toWgsl? : chipWordProgram.toWgsl? chipWordFnName = .ok chipWordWgsl := by
  unfold Ir.Program.toWgsl?
  rw [if_pos chipWordProgram_checked]
  rfl

theorem state32Program_toRust? : state32Program.toRust? state32FnName = .ok state32Rust := by
  unfold Ir.Program.toRust?
  rw [if_pos state32Program_checked]
  rfl

theorem state32Program_toWgsl? : state32Program.toWgsl? state32FnName = .ok state32Wgsl := by
  unfold Ir.Program.toWgsl?
  rw [if_pos state32Program_checked]
  rfl

/-- The Rust AST of the chip-word function returns the reference chip word on every seed. -/
theorem chipWordRust_eval (seed : BitVec 32) : chipWordRust.eval [seed] = some (chips seed) := by
  rw [chipWordProgram.toRust?_eval chipWordFnName chipWordRust chipWordProgram_toRust?,
    chipWordProgram_eval]

/-- The WGSL AST of the chip-word function returns the reference chip word on every seed. -/
theorem chipWordWgsl_eval (seed : BitVec 32) : chipWordWgsl.eval [seed] = some (chips seed) := by
  rw [chipWordProgram.toWgsl?_eval chipWordFnName chipWordWgsl chipWordProgram_toWgsl?,
    chipWordProgram_eval]

/-- The Rust AST of the state function returns `step^32 seed` on every seed. -/
theorem state32Rust_eval (seed : BitVec 32) : state32Rust.eval [seed] = some (state32 seed) := by
  rw [state32Program.toRust?_eval state32FnName state32Rust state32Program_toRust?,
    state32Program_eval]

/-- The WGSL AST of the state function returns `step^32 seed` on every seed. -/
theorem state32Wgsl_eval (seed : BitVec 32) : state32Wgsl.eval [seed] = some (state32 seed) := by
  rw [state32Program.toWgsl?_eval state32FnName state32Wgsl state32Program_toWgsl?,
    state32Program_eval]

end ChipWord
