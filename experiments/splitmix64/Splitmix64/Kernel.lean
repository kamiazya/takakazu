import Splitmix64.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The SplitMix64 step in Rust and WGSL

`nextRust` and `nextWgsl` are the outputs of the checked lowerings of the evidentc library
(`Evidentc.Ir.ArrayProgram.toRust?`, `Evidentc.Ir.ArrayProgram.toWgsl?`) on `nextProgram`. Both
compute with `u32` words only: Rust with `wrapping_add`, `wrapping_mul`, `^`, `<<`, `>>` and
`if`, WGSL with `+`, `*`, `^`, `<<`, `>>` and `select`. The theorems below compose the lowering
theorems (`Ir.ArrayProgram.toRust?_eval`, `Ir.ArrayProgram.toWgsl?_eval`) with
`nextProgram_eval`: each AST returns the halves of the reference on the halves of every state.
None of them trusts `Lean.ofReduceBool`.
-/

namespace Splitmix64

open Evidentc Evidentc.Ir

def nextFnName : String := "splitmix64_next"

/-- The Rust AST of the SplitMix64 step. -/
def nextRust : Rust.ArrayFnDef := nextProgram.toRust nextFnName

/-- The WGSL AST of the SplitMix64 step. -/
def nextWgsl : Wgsl.ArrayFnDef := nextProgram.toWgsl nextFnName

theorem nextProgram_toRust? : nextProgram.toRust? nextFnName = .ok nextRust := by
  unfold Ir.ArrayProgram.toRust?
  rw [if_pos nextProgram_checked]
  rfl

theorem nextProgram_toWgsl? : nextProgram.toWgsl? nextFnName = .ok nextWgsl := by
  unfold Ir.ArrayProgram.toWgsl?
  rw [if_pos nextProgram_checked]
  rfl

/-- The Rust AST returns the halves of the next state and of the output, on the halves of every
state. -/
theorem nextRust_eval (s : BitVec 64) :
    nextRust.eval [U64.hi s, U64.lo s] = some (words (next s)) := by
  rw [nextProgram.toRust?_eval nextFnName nextRust nextProgram_toRust?, nextProgram_eval]

/-- The WGSL AST returns the halves of the next state and of the output, on the halves of every
state. -/
theorem nextWgsl_eval (s : BitVec 64) :
    nextWgsl.eval [U64.hi s, U64.lo s] = some (words (next s)) := by
  rw [nextProgram.toWgsl?_eval nextFnName nextWgsl nextProgram_toWgsl?, nextProgram_eval]

/-- Every `+` and `*` of the WGSL AST has an operand that reads a variable, so none is a
const-expression. -/
theorem nextWgsl_noConstArith : nextWgsl.noConstArith = true :=
  nextProgram.toWgsl?_noConstArith nextFnName nextWgsl nextProgram_toWgsl?

end Splitmix64
