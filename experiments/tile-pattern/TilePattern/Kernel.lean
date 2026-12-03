import TilePattern.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The tiled pattern in Rust and WGSL

`tileRust` and `tileWgsl` are the outputs of the checked lowerings of the evidentc library
(`Evidentc.Ir.Program.toRust?`, `Evidentc.Ir.Program.toWgsl?`) on `program`. `/` and `%` become
the same operators of both targets, with the guarded divisor `if d == 0u32 { 1u32 } else { d }`
in Rust and `select(d, 1u, d == 0u)` in WGSL; the shifts by an expression become `>>` and `<<`
with the amount `(!k) & 31` (written `(k ^ 4294967295) & 31`) or `(j << 3) & 24`. The theorems
below compose the lowering theorems (`Ir.Program.toRust?_eval`, `Ir.Program.toWgsl?_eval`): each
AST returns what the program returns on every list of arguments. None uses `bv_decide`.
-/

namespace TilePattern

open Evidentc

def fnName : String := "tile_pattern_word"

/-- The Rust AST of the program. -/
def tileRust : Rust.U32FnDef := program.toRust fnName

/-- The WGSL AST of the program. -/
def tileWgsl : Wgsl.U32FnDef := program.toWgsl fnName

theorem program_toRust? : program.toRust? fnName = .ok tileRust := by
  unfold Ir.Program.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? fnName = .ok tileWgsl := by
  unfold Ir.Program.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- The Rust AST returns what the program returns, on every list of arguments. -/
theorem tileRust_eval (args : List (BitVec 32)) : tileRust.eval args = program.eval args :=
  program.toRust?_eval fnName tileRust program_toRust? args

/-- The WGSL AST returns what the program returns, on every list of arguments. -/
theorem tileWgsl_eval (args : List (BitVec 32)) : tileWgsl.eval args = program.eval args :=
  program.toWgsl?_eval fnName tileWgsl program_toWgsl? args

/-- Every `+` and `*` of the WGSL AST has an operand that reads a variable, so none is a
const-expression. -/
theorem tileWgsl_noConstArith : tileWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith fnName tileWgsl program_toWgsl?

end TilePattern
