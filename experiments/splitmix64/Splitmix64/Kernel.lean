import Splitmix64.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The SplitMix64 step in Rust and WGSL

`nextRust` and `nextWgsl` are the outputs of the checked lowerings of the evidentc library
(`Evidentc.Ir.ArrayProgram.toRust?`, `Evidentc.Ir.ArrayProgram.toWgsl?`) on `nextProgram` after
the rewrites of `Evidentc.Ir.ArrayProgram.rewrite` (a subexpression that occurs more than once,
such as a product of 16-bit halves that `mulHi` has twice, computed once by a declaration).
Both compute with `u32` words only: Rust with `wrapping_add`, `wrapping_mul`, `^`, `<<`, `>>`
and `if`, WGSL with `+`, `*`, `^`, `<<`, `>>` and `select`. The theorems below compose the
lowering theorems with the rewrite (`Ir.ArrayProgram.rewrite_toRust?_eval`,
`Ir.ArrayProgram.rewrite_toWgsl?_eval`) and with `nextProgram_eval`: each AST returns the halves
of the reference on the halves of every state. None of them trusts `Lean.ofReduceBool`.
-/

namespace Splitmix64

open Evidentc Evidentc.Ir

def nextFnName : String := "splitmix64_next"

/-- `nextProgram` after the rewrites, and the record of what they applied (the manifest member
`rewrites`). -/
def nextRewrite : Ir.ArrayProgram × Ir.Log := nextProgram.rewrite

/-- The rewritten program is checked, since `nextProgram` is (`Ir.ArrayProgram.rewrite_checked`). -/
theorem nextRewrite_checked : nextRewrite.1.checked = true :=
  Ir.ArrayProgram.rewrite_checked _ nextProgram_checked

/-- The rewritten program, by name. `Ir.ArrayProgram.rewrite` returns a pair whose first
component is the constant `nextProgram.rewritten`, so this name unfolds to the same term as
`nextProgram.rewrite.1` without the kernel evaluating the rewrite, and the theorems below
state facts about the name. Deciding `nextRewritten.checked` by evaluation in the kernel
(`decide +kernel`) evaluates the rewrite; `check.sh` shows that it exceeds the memory bound
under which this package builds. -/
def nextRewritten : Ir.ArrayProgram := nextProgram.rewrite.1

/-- The rewritten program is checked, from `nextProgram_checked`, which `decide` shows on the
program before the rewrite (`Ir.ArrayProgram.rewrite_checked`). -/
theorem nextRewritten_checked : nextRewritten.checked = true :=
  Ir.ArrayProgram.rewrite_checked _ nextProgram_checked

/-- The rewritten program returns what `nextProgram` returns (`Ir.ArrayProgram.rewrite_eval`). -/
theorem nextRewritten_eval (args : List (BitVec 32)) :
    nextRewritten.eval args = nextProgram.eval args :=
  Ir.ArrayProgram.rewrite_eval _ _

/-- The Rust AST of the SplitMix64 step. -/
def nextRust : Rust.ArrayFnDef := nextRewritten.toRust nextFnName

/-- The WGSL AST of the SplitMix64 step. -/
def nextWgsl : Wgsl.ArrayFnDef := nextRewritten.toWgsl nextFnName

theorem nextProgram_toRust? : nextRewrite.1.toRust? nextFnName = .ok nextRust := by
  unfold Ir.ArrayProgram.toRust?
  rw [if_pos nextRewrite_checked]
  rfl

theorem nextProgram_toWgsl? : nextRewrite.1.toWgsl? nextFnName = .ok nextWgsl := by
  unfold Ir.ArrayProgram.toWgsl?
  rw [if_pos nextRewrite_checked]
  rfl

/-- The Rust AST returns the halves of the next state and of the output, on the halves of every
state. -/
theorem nextRust_eval (s : BitVec 64) :
    nextRust.eval [U64.hi s, U64.lo s] = some (words (next s)) := by
  rw [Ir.ArrayProgram.rewrite_toRust?_eval nextFnName nextProgram nextRust nextProgram_toRust?,
    nextProgram_eval]

/-- The WGSL AST returns the halves of the next state and of the output, on the halves of every
state. -/
theorem nextWgsl_eval (s : BitVec 64) :
    nextWgsl.eval [U64.hi s, U64.lo s] = some (words (next s)) := by
  rw [Ir.ArrayProgram.rewrite_toWgsl?_eval nextFnName nextProgram nextWgsl nextProgram_toWgsl?,
    nextProgram_eval]

/-- Every `+` and `*` of the WGSL AST has an operand that reads a variable, so none is a
const-expression. -/
theorem nextWgsl_noConstArith : nextWgsl.noConstArith = true :=
  nextRewrite.1.toWgsl?_noConstArith nextFnName nextWgsl nextProgram_toWgsl?

end Splitmix64
