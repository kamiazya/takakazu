import PrefixXor.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The prefix XOR in Rust and WGSL

`prefixXorRust`, `prefixXor64Rust`, `prefixXorWgsl` and `prefixXor64Wgsl` are the outputs of
the checked lowerings of the evidentc library (`Evidentc.Ir.ArrayProgram.toRust?`,
`Evidentc.Ir.ArrayProgram.toWgsl?`) on `program` and `program64`. Both targets use `^`, `<<`
and `>>` as operators; the complement becomes `^ 4294967295` (`Evidentc.Ir.not_eq_xor_allOnes`),
and the `select` becomes `if` in Rust and `select` in WGSL. The theorems below compose the
lowering theorems (`Ir.ArrayProgram.toRust?_eval`, `Ir.ArrayProgram.toWgsl?_eval`) with
`program_eval`, `program64_eval` and `program_chain`. None of them trusts `Lean.ofReduceBool`.
-/

namespace PrefixXor

open Evidentc Evidentc.Ir

def fnName : String := "prefix_xor"

def fn64Name : String := "prefix_xor_u64"

/-- The Rust AST of the prefix XOR of a word. -/
def prefixXorRust : Rust.ArrayFnDef := program.toRust fnName

/-- The Rust AST of the prefix XOR of a `u64` mask as two words. -/
def prefixXor64Rust : Rust.ArrayFnDef := program64.toRust fn64Name

/-- The WGSL AST of the prefix XOR of a word. -/
def prefixXorWgsl : Wgsl.ArrayFnDef := program.toWgsl fnName

/-- The WGSL AST of the prefix XOR of a `u64` mask as two words. -/
def prefixXor64Wgsl : Wgsl.ArrayFnDef := program64.toWgsl fn64Name

theorem program_toRust? : program.toRust? fnName = .ok prefixXorRust := by
  unfold Ir.ArrayProgram.toRust?
  rw [if_pos program_checked]
  rfl

theorem program64_toRust? : program64.toRust? fn64Name = .ok prefixXor64Rust := by
  unfold Ir.ArrayProgram.toRust?
  rw [if_pos program64_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? fnName = .ok prefixXorWgsl := by
  unfold Ir.ArrayProgram.toWgsl?
  rw [if_pos program_checked]
  rfl

theorem program64_toWgsl? : program64.toWgsl? fn64Name = .ok prefixXor64Wgsl := by
  unfold Ir.ArrayProgram.toWgsl?
  rw [if_pos program64_checked]
  rfl

/-- The Rust AST returns the prefix XOR of `q` from the state `s != 0`, on every pair of words. -/
theorem prefixXorRust_eval (q s : BitVec 32) :
    prefixXorRust.eval [q, s] = some (words (prefixXor q (s != 0))) := by
  rw [program.toRust?_eval fnName prefixXorRust program_toRust?, program_eval]

/-- The WGSL AST returns the prefix XOR of `q` from the state `s != 0`, on every pair of words. -/
theorem prefixXorWgsl_eval (q s : BitVec 32) :
    prefixXorWgsl.eval [q, s] = some (words (prefixXor q (s != 0))) := by
  rw [program.toWgsl?_eval fnName prefixXorWgsl program_toWgsl?, program_eval]

/-- The Rust AST of the `u64` function returns the halves of the prefix XOR of every 64-bit
mask `q` from the state `s != 0`, on the halves of `q` and every state word. -/
theorem prefixXor64Rust_eval (q : BitVec 64) (s : BitVec 32) :
    prefixXor64Rust.eval [U64.hi q, U64.lo q, s] = some (words64 (prefixXor q (s != 0))) := by
  rw [program64.toRust?_eval fn64Name prefixXor64Rust program64_toRust?, program64_eval]

/-- The WGSL AST of the `u64` function returns the halves of the prefix XOR of every 64-bit
mask `q` from the state `s != 0`, on the halves of `q` and every state word. -/
theorem prefixXor64Wgsl_eval (q : BitVec 64) (s : BitVec 32) :
    prefixXor64Wgsl.eval [U64.hi q, U64.lo q, s] = some (words64 (prefixXor q (s != 0))) := by
  rw [program64.toWgsl?_eval fn64Name prefixXor64Wgsl program64_toWgsl?, program64_eval]

/-- The composition, on the WGSL AST: two calls of `prefix_xor`, the second on the outgoing
state word of the first, return the masks and the outgoing state of one prefix XOR over the
concatenation of the two words. -/
theorem prefixXorWgsl_chain (lo hi s m₁ c₁ m₂ c₂ : BitVec 32)
    (h₁ : prefixXorWgsl.eval [lo, s] = some [m₁, c₁])
    (h₂ : prefixXorWgsl.eval [hi, c₁] = some [m₂, c₂]) :
    prefixXor (hi ++ lo) (s != 0) = (m₂ ++ m₁, c₂ != 0) := by
  rw [program.toWgsl?_eval fnName prefixXorWgsl program_toWgsl?] at h₁ h₂
  exact program_chain lo hi s m₁ c₁ m₂ c₂ h₁ h₂

/-- The composition, on the Rust AST: as `prefixXorWgsl_chain`. -/
theorem prefixXorRust_chain (lo hi s m₁ c₁ m₂ c₂ : BitVec 32)
    (h₁ : prefixXorRust.eval [lo, s] = some [m₁, c₁])
    (h₂ : prefixXorRust.eval [hi, c₁] = some [m₂, c₂]) :
    prefixXor (hi ++ lo) (s != 0) = (m₂ ++ m₁, c₂ != 0) := by
  rw [program.toRust?_eval fnName prefixXorRust program_toRust?] at h₁ h₂
  exact program_chain lo hi s m₁ c₁ m₂ c₂ h₁ h₂

/-- Every `+` and `*` of the WGSL ASTs has an operand that reads a variable, so none is a
const-expression (there are none). -/
theorem prefixXorWgsl_noConstArith :
    prefixXorWgsl.noConstArith = true ∧ prefixXor64Wgsl.noConstArith = true :=
  ⟨program.toWgsl?_noConstArith fnName prefixXorWgsl program_toWgsl?,
    program64.toWgsl?_noConstArith fn64Name prefixXor64Wgsl program64_toWgsl?⟩

end PrefixXor
