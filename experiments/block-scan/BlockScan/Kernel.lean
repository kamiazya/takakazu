import BlockScan.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The block step in Rust and WGSL

`blockStepRust` and `blockStepWgsl` are the outputs of the checked lowerings of the evidentc
library (`Evidentc.Ir.ArrayProgram.toRust?`, `Evidentc.Ir.ArrayProgram.toWgsl?`) on `program`.
Both targets use `^`, `&`, `<<` and `>>` as operators; the complement becomes `^ 4294967295`
(`Evidentc.Ir.not_eq_xor_allOnes`), and the `select` becomes `if` in Rust and `select` in WGSL.
The theorems below compose the lowering theorems (`Ir.ArrayProgram.toRust?_eval`,
`Ir.ArrayProgram.toWgsl?_eval`) with `program_eval` and `program_chain`. None of them trusts
`Lean.ofReduceBool`.
-/

namespace BlockScan

open Evidentc Evidentc.Ir

def fnName : String := "block_step"

/-- The Rust AST of the block step. -/
def blockStepRust : Rust.ArrayFnDef := program.toRust fnName

/-- The WGSL AST of the block step. -/
def blockStepWgsl : Wgsl.ArrayFnDef := program.toWgsl fnName

theorem program_toRust? : program.toRust? fnName = .ok blockStepRust := by
  unfold Ir.ArrayProgram.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? fnName = .ok blockStepWgsl := by
  unfold Ir.ArrayProgram.toWgsl?
  rw [if_pos program_checked]
  rfl

/-- The Rust AST returns the reference block step on the masks from the state `s != 0`, on
every four words. -/
theorem blockStepRust_eval (q sep nl s : BitVec 32) :
    blockStepRust.eval [q, sep, nl, s] = some (words (blockRef q sep nl (s != 0))) := by
  rw [program.toRust?_eval fnName blockStepRust program_toRust?, program_eval]

/-- The WGSL AST returns the reference block step on the masks from the state `s != 0`, on
every four words. -/
theorem blockStepWgsl_eval (q sep nl s : BitVec 32) :
    blockStepWgsl.eval [q, sep, nl, s] = some (words (blockRef q sep nl (s != 0))) := by
  rw [program.toWgsl?_eval fnName blockStepWgsl program_toWgsl?, program_eval]

/-- The composition, on the Rust AST: two calls of `block_step`, the second from the outgoing
state word of the first, return the masks and the outgoing state of one reference scan over the
64 positions of the concatenated masks. -/
theorem blockStepRust_chain (ql sl nl qh sh nh s a₁ b₁ c₁ a₂ b₂ c₂ : BitVec 32)
    (h₁ : blockStepRust.eval [ql, sl, nl, s] = some [a₁, b₁, c₁])
    (h₂ : blockStepRust.eval [qh, sh, nh, c₁] = some [a₂, b₂, c₂]) :
    blockRef (qh ++ ql) (sh ++ sl) (nh ++ nl) (s != 0) = ⟨a₂ ++ a₁, b₂ ++ b₁, c₂ != 0⟩ := by
  rw [program.toRust?_eval fnName blockStepRust program_toRust?] at h₁ h₂
  exact program_chain ql sl nl qh sh nh s a₁ b₁ c₁ a₂ b₂ c₂ h₁ h₂

/-- The composition, on the WGSL AST: as `blockStepRust_chain`. -/
theorem blockStepWgsl_chain (ql sl nl qh sh nh s a₁ b₁ c₁ a₂ b₂ c₂ : BitVec 32)
    (h₁ : blockStepWgsl.eval [ql, sl, nl, s] = some [a₁, b₁, c₁])
    (h₂ : blockStepWgsl.eval [qh, sh, nh, c₁] = some [a₂, b₂, c₂]) :
    blockRef (qh ++ ql) (sh ++ sl) (nh ++ nl) (s != 0) = ⟨a₂ ++ a₁, b₂ ++ b₁, c₂ != 0⟩ := by
  rw [program.toWgsl?_eval fnName blockStepWgsl program_toWgsl?] at h₁ h₂
  exact program_chain ql sl nl qh sh nh s a₁ b₁ c₁ a₂ b₂ c₂ h₁ h₂

/-- Every `+` and `*` of the WGSL AST has an operand that reads a variable, so none is a
const-expression (there are none). -/
theorem blockStepWgsl_noConstArith : blockStepWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith fnName blockStepWgsl program_toWgsl?

end BlockScan
