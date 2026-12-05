import TilePattern.Kernel
import TilePattern.Proof

/-!
# The masked function in Rust and WGSL

`maskedRust` and `maskedWgsl` are the outputs of the checked lowerings of the evidentc library
(`Evidentc.Ir.Program.toRust?`, `Evidentc.Ir.Program.toWgsl?`) on `programMasked`, as
`tileRust` and `tileWgsl` are on `program`. The theorems compose the lowering theorems with
`programMasked_eval`: each AST returns the masked model `referenceMasked` on every nine words.
None uses `bv_decide`.
-/

namespace TilePattern

open Evidentc

def maskedFnName : String := "tile_pattern_masked_word"

/-- The Rust AST of the masked program. -/
def maskedRust : Rust.U32FnDef := programMasked.toRust maskedFnName

/-- The WGSL AST of the masked program. -/
def maskedWgsl : Wgsl.U32FnDef := programMasked.toWgsl maskedFnName

theorem programMasked_toRust? : programMasked.toRust? maskedFnName = .ok maskedRust := by
  unfold Ir.Program.toRust?
  rw [if_pos programMasked_checked]
  rfl

theorem programMasked_toWgsl? : programMasked.toWgsl? maskedFnName = .ok maskedWgsl := by
  unfold Ir.Program.toWgsl?
  rw [if_pos programMasked_checked]
  rfl

/-- The Rust AST returns the masked model on every nine words. -/
theorem maskedRust_eval (g0 g1 w channels mask width scale amp word : BitVec 32) :
    maskedRust.eval [g0, g1, w, channels, mask, width, scale, amp, word] =
      some (BitVec.ofNat 32 (referenceMasked g0.toNat g1.toNat w.toNat channels.toNat mask.toNat
        width.toNat scale.toNat amp.toNat word.toNat)) := by
  rw [programMasked.toRust?_eval maskedFnName maskedRust programMasked_toRust?, programMasked_eval]

/-- The WGSL AST returns the masked model on every nine words. -/
theorem maskedWgsl_eval (g0 g1 w channels mask width scale amp word : BitVec 32) :
    maskedWgsl.eval [g0, g1, w, channels, mask, width, scale, amp, word] =
      some (BitVec.ofNat 32 (referenceMasked g0.toNat g1.toNat w.toNat channels.toNat mask.toNat
        width.toNat scale.toNat amp.toNat word.toNat)) := by
  rw [programMasked.toWgsl?_eval maskedFnName maskedWgsl programMasked_toWgsl?, programMasked_eval]

/-- Every `+` and `*` of the WGSL AST has an operand that reads a variable, so none is a
const-expression. -/
theorem maskedWgsl_noConstArith : maskedWgsl.noConstArith = true :=
  programMasked.toWgsl?_noConstArith maskedFnName maskedWgsl programMasked_toWgsl?

/-- With the mask all ones and at most 32 channels, the Rust AST of the masked function returns
what the Rust AST of `tile_pattern_word` returns. -/
theorem maskedRust_allOnes (g0 g1 w channels width scale amp word : BitVec 32)
    (h : channels.toNat ≤ 32) :
    maskedRust.eval [g0, g1, w, channels, 0xFFFFFFFF, width, scale, amp, word] =
      tileRust.eval [g0, g1, w, channels, width, scale, amp, word] := by
  rw [programMasked.toRust?_eval maskedFnName maskedRust programMasked_toRust?, tileRust_eval,
    programMasked_allOnes _ _ _ _ _ _ _ _ h]

/-- With the mask all ones and at most 32 channels, the WGSL AST of the masked function returns
what the WGSL AST of `tile_pattern_word` returns. -/
theorem maskedWgsl_allOnes (g0 g1 w channels width scale amp word : BitVec 32)
    (h : channels.toNat ≤ 32) :
    maskedWgsl.eval [g0, g1, w, channels, 0xFFFFFFFF, width, scale, amp, word] =
      tileWgsl.eval [g0, g1, w, channels, width, scale, amp, word] := by
  rw [programMasked.toWgsl?_eval maskedFnName maskedWgsl programMasked_toWgsl?, tileWgsl_eval,
    programMasked_allOnes _ _ _ _ _ _ _ _ h]

end TilePattern
