import TilePattern.Kernel
import TilePattern.Pixel

/-!
# The pixel function in Rust and WGSL

`pixelRust` and `pixelWgsl` are the outputs of the checked lowerings of the evidentc library
(`Evidentc.Ir.Program.toRust?`, `Evidentc.Ir.Program.toWgsl?`) on `programPixel`, as
`maskedRust` and `maskedWgsl` are on `programMasked`. The theorems compose the lowering theorems
with `programPixel_eval`: each AST returns the pixel model `referencePixel` on every eight words.
None uses `bv_decide`.
-/

namespace TilePattern

open Evidentc

def pixelFnName : String := "tile_pattern_masked_pixel"

/-- The Rust AST of the pixel program. -/
def pixelRust : Rust.U32FnDef := programPixel.toRust pixelFnName

/-- The WGSL AST of the pixel program. -/
def pixelWgsl : Wgsl.U32FnDef := programPixel.toWgsl pixelFnName

theorem programPixel_toRust? : programPixel.toRust? pixelFnName = .ok pixelRust := by
  unfold Ir.Program.toRust?
  rw [if_pos programPixel_checked]
  rfl

theorem programPixel_toWgsl? : programPixel.toWgsl? pixelFnName = .ok pixelWgsl := by
  unfold Ir.Program.toWgsl?
  rw [if_pos programPixel_checked]
  rfl

/-- The Rust AST returns the pixel model on every eight words. -/
theorem pixelRust_eval (g0 g1 x y mask scale amp pixel : BitVec 32) :
    pixelRust.eval [g0, g1, x, y, mask, scale, amp, pixel] =
      some (BitVec.ofNat 32 (referencePixel g0.toNat g1.toNat x.toNat y.toNat mask.toNat
        scale.toNat amp.toNat pixel.toNat)) := by
  rw [programPixel.toRust?_eval pixelFnName pixelRust programPixel_toRust?, programPixel_eval]

/-- The WGSL AST returns the pixel model on every eight words. -/
theorem pixelWgsl_eval (g0 g1 x y mask scale amp pixel : BitVec 32) :
    pixelWgsl.eval [g0, g1, x, y, mask, scale, amp, pixel] =
      some (BitVec.ofNat 32 (referencePixel g0.toNat g1.toNat x.toNat y.toNat mask.toNat
        scale.toNat amp.toNat pixel.toNat)) := by
  rw [programPixel.toWgsl?_eval pixelFnName pixelWgsl programPixel_toWgsl?, programPixel_eval]

/-- Every `+` and `*` of the WGSL AST has an operand that reads a variable, so none is a
const-expression. -/
theorem pixelWgsl_noConstArith : pixelWgsl.noConstArith = true :=
  programPixel.toWgsl?_noConstArith pixelFnName pixelWgsl programPixel_toWgsl?

end TilePattern
