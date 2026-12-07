import F32MixSmoothstep.Defs

/-!
# H2: the predicted values, decided by the kernel

The values of PREREGISTRATION.md section 4 (H2), predicted by hand before any computation, each
stated as predicted and decided by the kernel (`decide +kernel`, no native evaluation), in
`Binary32.rne`, with the operands bound as `f32` variables (`mixAt`, `smoothAt`). Bit patterns:
`0x3F800000` is `1.0`, `0x40000000` `2.0`, `0xBF800000` `-1.0`, `0x3F000000` `0.5`, `0x3E800000`
`0.25`, `0xC0000000` `-2.0`, `0x00000000` `+0`, `0x3FC00000` `1.5`, `0xBE800000` `-0.25`,
`0xBF600000` `-0.875`, `0xBF000000` `-0.5`, `0x7F800000` `+∞`, `0xFF800000` `-∞`.
-/

namespace F32MixSmoothstep

open Evidentc Evidentc.Ir

/-- The value of `mix a b t` in `Binary32.rne`, with `a`, `b`, `t` bound to the arguments. -/
def mixAt (a b t : BitVec 32) : Option (BitVec 32) :=
  (mix (.var "a") (.var "b") (.var "t")).evalWith Binary32.rne [] [("a", a), ("b", b), ("t", t)]

/-- The value of `smoothstep lo hi x` in `Binary32.rne`, with the operands bound likewise. -/
def smoothAt (lo hi x : BitVec 32) : Option (BitVec 32) :=
  (smoothstep (.var "lo") (.var "hi") (.var "x")).evalWith Binary32.rne []
    [("lo", lo), ("hi", hi), ("x", x)]

/-- **H2, `mix`.** On `(a, b)` in `(1.0, 2.0)`, `(-1.0, 0.5)`, `(0.25, -2.0)`: `t = 0` gives `a`,
`t = 1` gives `b`, and `t = 0.5` gives `1.5`, `-0.25`, `-0.875`. -/
theorem mix_predicted :
    mixAt 0x3F800000 0x40000000 0x00000000 = some 0x3F800000 ∧
    mixAt 0xBF800000 0x3F000000 0x00000000 = some 0xBF800000 ∧
    mixAt 0x3E800000 0xC0000000 0x00000000 = some 0x3E800000 ∧
    mixAt 0x3F800000 0x40000000 0x3F800000 = some 0x40000000 ∧
    mixAt 0xBF800000 0x3F000000 0x3F800000 = some 0x3F000000 ∧
    mixAt 0x3E800000 0xC0000000 0x3F800000 = some 0xC0000000 ∧
    mixAt 0x3F800000 0x40000000 0x3F000000 = some 0x3FC00000 ∧
    mixAt 0xBF800000 0x3F000000 0x3F000000 = some 0xBE800000 ∧
    mixAt 0x3E800000 0xC0000000 0x3F000000 = some 0xBF600000 := by
  decide +kernel

/-- **H2, `smoothstep 0.0 1.0 x`.** `-0.5`, `+0` and `-∞` give `+0`; `0.5` gives `0.5`; `1.0`,
`2.0` and `+∞` give `1.0`. -/
theorem smoothstep_unit_predicted :
    smoothAt 0x00000000 0x3F800000 0xBF000000 = some 0x00000000 ∧
    smoothAt 0x00000000 0x3F800000 0x00000000 = some 0x00000000 ∧
    smoothAt 0x00000000 0x3F800000 0x3F000000 = some 0x3F000000 ∧
    smoothAt 0x00000000 0x3F800000 0x3F800000 = some 0x3F800000 ∧
    smoothAt 0x00000000 0x3F800000 0x40000000 = some 0x3F800000 ∧
    smoothAt 0x00000000 0x3F800000 0x7F800000 = some 0x3F800000 ∧
    smoothAt 0x00000000 0x3F800000 0xFF800000 = some 0x00000000 := by
  decide +kernel

/-- **H2, `smoothstep 1.0 1.0 x`** (`hi - lo = +0`). `+0` gives `+0` (`-1 / +0 = -∞`), `1.0`
gives `nan` (`+0 / +0`), `2.0` gives `1.0` (`1 / +0 = +∞`). -/
theorem smoothstep_equal_predicted :
    smoothAt 0x3F800000 0x3F800000 0x00000000 = some 0x00000000 ∧
    smoothAt 0x3F800000 0x3F800000 0x3F800000 = some Binary32.nan ∧
    smoothAt 0x3F800000 0x3F800000 0x40000000 = some 0x3F800000 := by
  decide +kernel

end F32MixSmoothstep
