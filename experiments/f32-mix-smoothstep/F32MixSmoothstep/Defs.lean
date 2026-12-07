import Evidentc.Ir

/-!
# The two formulas (PREREGISTRATION.md section 3)

`mix a b t = a * (1 - t) + b * t` and `smoothstep lo hi x = u * u * (3 - 2 * u)` with
`u = clamp((x - lo) / (hi - lo), 0, 1)` (`Evidentc.Ir.FExpr.clamp`), as expressions of the `f32`
IR, one rounding per operation. `smoothU lo hi x` is `u`; `smoothstep` writes it out at each of
its three uses, with no declaration inside the expression. Literals are written with one digit
after the point (`1.0`, `2.0`, `3.0`, `0.0`).
-/

namespace F32MixSmoothstep

open Evidentc.Ir

/-- `a * (1 - t) + b * t`. -/
def mix (a b t : FExpr) : FExpr :=
  .add (.mul a (.sub (.lit 10 1) t)) (.mul b t)

/-- `u = clamp((x - lo) / (hi - lo), 0, 1)`. -/
def smoothU (lo hi x : FExpr) : FExpr :=
  FExpr.clamp (.div (.sub x lo) (.sub hi lo)) (.lit 0 1) (.lit 10 1)

/-- `u * u * (3 - 2 * u)`, with `u = smoothU lo hi x` written out at each use. -/
def smoothstep (lo hi x : FExpr) : FExpr :=
  .mul (.mul (smoothU lo hi x) (smoothU lo hi x))
    (.sub (.lit 30 1) (.mul (.lit 20 1) (smoothU lo hi x)))

end F32MixSmoothstep
