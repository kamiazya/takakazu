import F32MixSmoothstep.Defs
import F32MixSmoothstep.Nan
import F32MixSmoothstep.Controls
import F32MixSmoothstep.Programs

/-!
# `mix` and `smoothstep` on the `f32` IR, as fixed formulas

`F32MixSmoothstep.mix` and `F32MixSmoothstep.smoothstep` (`Defs`) are functions on
`Evidentc.Ir.FExpr` that write the two formulas of issue #451 with the operations the IR already
has. `Nan` proves their value on a NaN operand (H1), `Controls` the predicted values (H2),
`Programs` the lowerings of two programs (H3). `Main.lean` is the generator (H4, H5); it does
not import this module. See PREREGISTRATION.md and README.md.
-/
