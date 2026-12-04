import RuntimeMonitor.Contract

/-!
# Why the binary32 tolerance is outside the fragment

`F32Within x y tol` is `|x - y| ≤ tol` on the numbers that the three finite binary32 values
represent. The check that a target would run, `abs(x - y) <= tol` in binary32 arithmetic, rounds
the difference first, and a rounded difference can equal the tolerance where the exact one
exceeds it: `naive_f32_check_disagrees` has such values. The model of binary32 in the evidentc
library compares two values (`Evidentc.Binary32.lt`) and has no absolute value, and a comparison
of the rounded difference is the check above, so a monitor that evaluates the exact difference
would need integer arithmetic wider than a word on the units of the three values,
which the `u32` IR does not provide in one expression; this experiment generates neither. The
atom therefore gets no monitor (`RuntimeMonitor.Atom.toExpr?`), and a contract that uses it is
reported `unsupported`.
-/

namespace RuntimeMonitor

open Evidentc.Binary32

/-- **The rounded difference meets a tolerance that the exact difference exceeds.** With
`x = 1 + 2^-23` (bits `0x3F800001`), `y = -2^-26` (bits `0xB2800000`) and `tol = x`: the exact
difference `1 + 2^-23 + 2^-26` is above `tol`, so `F32Within x y tol` fails, and the binary32
difference `x - y` rounds to the bits of `tol`. -/
theorem naive_f32_check_disagrees :
    ¬ F32Within 0x3F800001 0xB2800000 0x3F800001 ∧
      signedUnits 0x3F800001 - signedUnits 0xB2800000 = signedUnits 0x3F800001 + 2 ^ 123 ∧
      sub 0x3F800001 0xB2800000 = 0x3F800001 := by
  decide +kernel

end RuntimeMonitor
