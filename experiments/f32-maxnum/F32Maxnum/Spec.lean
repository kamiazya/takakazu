import Evidentc.Target.Binary32

/-!
# The specification of `maxNum` and `minNum` (pre-registration, section 3.1)

On bit patterns: when exactly one operand is a NaN, the other; when both are NaNs, the second;
otherwise the larger (smaller) by `Binary32.lt`, and the first operand on two operands that
compare equal (two zeros of either sign, or the same value). Lean core and evidentc only.
-/

namespace F32Maxnum

open Evidentc.Binary32

def maxNumSpec (x y : BitVec 32) : BitVec 32 :=
  if isNaN x then y else if isNaN y then x else if lt x y then y else x

def minNumSpec (x y : BitVec 32) : BitVec 32 :=
  if isNaN x then y else if isNaN y then x else if lt y x then y else x

end F32Maxnum
