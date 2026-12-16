/-! Appended to the fault runs of B (`run-B.sh`): the programs accepted for the inputs M1, M2 and
N3, evaluated on fixed inputs against the source definition (`true` when they agree). An input
whose program was not accepted gives an unknown-identifier error here. -/

namespace LeanNativeFrontend.B.Models
open Evidentc.Frontend.Negative

#eval ("M1 sub2", sub2B.eval [5, 3] == some (sub2 5 3), sub2B.eval [3, 5] == some (sub2 3 5))
#eval ("M1 masked", maskedB.eval [1, 33] == some (masked 1 33), maskedB.eval [7, 2] == some (masked 7 2))
#eval ("M1 shiftBy", shiftByB.eval [1, 3] == some (shiftBy 1 3), shiftByB.eval [3, 1] == some (shiftBy 3 1))
#eval ("M2 sum4Re", sum4Re.eval [1, 2, 3, 4] == some (sum4 (1 : BitVec 32) 2 3 4),
  sum4Re.eval [7, 0, 0, 0] == some (sum4 (7 : BitVec 32) 0 0 0))
#eval ("N3 addOdd", addOddB.eval [5, 3] == some (addOdd 5 3), addOddB.eval [3, 5] == some (addOdd 3 5))

end LeanNativeFrontend.B.Models
