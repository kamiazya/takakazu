import LeanNativeFrontend.A.Reify
import F1.Probe
-- F1 corpus A-05 (expect: accept). A `@[reducible]` alias of a supported operation.
namespace F1.A05
@[reducible] def bvAdd (x y : BitVec 32) : BitVec 32 := x + y
def spec (x y : BitVec 32) : BitVec 32 := bvAdd x y ^^^ y
a_frontend A05 from spec
#f1_report A05
end F1.A05
