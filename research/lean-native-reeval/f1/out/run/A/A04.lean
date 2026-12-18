import LeanNativeFrontend.A.Reify
import F1.Probe
-- F1 corpus A-04 (expect: accept). A `have` used only in a proof position (its value is a proof
-- and the computation does not read it).
namespace F1.A04
def spec (x y : BitVec 32) : BitVec 32 :=
  have _h : x + y = y + x := BitVec.add_comm x y
  x + y
a_frontend A04 from spec
#f1_report A04
end F1.A04
