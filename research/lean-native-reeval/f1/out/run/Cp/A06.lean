import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus A-06 (expect: accept). A non-recursive auxiliary definition that is called.
namespace F1.A06
def aux (x : BitVec 32) : BitVec 32 := x ^^^ 0x5555
def spec (x y : BitVec 32) : BitVec 32 := aux x + y
cprime_frontend A06 from spec
#f1_report A06
end F1.A06
