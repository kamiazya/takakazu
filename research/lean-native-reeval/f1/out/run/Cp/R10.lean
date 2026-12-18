import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus R-10 (expect: reject). A free variable of an unsupported type.
namespace F1.R10
def spec (x : BitVec 32) (b : Bool) : BitVec 32 := if b then x else x + 1
cprime_frontend R10 from spec
#f1_report R10
end F1.R10
