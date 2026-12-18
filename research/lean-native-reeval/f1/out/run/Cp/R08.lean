import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus R-08 (expect: reject). `implemented_by` with no contract (here the replacement even
-- differs from the model).
namespace F1.R08
def impl (x : BitVec 32) : BitVec 32 := x * 3
@[implemented_by impl] def spec (x : BitVec 32) : BitVec 32 := x + x
cprime_frontend R08 from spec
#f1_report R08
end F1.R08
