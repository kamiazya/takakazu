import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus A-09 (expect: accept). An `implemented_by` replacement with a stated contract
-- (`contract`: the replacement equals the model).
namespace F1.A09
def fast (x : BitVec 32) : BitVec 32 := x * 2
@[implemented_by fast] def spec (x : BitVec 32) : BitVec 32 := x + x
theorem contract : fast = spec := by funext x; exact BitVec.mul_two
cprime_frontend A09 from spec
#f1_report A09
end F1.A09
