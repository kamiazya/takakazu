import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus A-13 (expect: accept). An `outParam` instance (`HAdd`, output type left to
-- instance resolution) resolved to the standard instance.
namespace F1.A13
def spec (x y : BitVec 32) := HAdd.hAdd x y
cprime_frontend A13 from spec
#f1_report A13
end F1.A13
