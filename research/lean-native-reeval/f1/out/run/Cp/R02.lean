import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus R-02 (expect: reject). `letI` binding a non-standard instance.
namespace F1.R02
def spec (x y : BitVec 32) : BitVec 32 :=
  letI : Add (BitVec 32) := ⟨BitVec.sub⟩
  x + y
cprime_frontend R02 from spec
#f1_report R02
end F1.R02
