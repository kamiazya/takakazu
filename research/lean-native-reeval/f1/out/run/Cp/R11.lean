import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus R-11 (expect: reject). An operation of the same name on a different type
-- (`Nat.add` inside a BitVec 32 body).
namespace F1.R11
def spec (x y : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (Nat.add x.toNat y.toNat)
cprime_frontend R11 from spec
#f1_report R11
end F1.R11
