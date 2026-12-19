import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus A-02 (expect: accept). The same kind of operation written with `@HAdd.hAdd` and all
-- implicit arguments given.
namespace F1.A02
def spec (x y : BitVec 32) : BitVec 32 :=
  @HXor.hXor (BitVec 32) (BitVec 32) (BitVec 32) (@instHXorOfXorOp (BitVec 32) (@BitVec.instXorOp 32))
    (@HAdd.hAdd (BitVec 32) (BitVec 32) (BitVec 32) (@instHAdd (BitVec 32) (@BitVec.instAdd 32)) x y) y
cprime_frontend A02 from spec
#f1_report A02
end F1.A02
