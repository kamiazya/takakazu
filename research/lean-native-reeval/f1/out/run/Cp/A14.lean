import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus A-14 (expect: accept). `letI` / `haveI` that bind the standard instance.
namespace F1.A14
def spec (x y : BitVec 32) : BitVec 32 :=
  letI : Add (BitVec 32) := BitVec.instAdd
  haveI : XorOp (BitVec 32) := BitVec.instXorOp
  (x + y) ^^^ y
cprime_frontend A14 from spec
#f1_report A14
end F1.A14
