import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus A-08 (expect: accept). Structural recursion over `Nat` with a fixed bound.
namespace F1.A08
def iterAdd : Nat → BitVec 32 → BitVec 32
  | 0, x => x
  | n + 1, x => iterAdd n (x + x)
def spec (x : BitVec 32) : BitVec 32 := iterAdd 3 x
cprime_frontend A08 from spec
#f1_report A08
end F1.A08
