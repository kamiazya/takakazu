import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus R-04 (expect: reject). A definitionally equal but non-standard instance.
namespace F1.R04
def stdLike : Add (BitVec 32) := ⟨BitVec.add⟩
example : stdLike = BitVec.instAdd := rfl
def spec (x y : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ stdLike) x y
cprime_frontend R04 from spec
#f1_report R04
end F1.R04
