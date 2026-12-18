import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus R-03 (expect: reject). A user type class whose method has the same name as a
-- supported operation (`HAdd.hAdd`, in another namespace), with the standard notation.
namespace F1.R03
class HAdd (α β : Type) (γ : outParam Type) where
  hAdd : α → β → γ
instance : HAdd (BitVec 32) (BitVec 32) (BitVec 32) := ⟨BitVec.sub⟩
def spec (x y : BitVec 32) : BitVec 32 := HAdd.hAdd x y
cprime_frontend R03 from spec
#f1_report R03
end F1.R03
