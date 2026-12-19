import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus A-11 (expect: accept). A coercion `Nat → Int` inserted by elaboration in the M3
-- model.
namespace F1.A11
def sum4 {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + d
def spec (a b c : Int) (n : Nat) : Int := sum4 a b c n
cprime_frontend A11 from spec
#f1_report A11
end F1.A11
