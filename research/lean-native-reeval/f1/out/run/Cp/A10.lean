import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus A-10 (expect: accept). The M3 `Int` model: `sum4` at `Int` with Lean core's
-- instance (the same definition as `LeanNativeFrontend.Models.sum4`, copied).
namespace F1.A10
def sum4 {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + d
cprime_frontend A10 from @sum4 Int Int.instAdd
#f1_report A10
end F1.A10
