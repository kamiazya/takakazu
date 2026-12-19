import Evidentc.Ir.RustLower

/-!
# The M3 model `sum4` (F3 copy of one definition)

`LeanNativeFrontend/Models.lean` at takakazu a5f3a24 (line 81) defines `sum4`; the rest of that
file (M1, M2 and the hybrid frontend's controls) is not needed by M3 and is not copied. The
definition below is the same text, in the same namespace. `Evidentc.Ir.RustLower` stands in for
the imports through which M3's files reach `Evidentc.Ir`.
-/

namespace LeanNativeFrontend.Models

def sum4 {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + d

end LeanNativeFrontend.Models
