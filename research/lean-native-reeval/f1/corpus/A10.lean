-- F1 corpus A-10 (expect: accept). The M3 `Int` model: `sum4` at `Int` with Lean core's
-- instance (the same definition as `LeanNativeFrontend.Models.sum4`, copied).
namespace F1.A10
def sum4 {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + d
-- @frontend A10 @sum4 Int Int.instAdd
end F1.A10
