import F2.Order.Common

/-! # c4: module B registers `u32Checked` for `(scale, needOrd)` (T: an instance; R: attributes) -/

namespace F2.Order
open F2

instance u32CheckedOrdI : T.RealizationFor scale needOrd := ⟨⟨u32Checked, 0, u32Checked_rel, u32Checked_sound, u32Checked_compat_o⟩⟩
attribute [f2_realizes scale] u32Checked_rel_o
attribute [f2_compat] u32Checked_compat_o

end F2.Order
