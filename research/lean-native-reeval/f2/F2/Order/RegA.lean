import F2.Order.Common

/-! # c4: module A registers `u32` for `(scale, needOrd)` (T: an instance; R: attributes) -/

namespace F2.Order
open F2

instance u32OrdI : T.RealizationFor scale needOrd := ⟨⟨u32, 0, u32_rel, u32_sound, u32_compat_o⟩⟩
attribute [f2_realizes scale] u32_rel_o
attribute [f2_compat] u32_compat_o

end F2.Order
