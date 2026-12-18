import F2.Mech.T
import F2.Registry

/-! # c4 fixtures: a need of its own, so that the two registering modules are the only sources -/

namespace F2.Order
open F2

/-- The no-overflow need, as a separate constant for the import-order control. -/
def needOrd : Need Nat Nat := needNoOverflow9

theorem u32_rel_o : RealizesR scale u32 0 := u32_rel
theorem u32Checked_rel_o : RealizesR scale u32Checked 0 := u32Checked_rel
theorem u32_compat_o : Compatible needOrd u32 := u32_compatible_noOverflow9
theorem u32Checked_compat_o : Compatible needOrd u32Checked := u32Checked_compatible_noOverflow9

end F2.Order
