import CX
import CX2

/-!
# v2 (POST HOC): the fixture registered in the v2 registry

The same theorems as v1's `Mech/R.lean`, registered with the `f2v2_*` attributes; tolerances
(in model units) declared for the needs.
-/

namespace F2

attribute [f2v2_realizes scale] u32_rel u32Checked_rel fixed_rel
attribute [f2v2_compat] u32_compatible_noOverflow9 u32Checked_compatible_noOverflow9
  fixed_compatible_small12 u32Checked_compatible_all9Overflow Review.u32Checked_compat_alias
  Order.u32_compat_o Order.u32Checked_compat_o Review.halfSmall_compat
attribute [f2v2_realizes scale] Order.u32_rel_o Order.u32Checked_rel_o
attribute [f2v2_need_tol 0] needNoOverflow9 needAll9Overflow
-- `Order.needOrd` is definitionally `needNoOverflow9`, so it takes that tolerance; declaring it
-- again is refused since the re-review fix (a second tolerance for the same need).
attribute [f2v2_need_tol 1] needSmall12 Review.needLoose

end F2
