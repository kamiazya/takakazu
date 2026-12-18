import F2.Order.RegA
import F2.Order.RegB
-- Review control (v1): copied from the independent review (lnf/f2-review); only this
-- comment and the `#guard_msgs in` lines were added. Messages pinned from observed output.
namespace F2.Review.P2
open F2 F2.Order
/--
info: plan `F2.Review.P2.plan`: F2.scale for F2.Order.needOrd uses F2.u32Checked; other registered candidates: [F2.u32]
-/
#guard_msgs in
@[f2_plan] def plan : Candidate scale needOrd :=
  ⟨u32Checked, 0, u32Checked_rel_o, u32Checked_sound, u32Checked_compat_o⟩
end F2.Review.P2
