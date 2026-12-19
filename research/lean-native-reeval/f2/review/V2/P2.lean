import V2.Setup

/-! # v2 (POST HOC), M4: the Export `V2.P2` plans `u32Checked` for `(scale, needOrd)` -/

namespace F2.V2P2
open F2 F2.Order

/--
info: plan `F2.V2P2.plan` of Export `V2.P2`: F2.scale for F2.Order.needOrd uses F2.u32Checked (within 0 ≤ 0)
-/
#guard_msgs in
@[f2v2_plan] def plan : Candidate scale needOrd :=
  ⟨u32Checked, 0, u32Checked_rel_o, u32Checked_sound, u32Checked_compat_o⟩

end F2.V2P2
