import V2.Setup

/-! # v2 (POST HOC), M4: the Export `V2.P1` plans `u32` for `(scale, needOrd)` -/

namespace F2.V2P1
open F2 F2.Order

/--
info: plan `F2.V2P1.plan` of Export `V2.P1`: F2.scale for F2.Order.needOrd uses F2.u32 (within 0 ≤ 0)
-/
#guard_msgs in
@[f2v2_plan] def plan : Candidate scale needOrd := ⟨u32, 0, u32_rel_o, u32_sound, u32_compat_o⟩

end F2.V2P1
