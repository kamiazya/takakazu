import RV2.TolLoose
import V2.Setup
-- Review control (v2): copied from the re-review (lnf/f2-review/v2); only this comment and
-- the `#guard_msgs` lines were added. Messages pinned from observed output.
/--
info: some 100
-/
#guard_msgs in
#eval show Lean.MetaM _ from F2.V2.needTol? ``F2.Review.needLoose
namespace F2.RV2A
open F2
#guard_msgs in
attribute [f2v2_realizes scale] Review.halfSmall_rel
/--
info: plan `F2.RV2A.planHalf` of Export `RV2.OrderA`: F2.scale for F2.Review.needLoose uses F2.Review.halfSmall (within 100 ≤ 100)
-/
#guard_msgs in
@[f2v2_plan] def planHalf : Candidate scale Review.needLoose :=
  ⟨Review.halfSmall, 100, Review.halfSmall_rel, Review.halfSmall_sound, Review.halfSmall_compat⟩
end F2.RV2A
