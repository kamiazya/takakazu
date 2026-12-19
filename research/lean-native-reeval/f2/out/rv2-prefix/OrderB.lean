import V2.Setup
import RV2.TolLoose
-- Review control (v2): copied from the re-review (lnf/f2-review/v2); only this comment and
-- the `#guard_msgs` lines were added. Messages pinned from observed output.
/--
info: some 1
-/
#guard_msgs in
#eval show Lean.MetaM _ from F2.V2.needTol? ``F2.Review.needLoose
namespace F2.RV2B
open F2
#guard_msgs in
attribute [f2v2_realizes scale] Review.halfSmall_rel
/--
error: refused (capability): `F2.Review.halfSmall_rel` relates `F2.Review.halfSmall` to `F2.scale` within 100; `F2.Review.needLoose` allows 1
-/
#guard_msgs in
@[f2v2_plan] def planHalf : Candidate scale Review.needLoose :=
  ⟨Review.halfSmall, 100, Review.halfSmall_rel, Review.halfSmall_sound, Review.halfSmall_compat⟩
end F2.RV2B
