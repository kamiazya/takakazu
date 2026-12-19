import CX
import F2.V2.Registry
-- Review control (v2): copied from the re-review (lnf/f2-review/v2); only this comment and
-- the `#guard_msgs` lines were added. Messages pinned from observed output.
/-! A module that does not import `V2.Setup` and declares a looser tolerance for `needLoose`. -/
#guard_msgs in
attribute [f2v2_need_tol 100] F2.Review.needLoose
