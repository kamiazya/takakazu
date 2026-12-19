import F2.Order.AB
import F2.Order.BA
import F2.Fourth
import F2.CaseD

/-!
# What a consumer reads from the registry with every module imported

`(scale, needOrd)` has a plan in `Order/AB.lean` and another in `Order/BA.lean`. Each module
registered its plan without seeing the other, so the conflict is only found here, at query time.
-/

namespace F2.Query
open F2

/--
info: "plan F2.R.planScale uses F2.u32"
-/
#guard_msgs in
#eval R.planFor ``scale ``needNoOverflow9
/--
info: "plan F2.R.planScaleSmall uses F2.fixed"
-/
#guard_msgs in
#eval R.planFor ``scale ``needSmall12
/--
info: "plan F2.CaseD.planR uses F2.u32"
-/
#guard_msgs in
#eval R.planFor ``scaleAlt ``needNoOverflow9
/--
info: "refused (internal): several plans #[F2.Order.AB.plan, F2.Order.BA.plan]"
-/
#guard_msgs in
#eval R.planFor ``scale ``F2.Order.needOrd
/--
info: "refused (capability): no plan"
-/
#guard_msgs in
#eval R.planFor ``scale ``needAll9Overflow

end F2.Query
