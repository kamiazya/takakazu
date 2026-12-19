import V2.P2
import V2.P1

/-! # v2 (POST HOC), M4: both Exports imported (order P2, P1). Each answer depends on the Export
named, not on the imports; this module itself has no plan. -/

/--
info: "plan F2.V2P1.plan"
-/
#guard_msgs in
#eval F2.V2.planFor `V2.P1 ``F2.scale ``F2.Order.needOrd
/--
info: "plan F2.V2P2.plan"
-/
#guard_msgs in
#eval F2.V2.planFor `V2.P2 ``F2.scale ``F2.Order.needOrd
/--
info: "refused (capability): Export V2.ExportBA has no plan"
-/
#guard_msgs in
#eval F2.V2.planFor `V2.ExportBA ``F2.scale ``F2.Order.needOrd
