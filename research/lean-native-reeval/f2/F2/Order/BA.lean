import F2.Order.RegB
import F2.Order.RegA
import F2.Mech.N
import F2.Mech.E
import F2.Mech.S

/-! # c4: imports in the order RegB, RegA. The printed lines are compared with the other order
(`tools/order.sh`). -/

namespace F2.Order.BA
open F2

-- T: synthesis.
#eval s!"T chosen: {T.chosen scale needOrd}"
-- R: automatic choice, and the sorted candidate list.
#eval do return s!"R auto: {← R.autoSelect ``scale ``needOrd}"
/-- R: the explicit plan (its message lists the other candidates, sorted). -/
@[f2_plan] def plan : Candidate scale needOrd := ⟨u32, 0, u32_rel_o, u32_sound, u32_compat_o⟩
-- R: the raw order of the extension's entries for `needOrd` (not used for selection).
#eval do return s!"R raw: {(← R.rawOrder).filter (fun (s : String) => (s.splitOn "Ord").length > 1 || (s.splitOn "_o").length > 1)}"
-- N, E, S: the plan terms.
#eval s!"N: {N.chosen N.plan}; E: {E.plan.real.name}; S: {S.plan.map (·.real.name)}"

end F2.Order.BA
