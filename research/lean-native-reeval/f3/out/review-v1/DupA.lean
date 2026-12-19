import F3.CaseD.Lib
import F3.Tools

/-! Review attack `DupA.lean` (f3-review/attacks), copied as a recorded control. Import and module prefix
adapted; `#guard_msgs in` added before each command that reports. The pinned messages are the
results of the current checker; the v1 results are in `out/review-v1.log` and REPORT.md §1 and §5. -/
namespace F3.Attack
open F3.CaseD
-- plain renamed copy of the model
def lumaE2 (p : Px) : Nat := (2 * (lo8 p.r).toNat + 5 * (lo8 p.g).toNat + (lo8 p.b).toNat) / 8
/--
info: "[F3.CaseD, F3.Review.DupA]: 29 declarations, 1 duplicate groups [[F3.Attack.lumaE2, F3.CaseD.luma]]"
-/
#guard_msgs in
#eval Tools.duplicates [`F3.CaseD, `F3.Review.DupA]
end F3.Attack
