import F3.CaseD.Lib
import F3.Tools

/-! Review attack `DupB.lean` (f3-review/attacks), copied as a recorded control. Import and module prefix
adapted; `#guard_msgs in` added before each command that reports. The pinned messages are the
results of the current checker; the v1 results are in `out/review-v1.log` and REPORT.md §1 and §5. -/
namespace F3.Attack
open F3.CaseD
-- verbatim copy, name starting with "rec" (skipped by Tools.skip)
def recLuma (p : Px) : Nat := (2 * (lo8 p.r).toNat + 5 * (lo8 p.g).toNat + (lo8 p.b).toNat) / 8
-- verbatim copy of a lemma, name starting with "inj"
theorem injLand255 (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8
-- verbatim copy of the shared type (inductives are not compared)
structure Px2 where
  r : BitVec 32
  g : BitVec 32
  b : BitVec 32
-- the model with its terms commuted
def lumaC (p : Px) : Nat := (5 * (lo8 p.g).toNat + 2 * (lo8 p.r).toNat + (lo8 p.b).toNat) / 8
/--
info: "[F3.CaseD, F3.Review.DupB]: 62 declarations, 3 duplicate groups [[F3.Attack.Px2, F3.CaseD.Px], [F3.Attack.injLand255, F3.CaseD.land255], [F3.Attack.recLuma, F3.CaseD.luma]]"
-/
#guard_msgs in
#eval Tools.duplicates [`F3.CaseD, `F3.Review.DupB]
/--
info: "[F3.Review.DupB]: 9 definitions, 4 theorems, 3 other"
-/
#guard_msgs in
#eval Tools.countDecls [`F3.Review.DupB]
end F3.Attack
