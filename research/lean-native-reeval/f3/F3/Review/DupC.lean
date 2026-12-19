import F3.CaseD.Lib
import F3.Tools

/-! Re-review attack `DupC.lean` (f3-review/attacks), copied as a recorded control. Import and module
prefix adapted; `#guard_msgs in` added before each command that reports. The pinned messages are the
results of the current checker (v3, unchanged under v4); the v2 results are in `out/review-v2/DupC.lean`
and REPORT.md §1.
Expected: (1) the private copy, (2) the `_`-prefixed copy and (4) the pair differing only in the
universe name are found; (5) the copy through a `let` is not found (a rewritten term, the stated limit). -/
namespace F3.Attack
open F3.CaseD
-- (1) private copy of the model
private def lumaP (p : Px) : Nat := (2 * (lo8 p.r).toNat + 5 * (lo8 p.g).toNat + (lo8 p.b).toNat) / 8
-- (2) copy whose name has an underscore-prefixed component
def _lumaU (p : Px) : Nat := (2 * (lo8 p.r).toNat + 5 * (lo8 p.g).toNat + (lo8 p.b).toNat) / 8
-- (3) different binder name
def lumaB (q : Px) : Nat := (2 * (lo8 q.r).toNat + 5 * (lo8 q.g).toNat + (lo8 q.b).toNat) / 8
-- (4) a universe-polymorphic pair differing only in the universe name
def idA.{u} (α : Sort u) (a : α) : α := a
def idB.{v} (α : Sort v) (a : α) : α := a
-- (5) eta/let variant: luma through a let
def lumaL (p : Px) : Nat := let r := (lo8 p.r).toNat; (2 * r + 5 * (lo8 p.g).toNat + (lo8 p.b).toNat) / 8
-- (6) structure copy with different field names
structure PxN where
  red : BitVec 32
  green : BitVec 32
  blue : BitVec 32
-- (7) the model copied as a theorem-free abbrev with an explicit type ascription
abbrev lumaA (p : Px) : Nat := ((2 * (lo8 p.r).toNat + 5 * (lo8 p.g).toNat + (lo8 p.b).toNat) / 8 : Nat)
/--
info: "[F3.CaseD, F3.Review.DupC]: 66 declarations, 3 duplicate groups [[F3.Attack.PxN, F3.CaseD.Px], [F3.Attack._lumaU, F3.Attack.lumaA, F3.Attack.lumaB, F3.CaseD.luma, F3.Attack.lumaP], [F3.Attack.idA, F3.Attack.idB]]"
-/
#guard_msgs in
#eval Tools.duplicates [`F3.CaseD, `F3.Review.DupC]
/--
info: "[F3.Review.DupC]: 14 definitions, 3 theorems, 3 other"
-/
#guard_msgs in
#eval Tools.countDecls [`F3.Review.DupC]
end F3.Attack
