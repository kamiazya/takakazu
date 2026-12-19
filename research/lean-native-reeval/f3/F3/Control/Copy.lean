import F3.CaseD.Lib
import F3.Tools

/-!
# Negative control for the duplicate count: a copied model and a copied proof

`lumaCopy` has the body of `F3.CaseD.luma`; `land255Copy` restates `F3.CaseD.land255`. The
duplicate count over case D and this module must report both groups.
-/

namespace F3.Control
open F3.CaseD

def lumaCopy (p : Px) : Nat := (2 * (lo8 p.r).toNat + 5 * (lo8 p.g).toNat + (lo8 p.b).toNat) / 8
theorem land255Copy (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8

/--
info: "[F3.CaseD, F3.Control]: 48 declarations, 2 duplicate groups [[F3.CaseD.land255, F3.Control.land255Copy], [F3.CaseD.luma, F3.Control.lumaCopy]]"
-/
#guard_msgs in
#eval Tools.duplicates [`F3.CaseD, `F3.Control]

end F3.Control
