import F32Transcendentals.Atan2

/-!
# Mutants of `atan2`, the negative controls of the measurement

Each mutant changes one part of `F32Transcendentals.Atan2.program`, and is emitted through the
same Rust lowering under the same name, so that `check.sh` runs it through the measurement that
the program passes (`atan2_cpu.rs mutant`: the special values of S4 and the bound on S3), as
section 8 of `PREREGISTRATION-atan2.md` fixes them:

* `octant`: the sign `σ` of the two folded cases with `x < 0` exchanged;
* `coef`: the coefficient `1/5` replaced by `1/4`;
* `threshold`: the fold test `d2 < n2 + n2` replaced by `d2 < n2`, which never holds;
* `zero-sign`: the reciprocal tests removed (`xneg = x < 0`, `yneg = y < 0`);
* `no-scale`: the scaling by `0.25` never taken;
* `no-23`: the last coefficient `1/23` dropped (degree 21), predicted not to be caught.

They are not models: nothing is proven about them. This module depends on Lean core and
evidentc only.
-/

namespace F32Transcendentals.Atan2Mutant

open Evidentc Evidentc.Ir F32Transcendentals.Atan2

/-- The program with the declaration `name` replaced by `e`. -/
def replace (name : String) (e : FExpr) (p : F32Program := program) : F32Program :=
  { p with decls := p.decls.map fun d => if d.1 = name then (name, e) else d }

/-- The program without the declaration `name`, which the mutant no longer reads (the IR's
check refuses a declaration that is not read). -/
def drop (name : String) (p : F32Program) : F32Program :=
  { p with decls := p.decls.filter (·.1 != name) }

/-- `σ` of the folded cases with `x < 0` exchanged: `-p` unswapped, `p` swapped. -/
def octant : F32Program :=
  replace "sp" (negSel "x" "rx"
    (foldSel (swapSel (.var "np") (.var "p")) (swapSel (.var "p") (.var "np")))
    (swapSel (.var "np") (.var "p")))

/-- `1/4` in place of `1/5`. -/
def coef : F32Program :=
  replace "h" (SinCos.hornerAlt (coeffs.set 1 (.lit 25 2)))

/-- The fold test `d2 < n2`: `nn` is `n2`. -/
def threshold : F32Program := replace "nn" (.var "n2")

/-- The choice by a sign without the reciprocal: `t` if `a < 0`. -/
def negSel0 (a : String) (t f : FExpr) : FExpr := .selectLt (.var a) zero t f

/-- `xneg = x < 0` and `yneg = y < 0`. -/
def zeroSign : F32Program :=
  let p := replace "sp" (negSel0 "x" (swapSel (.var "p") (.var "np")) (swapSel (.var "np") (.var "p")))
  let p := replace "khi" (negSel0 "x" (foldSel tpio4Hi (swapSel pio2Hi piHi))
    (foldSel pio4Hi (swapSel pio2Hi zero))) p
  let p := replace "klo" (negSel0 "x" (foldSel tpio4Lo (swapSel pio2Lo piLo))
    (foldSel pio4Lo (swapSel pio2Lo zero))) p
  { drop "rx" (drop "ry" p) with
    result := FExpr.selectLeGuard (.var "x")
      (FExpr.selectLeGuard (.var "y") (negSel0 "y" (.var "nw") (.var "w")) (.var "y")) (.var "x") }

/-- The scaling never taken. -/
def noScale : F32Program := drop "t" (replace "d2" (.var "d1") (replace "n2" (.var "n1")))

/-- Degree 21: without `1/23`. -/
def no23 : F32Program := replace "h" (SinCos.hornerAlt (coeffs.take 10))

/-- The mutants by name. -/
def all : List (String × F32Program) :=
  [("octant", octant), ("coef", coef), ("threshold", threshold), ("zero-sign", zeroSign),
   ("no-scale", noScale), ("no-23", no23)]

-- Each mutant passes the IR's checks, so the lowering prints it as it prints the program, and
-- each differs from the program.
#guard all.all fun m => m.2.checked && m.2 != program

end F32Transcendentals.Atan2Mutant
