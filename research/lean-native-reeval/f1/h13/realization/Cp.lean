import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
-- F1 H1.3, unit "add one realization of an existing model", approach Cp.
-- The model is corpus item A-01's variant `subset` (accepted by A, B and C'). The new
-- realization R2 is a different Lean definition (subtraction written as addition of the two's
-- complement), related to the model by a kernel-checked theorem, and run through the unchanged
-- frontend. This whole file is the edit: no frontend file is touched.
namespace F1.H13R
open Evidentc.Frontend
def subset (x y z : BitVec 32) : BitVec 32 :=
  let a := ((x + y) * z - (x ^^^ y)) ||| (~~~z &&& x)
  let b := (a / (y ||| 1)) % (z ||| 3)
  (b <<< (x &&& 31)) + (b >>> (y &&& 31))
-- (the lines above stand for the existing model; the realization starts here)
def subsetR2 (x y z : BitVec 32) : BitVec 32 :=
  let a := ((x + y) * z + (~~~(x ^^^ y) + 1)) ||| (~~~z &&& x)
  let b := (a / (y ||| 1)) % (z ||| 3)
  (b <<< (x &&& 31)) + (b >>> (y &&& 31))
theorem subsetR2_eq : subsetR2 = subset := by
  funext x y z; simp only [subsetR2, subset, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]; rfl
cprime_frontend R2 from subsetR2
/-- The binding of R2 to the model: written by the author, checked by the kernel. -/
theorem R2_realizes (x y z : BitVec 32) : R2.denote [x, y, z] = subset x y z := by
  rw [R2.denote_eq, subsetR2_eq]
end F1.H13R
