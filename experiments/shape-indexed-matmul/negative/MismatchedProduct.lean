import ShapeIndexedMatmul

/-!
Negative control, run by check.sh: this file must fail to elaborate, with exactly one error, at
the second product. The first product, of a 2×3 and a 3×2 matrix, shows that the file
elaborates up to there.
-/

open ShapeIndexedMatmul

example (A : Matrix 2 3) (B : Matrix 3 2) : Matrix 2 2 := A * B

example (A : Matrix 2 3) (B : Matrix 2 2) := A * B
