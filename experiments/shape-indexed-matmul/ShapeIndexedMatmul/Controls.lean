import ShapeIndexedMatmul.Kernel

/-!
# Concrete instances and negative controls

Each statement is decided by the kernel and pins the values it evaluates to.
-/

namespace ShapeIndexedMatmul

open Evidentc Evidentc.Ir

/-- The product is not commutative: for `A = [[1, 2], [3, 4]]` and `B = [[0, 1], [1, 0]]`,
`A * B = [[2, 1], [4, 3]]` and `B * A = [[3, 4], [1, 2]]`. -/
theorem mul_not_comm :
    (Matrix.ofFlat 2 2 [1, 2, 3, 4] * Matrix.ofFlat 2 2 [0, 1, 1, 0]).flat = [2, 1, 4, 3] ∧
      (Matrix.ofFlat 2 2 [0, 1, 1, 0] * Matrix.ofFlat 2 2 [1, 2, 3, 4]).flat = [3, 4, 1, 2] := by
  decide

/-- The entries are integers modulo `2^32`, not natural numbers: `2^16 * 2^16 = 0` and
`(2^32 - 1) * (2^32 - 1) = 1`. -/
theorem product_wraps :
    (Matrix.ofFlat 1 1 [65536] * Matrix.ofFlat 1 1 [65536]).flat = [0] ∧
      (Matrix.ofFlat 1 1 [0xffffffff] * Matrix.ofFlat 1 1 [0xffffffff]).flat = [1] := by
  decide

/-- The matrix whose entry `(i, j)` is word `j * m + i` of `w`: the column-major reading. -/
def ofFlatColumnMajor (m n : Nat) (w : List Word) : Matrix m n := fun i j => w.getD (j * m + i) 0

/-- The row-major reading is part of the statement: the words `[1, 2, 3, 4]` and
`[5, 6, 7, 8]` read row-major have the product `[19, 22, 43, 50]`, and read column-major the
product `[23, 31, 34, 46]` (both written row-major). -/
theorem column_major_differs :
    (Matrix.ofFlat 2 2 [1, 2, 3, 4] * Matrix.ofFlat 2 2 [5, 6, 7, 8]).flat = [19, 22, 43, 50] ∧
      (ofFlatColumnMajor 2 2 [1, 2, 3, 4] * ofFlatColumnMajor 2 2 [5, 6, 7, 8]).flat =
        [23, 31, 34, 46] := by
  decide

/-- The program of the shape `2×3 · 3×2` on `[[1, 2, 3], [4, 5, 6]]`, `[[7, 8], [9, 10],
[11, 12]]` and four words `99`: it keeps the twelve input words and writes the product
`[[58, 64], [139, 154]]` over the four. -/
theorem kernel_example :
    (kernel 2 3 2).run [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 99, 99, 99, 99] =
      some [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 58, 64, 139, 154] := by
  decide +kernel

/-- An array of the wrong length has no result: 15 words for the shape `2×3 · 3×2`, which
needs 16. -/
theorem kernel_wrong_length :
    (kernel 2 3 2).run [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 99, 99, 99] = none := by
  decide +kernel

/-- A mismatched pair of shapes has no program: `2×3 · 2×2` is refused with a message that
names the two inner dimensions, and `2×3 · 3×2` is accepted. -/
theorem mismatch_refused :
    kernelOf? ⟨2, 3⟩ ⟨2, 2⟩ =
        .error "shape mismatch: the left matrix has 3 columns and the right one 2 rows" ∧
      kernelOf? ⟨2, 3⟩ ⟨3, 2⟩ = .ok (kernel 2 3 2) := by
  constructor <;> rfl

/-- A shape with no rows on the left or no columns on the right has an empty product and no
emitted function: the check of the indexed lowerings refuses `0×3 · 3×2` and `2×3 · 3×0`. A
shape with inner dimension `0` passes it: `2×0 · 0×2`, whose product is the zero matrix. -/
theorem empty_shapes_refused :
    (kernel 0 3 2).stateChecked stateName = false ∧ (kernel 2 3 0).stateChecked stateName = false ∧
      (kernel 2 0 2).stateChecked stateName = true := by
  decide +kernel

end ShapeIndexedMatmul
