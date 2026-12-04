import DctLifting.Lifting

/-!
# Orthogonal and biorthogonal: the linear parts of the two lifting transforms

Without the rounding of `P` and `U`, a lifting transform is a linear map. For eight samples and
the symmetric extension, this module computes its matrix exactly, with integers: the linear
steps `P(a, c) = (a + c) / 2` and `U(a, b) = (a + b) / 4` are applied to `8 · e_j`, where every
division is exact, so the results are the columns of `8 · A` (analysis) and `8 · S` (synthesis).

* 5/3 (`lin53_analysis`, `lin53_synthesis`): the rows of `8 · A` are the low-pass filter
  `(-1, 2, 6, 2, -1)` and the high-pass filter `(-4, 8, -4)`, those of `8 · S` the synthesis
  filters `(4, 8, 4)` and `(-1, -2, 6, -2, -1)`, folded at the ends by the extension.
  `S · A = 1` (`lin53_biorthogonal`), but the rows of `A` are not orthogonal to each other
  (`lin53_not_orthogonal`) and `S` is not `Aᵀ`: the transform is biorthogonal, with different
  analysis and synthesis filters, not orthogonal. Its inverse is exact because of the lifting
  structure, not because of orthogonality.
* S-transform, Haar (`haar_rows_orthogonal`, `haar_row_norms`): the rows of `A` (the means
  `(1, 1) / 2` and the differences `(-1, 1)`) are orthogonal to each other, with squared norms
  `1/2` and `2`. The orthonormal Haar transform scales them by `√2` and `1/√2`, which no integer
  transform does: the S-transform is an orthogonal basis with unequal norms.

So neither integer transform preserves the sum of squares, unlike the orthonormal DCT
(`DctLifting.dct_rows`).
-/

namespace DctLifting

/-- `c · e_j` in dimension 8. -/
def unit8 (c : Int) (j : Nat) : List Int := (List.range 8).map fun i => if i = j then c else 0

def linP (a c : Int) : Int := (a + c) / 2
def linU (a b : Int) : Int := (a + b) / 4

/-- Column `j` of `8 · A`: the linear 5/3 analysis of `8 · e_j`, low-pass then high-pass. -/
def lin53Col (j : Nat) : List Int :=
  let c := liftFwd (· + ·) (· - ·) linP linU (sym 0) (split (unit8 8 j)).1 (split (unit8 8 j)).2
  c.1 ++ c.2

/-- Column `k` of `8 · S`: the linear 5/3 synthesis of `8 · e_k`. -/
def lin53InvCol (k : Nat) : List Int :=
  let c := liftInv (· + ·) (· - ·) linP linU (sym 0) ((unit8 8 k).take 4) ((unit8 8 k).drop 4)
  merge c.1 c.2

/-- Column `j` of `2 · A` for the S-transform. -/
def haarCol (j : Nat) : List Int :=
  let c := liftFwd (· + ·) (· - ·) (fun a _ => a) (fun _ b => b / 2) (sym 0)
    (split (unit8 2 j)).1 (split (unit8 2 j)).2
  c.1 ++ c.2

/-- The matrix with the given columns, as a list of rows. -/
def rowsOf (col : Nat → List Int) : List (List Int) :=
  (List.range 8).map fun i => (List.range 8).map fun j => (col j).getD i 0

def dot8 (a b : List Int) : Int := (List.zipWith (· * ·) a b).foldl (· + ·) 0

/-- `8 · A` for the 5/3 transform. -/
theorem lin53_analysis : rowsOf lin53Col = [
    [6, 4, -2, 0, 0, 0, 0, 0],
    [-1, 2, 6, 2, -1, 0, 0, 0],
    [0, 0, -1, 2, 6, 2, -1, 0],
    [0, 0, 0, 0, -1, 2, 5, 2],
    [-4, 8, -4, 0, 0, 0, 0, 0],
    [0, 0, -4, 8, -4, 0, 0, 0],
    [0, 0, 0, 0, -4, 8, -4, 0],
    [0, 0, 0, 0, 0, 0, -8, 8]] := by decide +kernel

/-- `8 · S` for the 5/3 transform. -/
theorem lin53_synthesis : rowsOf lin53InvCol = [
    [8, 0, 0, 0, -4, 0, 0, 0],
    [4, 4, 0, 0, 5, -1, 0, 0],
    [0, 8, 0, 0, -2, -2, 0, 0],
    [0, 4, 4, 0, -1, 6, -1, 0],
    [0, 0, 8, 0, 0, -2, -2, 0],
    [0, 0, 4, 4, 0, -1, 6, -1],
    [0, 0, 0, 8, 0, 0, -2, -2],
    [0, 0, 0, 8, 0, 0, -2, 6]] := by decide +kernel

/-- `S · A = 1`: `(8S)(8A) = 64 · 1`. -/
theorem lin53_biorthogonal : ∀ i j : Fin 8,
    dot8 ((rowsOf lin53InvCol).getD i []) (lin53Col j) = if i = j then 64 else 0 := by
  decide +kernel

/-- The analysis filters are not orthogonal: the first low-pass row and the first high-pass
row of `8 · A` have the inner product `16`, and the first row of `8 · S` is not the first
column of `8 · A`. -/
theorem lin53_not_orthogonal :
    dot8 ((rowsOf lin53Col).getD 0 []) ((rowsOf lin53Col).getD 4 []) = 16 ∧
      (rowsOf lin53InvCol).getD 0 [] ≠ lin53Col 0 := by
  decide +kernel

/-- `2 · A` for the S-transform. -/
theorem haar_analysis : rowsOf haarCol = [
    [1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1],
    [-2, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, -2, 2, 0, 0, 0, 0],
    [0, 0, 0, 0, -2, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, -2, 2]] := by decide +kernel

/-- The rows of the S-transform are orthogonal to each other. -/
theorem haar_rows_orthogonal : ∀ k l : Fin 8, k ≠ l →
    dot8 ((rowsOf haarCol).getD k []) ((rowsOf haarCol).getD l []) = 0 := by
  decide +kernel

/-- Their norms differ: `4 · |row|^2` is `2` for a mean and `8` for a difference. -/
theorem haar_row_norms : ∀ k : Fin 8,
    dot8 ((rowsOf haarCol).getD k []) ((rowsOf haarCol).getD k []) = if k.val < 4 then 2 else 8 := by
  decide +kernel

end DctLifting
