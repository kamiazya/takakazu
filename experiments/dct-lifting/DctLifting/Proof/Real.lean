import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import DctLifting.Dct

/-!
# The orthonormal 8-point DCT-II over ℝ

`dct` is the real matrix `C[k][n] = a(k) · cos((2n + 1) k π / 16)` with `a(0) = √2 / 4 = 1/√8`
(`scale_zero`) and `a(k) = 1/2` for `k > 0`. This module proves `C · Cᵀ = 1` and `Cᵀ · C = 1`
(`dct_mul_transpose`, `dct_transpose_mul`): the DCT-II with this scaling is orthogonal, and
its transpose, the DCT-III with the same scaling, is its exact inverse over ℝ.

The proof transports the identities that the kernel decided in the arithmetic of `DctLifting.Cyc`
(polynomials of degree below 8 with `X^8` replaced by `8X^6 - 20X^4 + 16X^2 - 2`;
`DctLifting.dct_rows`, `DctLifting.dct_cols`) along the evaluation `X ↦ 2 cos(π / 16)` (`Cyc.eval`), which is additive and multiplicative because
`2 cos(π / 16)` is a root of that polynomial (`c16_root`, from `cos(π / 2) = 0` and the
double-angle formula), and which sends `t(j)` to `2 cos(j π / 16)` (`eval_twPair`, from the
addition formula). So `4 · C[k][n]` is the value of `dct4 k n` (`dct_entry`).

Why both: the identity itself needs no real number, only that arithmetic, and deciding it there keeps
the 64 + 64 sums out of the real-number proof; ℝ and mathlib are needed only to say that the
entries are the cosines. Nothing here is about floating point.
-/

namespace DctLifting

open Real

/-- `2 cos(π / 16)`. -/
noncomputable def c16 : ℝ := 2 * cos (π / 16)

theorem c16_root : c16 ^ 8 = 8 * c16 ^ 6 - 20 * c16 ^ 4 + 16 * c16 ^ 2 - 2 := by
  have h : cos (2 * (2 * (2 * (π / 16)))) = 0 := by
    rw [show 2 * (2 * (2 * (π / 16))) = π / 2 by ring]
    exact cos_pi_div_two
  rw [cos_two_mul, cos_two_mul, cos_two_mul] at h
  unfold c16
  linear_combination 2 * h

/-- The value of an element of `Cyc` at `X = 2 cos(π / 16)`. -/
noncomputable def Cyc.eval (p : Cyc) : ℝ :=
  p.a0 + p.a1 * c16 + p.a2 * c16 ^ 2 + p.a3 * c16 ^ 3 + p.a4 * c16 ^ 4 + p.a5 * c16 ^ 5 +
    p.a6 * c16 ^ 6 + p.a7 * c16 ^ 7

theorem eval_ofInt (n : Int) : (Cyc.ofInt n).eval = n := by
  simp [Cyc.eval, Cyc.ofInt]

theorem eval_X : Cyc.X.eval = c16 := by
  simp [Cyc.eval, Cyc.X]

theorem eval_add' (p q : Cyc) : (Cyc.add p q).eval = p.eval + q.eval := by
  simp only [Cyc.eval, Cyc.add]
  push_cast
  ring

theorem eval_add (p q : Cyc) : (p + q).eval = p.eval + q.eval := eval_add' p q

theorem eval_sub (p q : Cyc) : (p - q).eval = p.eval - q.eval := by
  show (Cyc.sub p q).eval = _
  simp only [Cyc.eval, Cyc.sub]
  push_cast
  ring

theorem eval_smul (n : Int) (p : Cyc) : (Cyc.smul n p).eval = n * p.eval := by
  simp only [Cyc.eval, Cyc.smul]
  push_cast
  ring

/-- Multiplication by `X` in `Cyc` is multiplication by `2 cos(π / 16)`. -/
theorem eval_mulX (p : Cyc) : p.mulX.eval = c16 * p.eval := by
  simp only [Cyc.eval, Cyc.mulX]
  push_cast
  linear_combination (-(p.a7 : ℝ)) * c16_root

/-- The evaluation is multiplicative. -/
theorem eval_mul (p q : Cyc) : (p * q).eval = p.eval * q.eval := by
  show (Cyc.mul p q).eval = _
  simp only [Cyc.mul, eval_add', eval_mulX, eval_smul]
  generalize q.eval = Q
  simp only [Cyc.eval]
  ring

/-- `t(j)` is `2 cos(j π / 16)`. -/
theorem eval_twPair (j : ℕ) :
    (twPair j).1.eval = 2 * cos (j * (π / 16)) ∧
      (twPair j).2.eval = 2 * cos ((j + 1) * (π / 16)) := by
  induction j with
  | zero => simp [twPair, eval_ofInt, eval_X, c16]
  | succ j ih =>
    refine ⟨by rw [Nat.cast_succ]; exact ih.2, ?_⟩
    show ((twPair j).2.mulX - (twPair j).1).eval = _
    rw [eval_sub, eval_mulX, ih.1, ih.2, Nat.cast_succ]
    have h1 : cos (((j : ℝ) + 1 + 1) * (π / 16)) = cos (((j : ℝ) + 1) * (π / 16) + π / 16) := by
      congr 1; ring
    have h2 : cos ((j : ℝ) * (π / 16)) = cos (((j : ℝ) + 1) * (π / 16) - π / 16) := by
      congr 1; ring
    rw [h1, h2, cos_add, cos_sub]
    unfold c16
    ring

theorem eval_tw (j : ℕ) : (tw j).eval = 2 * cos (j * (π / 16)) := (eval_twPair j).1

theorem eval_sum8 (f : Fin 8 → Cyc) : (sum8 f).eval = ∑ i, (f i).eval := by
  simp only [sum8, eval_add, Fin.sum_univ_eight]

/-- The orthonormal 8-point DCT-II matrix. -/
noncomputable def dct : Matrix (Fin 8) (Fin 8) ℝ := fun k n =>
  (if k = 0 then √2 / 4 else 1 / 2) * cos ((2 * ((n : ℕ) : ℝ) + 1) * ((k : ℕ) : ℝ) * π / 16)

/-- The scale of the first row is `1/√8`. -/
theorem scale_zero : √2 / 4 = 1 / √8 := by
  have h8 : (0 : ℝ) < √8 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_div_iff (by norm_num) h8.ne', one_mul, ← Real.sqrt_mul (by norm_num),
    show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `4 · C[k][n]` is the value of `dct4 k n`. -/
theorem dct_entry (k n : Fin 8) : 4 * dct k n = (dct4 k n).eval := by
  unfold dct dct4
  by_cases hk : k = 0
  · subst hk
    simp only [if_true, Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, cos_zero,
      mul_one]
    rw [eval_tw, show ((4 : ℕ) : ℝ) * (π / 16) = π / 4 by push_cast; ring, cos_pi_div_four]
    ring
  · have hk' : k.val ≠ 0 := fun h => hk (Fin.ext h)
    rw [if_neg hk, if_neg hk', eval_tw]
    push_cast
    rw [show (2 * ((n : ℕ) : ℝ) + 1) * ((k : ℕ) : ℝ) * π / 16 =
      (2 * ((n : ℕ) : ℝ) + 1) * ((k : ℕ) : ℝ) * (π / 16) by ring]
    ring

/-- `C · Cᵀ = 1`: the rows of the DCT-II are orthonormal. -/
theorem dct_mul_transpose : dct * dct.transpose = 1 := by
  ext j k
  have h := congrArg Cyc.eval (dct_rows j k)
  rw [eval_sum8, eval_ofInt] at h
  simp only [eval_mul, ← dct_entry] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  have h' : ∑ n, dct j n * dct k n = (1 / 16) * ∑ n, 4 * dct j n * (4 * dct k n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [h', h]
  split_ifs <;> norm_num

/-- `Cᵀ · C = 1`: the transpose, the DCT-III with the same scaling, inverts the DCT-II. -/
theorem dct_transpose_mul : dct.transpose * dct = 1 := by
  ext i n
  have h := congrArg Cyc.eval (dct_cols i n)
  rw [eval_sum8, eval_ofInt] at h
  simp only [eval_mul, ← dct_entry] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  have h' : ∑ k, dct k i * dct k n = (1 / 16) * ∑ k, 4 * dct k i * (4 * dct k n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h', h]
  split_ifs <;> norm_num

/-- The inverse transform reconstructs: `Cᵀ (C x) = x` for every real vector. -/
theorem dct_reconstruct (x : Fin 8 → ℝ) : dct.transpose.mulVec (dct.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, dct_transpose_mul, Matrix.one_mulVec]

end DctLifting
