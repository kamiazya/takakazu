import ComplexPairs.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# The algebraic interpretation: over exact scalars, the pairs are ℂ

With exact real scalars (`realOps`: `+`, `-`, `*`, `/` of `ℝ`, nothing rounded), a pair
`(re, im)` is read as the complex number `re + im·i` by mathlib's equivalence
`Complex.equivRealProd : ℂ ≃ ℝ × ℝ` (`toC = Complex.equivRealProd.symm`, a bijection). Under
it each pair operation of `ComplexPairs.Defs` is the operation of mathlib's `ℂ`: `toC_add`,
`toC_sub`, `toC_neg`, `toC_conj`, `normSq_eq`, `toC_mul`, and, for a divisor `w ≠ (0, 0)`,
`toC_divNaive` and `toC_divSmith`: the textbook formula and Smith's algorithm both compute
`z / w` (`toC_smithC` and `toC_smithD` for each branch where its pivot is not zero). The
divisor `(0, 0)` is excluded: there Lean's `x / 0 = 0` would make the statements true by a
convention of the proof assistant. These are statements about exact scalars only. They say nothing about binary32
scalars, whose operations round (`ComplexPairs.Proof.Error`, `ComplexPairs.Proof.Controls`).

Searched before writing (AGENTS.md): mathlib v4.19.0 has `Complex.equivRealProd`,
`Complex.normSq`, `starRingEnd ℂ` (conjugation), `Complex.div_re` and `Complex.div_im`,
which are used; it has no Smith's algorithm and no complex number over a scalar interface.
Among the experiments, `experiments/dimensioned-quantities` instantiates the binary32
interface with exact arithmetic too (`Dimensioned.exactOps`), over its own rational numbers;
none instantiates it with `ℝ`, which the reading in mathlib's `ℂ` needs, so `realOps` is
defined here.
-/

namespace ComplexPairs

open Evidentc

/-- Exact real arithmetic as a scalar semantics: nothing is rounded. Literals are their
decimal values; negation is that of `ℝ`, the conversion from `u32` is exact, the square root is
`Real.sqrt`, the truncation is toward zero, `<` is the order of `ℝ`, and the two conversions to
`u32` and the reading of the exponent field are undefined. The pair operations
use `+`, `-`, `*` and `/` only. Division is that of `ℝ` in Lean, with `x / 0 = 0`. -/
noncomputable def realOps : Binary32Ops ℝ :=
  ⟨fun m e => (m : ℝ) / 10 ^ e, (· * ·), (· / ·), (· + ·), (· - ·), (- ·), fun n => (n.toNat : ℝ),
    Real.sqrt, fun x => if 0 ≤ x then (⌊x⌋ : ℝ) else (⌈x⌉ : ℝ), fun x => (⌊x⌋ : ℝ), fun _ => none,
    fun _ => none, fun _ => none,
    fun x y => decide (x < y)⟩

/-- `|x| ≤ |y|` on real numbers. -/
noncomputable def absLeReal (x y : ℝ) : Bool := decide (|x| ≤ |y|)

/-- The complex number of a pair: `(re, im) ↦ re + im·i`, mathlib's bijection. -/
def toC : ℝ × ℝ → ℂ := Complex.equivRealProd.symm

@[simp] theorem toC_re (z : ℝ × ℝ) : (toC z).re = z.1 := rfl
@[simp] theorem toC_im (z : ℝ × ℝ) : (toC z).im = z.2 := rfl

theorem toC_bijective : Function.Bijective toC := Complex.equivRealProd.symm.bijective

theorem toC_add (z w : ℝ × ℝ) : toC (add realOps z w) = toC z + toC w := by
  apply Complex.ext <;> simp [add, realOps]

theorem toC_sub (z w : ℝ × ℝ) : toC (sub realOps z w) = toC z - toC w := by
  apply Complex.ext <;> simp [sub, realOps]

theorem toC_neg (z : ℝ × ℝ) : toC (neg (- ·) z) = -toC z := by
  apply Complex.ext <;> simp [neg]

theorem toC_conj (z : ℝ × ℝ) : toC (conj (- ·) z) = (starRingEnd ℂ) (toC z) := by
  apply Complex.ext <;> simp [conj]

theorem normSq_eq (z : ℝ × ℝ) : normSq realOps z = Complex.normSq (toC z) := by
  simp [normSq, realOps, Complex.normSq_apply]

/-- **The pair product is the product of ℂ.** -/
theorem toC_mul (z w : ℝ × ℝ) : toC (mul realOps z w) = toC z * toC w := by
  apply Complex.ext <;> simp [mul, realOps]

theorem ne_zero_iff (w : ℝ × ℝ) : w ≠ (0, 0) ↔ w.1 ^ 2 + w.2 ^ 2 ≠ 0 := by
  constructor
  · intro h h0
    have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    exact h (Prod.ext h1 h2)
  · intro h hw0
    rw [hw0] at h
    exact h (show (0 : ℝ) ^ 2 + 0 ^ 2 = 0 by norm_num)

/-- **The textbook division is the division of ℂ**, for a divisor other than `(0, 0)`. -/
theorem toC_divNaive (z w : ℝ × ℝ) (hw : w ≠ (0, 0)) :
    toC (divNaive realOps z w) = toC z / toC w := by
  have h := (ne_zero_iff w).1 hw
  rw [sq, sq] at h
  apply Complex.ext <;>
    simp only [divNaive, realOps, toC_re, toC_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply] <;> field_simp

theorem toC_smithC (z w : ℝ × ℝ) (hw : w ≠ (0, 0)) (hc : w.1 ≠ 0) :
    toC (smithC realOps z w) = toC z / toC w := by
  have h := (ne_zero_iff w).1 hw
  have ht : w.1 + w.2 * (w.2 / w.1) ≠ 0 := by
    have : w.1 + w.2 * (w.2 / w.1) = (w.1 ^ 2 + w.2 ^ 2) / w.1 := by field_simp; ring
    rw [this]; exact div_ne_zero h hc
  have ht' : w.1 * w.1 + w.2 * w.2 ≠ 0 := by rwa [← sq, ← sq]
  apply Complex.ext
  · simp only [smithC, realOps, toC_re, toC_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    field_simp
  · simp only [smithC, realOps, toC_re, toC_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    field_simp

theorem toC_smithD (z w : ℝ × ℝ) (hw : w ≠ (0, 0)) (hd : w.2 ≠ 0) :
    toC (smithD realOps z w) = toC z / toC w := by
  have h := (ne_zero_iff w).1 hw
  have ht : w.1 * (w.1 / w.2) + w.2 ≠ 0 := by
    have : w.1 * (w.1 / w.2) + w.2 = (w.1 ^ 2 + w.2 ^ 2) / w.2 := by field_simp; ring
    rw [this]; exact div_ne_zero h hd
  have ht' : w.1 * w.1 + w.2 * w.2 ≠ 0 := by rwa [← sq, ← sq]
  apply Complex.ext
  · simp only [smithD, realOps, toC_re, toC_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    field_simp
  · simp only [smithD, realOps, toC_re, toC_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    field_simp
    ring

/-- **Smith's algorithm is the division of ℂ**, for a divisor other than `(0, 0)`: in the
branch `|d| ≤ |c|` the component `c` is not zero, in the other `d` is not. -/
theorem toC_divSmith (z w : ℝ × ℝ) (hw : w ≠ (0, 0)) :
    toC (divSmith realOps absLeReal z w) = toC z / toC w := by
  unfold divSmith absLeReal
  by_cases hle : |w.2| ≤ |w.1|
  · rw [if_pos (by simpa using hle)]
    apply toC_smithC z w hw
    intro hc
    rw [hc, abs_zero] at hle
    exact hw (Prod.ext hc (abs_nonpos_iff.1 hle))
  · rw [if_neg (by simpa using hle)]
    apply toC_smithD z w hw
    intro hd
    rw [hd, abs_zero] at hle
    exact hle (abs_nonneg _)

end ComplexPairs
