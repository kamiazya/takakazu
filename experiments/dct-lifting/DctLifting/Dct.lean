/-!
# The orthonormal 8-point DCT-II, exactly

The 8-point DCT-II with the orthonormal scaling is the matrix

  `C[k][n] = a(k) · cos((2n + 1) k π / 16)`, `a(0) = 1/√8`, `a(k) = 1/2` for `k > 0`,

for `k, n = 0, ..., 7`; its inverse is its transpose, the DCT-III with the same scaling.

Every entry of `4 · C` is `2 cos(j π / 16)` for an integer `j` (`4 · C[0][n] = √2 = 2 cos(4π/16)`),
and these numbers are polynomials with integer coefficients in `c = 2 cos(π / 16)`:
`t(0) = 2`, `t(1) = c`, `t(j + 2) = c · t(j + 1) - t(j)` gives `t(j) = 2 cos(j π / 16)`, and `c`
is a root of `t(8) = c^8 - 8c^6 + 20c^4 - 16c^2 + 2` because `2 cos(8π/16) = 0`. So the
orthogonality of `C` can be computed with polynomials of degree below 8 in which `X^8` is
replaced by `8X^6 - 20X^4 + 16X^2 - 2`: `Cyc` below, 8 integers with computable operations. The
identities `(4C)(4C)ᵀ = 16 · I` and `(4C)ᵀ(4C) = 16 · I` in the arithmetic of `Cyc` are decided
by the kernel (`dct_rows`, `dct_cols`), with no real numbers and no rounding.

`Cyc` is the arithmetic of the quotient ring `ℤ[X] / (X^8 - 8X^6 + 20X^4 - 16X^2 + 2)` by
design, but that is not proven here: no ring axiom of `Cyc` and no isomorphism with the
quotient is stated, and nothing below needs one. This module uses Lean core only and no real
numbers. What it does not say by itself is that the values of `Cyc` map to ℝ with
`X ↦ 2 cos(π/16)`; `DctLifting.Proof.Real` proves that with mathlib (`Cyc.eval` is additive
and multiplicative, `eval_tw`), and concludes `C · Cᵀ = 1` and `Cᵀ · C = 1` for the real
matrix.

A search of mathlib (v4.19.0) for `DCT`, `discrete cosine` and `cosine transform` found no
definition of a discrete cosine transform. `Polynomial.Chebyshev.C` is the polynomial of the
recurrence below, with `Polynomial.Chebyshev.C_two_mul_real_cos : (C ℝ n).eval (2 * cos θ) =
2 * cos (n * θ)`; `tw` writes that recurrence out on 8 integer coefficients, reduced modulo
`t(8)`, because the kernel has to compute with it and mathlib's polynomials are not computable.
-/

namespace DctLifting

/-- Eight integers, read as `a0 + a1 X + ... + a7 X^7` with `X^8` replaced by
`8X^6 - 20X^4 + 16X^2 - 2` in products. -/
structure Cyc where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  a6 : Int
  a7 : Int
  deriving DecidableEq, Repr

namespace Cyc

/-- The constant `n`. -/
def ofInt (n : Int) : Cyc := ⟨n, 0, 0, 0, 0, 0, 0, 0⟩

/-- The class of `X`. -/
def X : Cyc := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩

def add (p q : Cyc) : Cyc :=
  ⟨p.a0 + q.a0, p.a1 + q.a1, p.a2 + q.a2, p.a3 + q.a3, p.a4 + q.a4, p.a5 + q.a5, p.a6 + q.a6,
    p.a7 + q.a7⟩

def sub (p q : Cyc) : Cyc :=
  ⟨p.a0 - q.a0, p.a1 - q.a1, p.a2 - q.a2, p.a3 - q.a3, p.a4 - q.a4, p.a5 - q.a5, p.a6 - q.a6,
    p.a7 - q.a7⟩

/-- `n · p` for an integer `n`. -/
def smul (n : Int) (p : Cyc) : Cyc :=
  ⟨n * p.a0, n * p.a1, n * p.a2, n * p.a3, n * p.a4, n * p.a5, n * p.a6, n * p.a7⟩

/-- `X · p`, with `X^8` replaced by `8X^6 - 20X^4 + 16X^2 - 2`. -/
def mulX (p : Cyc) : Cyc :=
  ⟨-2 * p.a7, p.a0, p.a1 + 16 * p.a7, p.a2, p.a3 - 20 * p.a7, p.a4, p.a5 + 8 * p.a7, p.a6⟩

/-- `p · q`, by Horner's rule in `p`. -/
def mul (p q : Cyc) : Cyc :=
  add (smul p.a0 q) (mulX (add (smul p.a1 q) (mulX (add (smul p.a2 q) (mulX (add (smul p.a3 q)
    (mulX (add (smul p.a4 q) (mulX (add (smul p.a5 q) (mulX (add (smul p.a6 q)
      (mulX (smul p.a7 q))))))))))))))

instance : Add Cyc := ⟨add⟩
instance : Sub Cyc := ⟨sub⟩
instance : Mul Cyc := ⟨mul⟩

end Cyc

/-- `(t(j), t(j + 1))` of the recurrence `t(0) = 2`, `t(1) = X`, `t(j + 2) = X · t(j + 1) - t(j)`. -/
def twPair : Nat → Cyc × Cyc
  | 0 => (Cyc.ofInt 2, Cyc.X)
  | j + 1 => ((twPair j).2, (twPair j).2.mulX - (twPair j).1)

/-- `t(j)`, which is `2 cos(j π / 16)` at `X = 2 cos(π / 16)`. -/
def tw (j : Nat) : Cyc := (twPair j).1

/-- `4 · C[k][n]` for the orthonormal DCT-II: `√2 = t(4)` in the row `k = 0`, and
`2 cos((2n + 1) k π / 16) = t((2n + 1) k)` in the other rows. -/
def dct4 (k n : Fin 8) : Cyc := if k.val = 0 then tw 4 else tw ((2 * n.val + 1) * k.val)

/-- `4 · C[k][n]` with the row `k = 0` scaled like the others (`2 cos 0 = 2` instead of `√2`):
the DCT-II without the factor `1/√2` of its first row. -/
def dct4Unscaled (k n : Fin 8) : Cyc := tw ((2 * n.val + 1) * k.val)

/-- The sum of eight elements. -/
def sum8 (f : Fin 8 → Cyc) : Cyc := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

/-- The rows of `C` are orthonormal, `C · Cᵀ = 1`: `(4C)(4C)ᵀ = 16 · 1` in `Cyc`. -/
theorem dct_rows : ∀ j k : Fin 8,
    sum8 (fun n => dct4 j n * dct4 k n) = Cyc.ofInt (if j = k then 16 else 0) := by
  decide +kernel

/-- The columns of `C` are orthonormal, `Cᵀ · C = 1`: the transpose (the DCT-III with the same
scaling) inverts the DCT-II. -/
theorem dct_cols : ∀ i n : Fin 8,
    sum8 (fun k => dct4 k i * dct4 k n) = Cyc.ofInt (if i = n then 16 else 0) := by
  decide +kernel

/-- `C[k][7 - n] = (-1)^k · C[k][n]`: the symmetry that the even/odd split of a fast DCT uses. -/
theorem dct_mirror : ∀ k n : Fin 8,
    dct4 k n.rev = if k.val % 2 = 0 then dct4 k n else Cyc.ofInt 0 - dct4 k n := by
  decide +kernel

/-- `X` is a square root of two shifted: `t(4)^2 = 2`, so the entry of the first row is `√2`
up to sign (the sign is fixed over ℝ, `DctLifting.Proof.Real`). -/
theorem tw4_sq : tw 4 * tw 4 = Cyc.ofInt 2 := by decide +kernel

/-- `t(8) = 0` in `Cyc`, as `2 cos(π / 2) = 0`. -/
theorem tw8 : tw 8 = Cyc.ofInt 0 := by decide +kernel

/-! ## Negative control: a wrong normalization -/

/-- Without the factor `1/√2` of the first row, the first row has squared norm `2`, not `1`
(`16 · 2 = 32`). -/
theorem unscaled_row0 : sum8 (fun n => dct4Unscaled 0 n * dct4Unscaled 0 n) = Cyc.ofInt 32 := by
  decide +kernel

/-- On the constant vector `x = (1, ..., 1)`, the transpose applied to the unscaled transform
returns `2 · x`, not `x` (`16 · (Cᵀ C x)[i] = 32` for every `i`), while the orthonormal `C`
returns `x`. -/
theorem unscaled_not_inverse : ∀ i : Fin 8,
    sum8 (fun k => dct4Unscaled k i * sum8 (fun n => dct4Unscaled k n)) = Cyc.ofInt 32 ∧
      sum8 (fun k => dct4 k i * sum8 (fun n => dct4 k n)) = Cyc.ofInt 16 := by
  decide +kernel

end DctLifting
