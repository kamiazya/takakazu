import Radix2Fft.Fft
import Radix2Fft.Iter
import Radix2Fft.Kernel

/-!
# Negative controls

Each control drops one condition and shows, on one concrete input decided by the kernel
(`decide +kernel`), that the conclusion then fails. The input is `δ₁ = (0, 1, 0, 0, 0, 0, 0, 0)`
unless stated, whose direct transform with the root `w` is the list of the powers `w^k`.

A single input shows that a condition is used, not how often it matters; the generator counts
the vectors on which each control differs.
-/

namespace Radix2Fft

open NttConvolution

/-- The sequence `(0, 1, 0, 0, 0, 0, 0, 0)`. -/
def delta1 : Nat → Nat := fun j => if j = 1 then 1 else 0

/-- No half turn: `41224 = 7669^2` has `41224^8 = 1` modulo `65521` but `41224^4 = 1`, not
`65520`. The butterflies of `fft` assume `w^4 = -1`, and the fast transform differs from the
direct transform with the same root. `kernel?` returns no program for it. -/
theorem wrong_twiddle :
    41224 ^ 8 % 65521 = 1 ∧ ¬ HalfTurn 65521 2 41224 ∧
    (List.range 8).map (fft 65521 41224 3 delta1) =
      [1, 41224, 65520, 24297, 65520, 24297, 1, 41224] ∧
    (List.range 8).map (ntt 65521 8 41224 delta1) =
      [1, 41224, 65520, 24297, 1, 41224, 65520, 24297] ∧
    kernel? 65521 41224 = none := by
  decide +kernel

/-- The convention of the root: the forward network with the inverse root `57490 = 7669^7`
returns the transform at `-k`, `(1, 7669^7, 7669^6, ...)`, not the transform with `7669`. -/
theorem swapped_root :
    (List.range 8).map (fft 65521 57490 3 delta1) =
      [1, 57490, 24297, 57852, 65520, 8031, 41224, 7669] ∧
    (List.range 8).map (ntt 65521 8 7669 delta1) =
      [1, 7669, 41224, 8031, 65520, 57852, 24297, 57490] := by
  decide +kernel

/-- The bit-reversal permutation: the iterative network returns the direct transform of `δ₁`;
without the permutation, it returns `(1, 65520, 1, 65520, ...)`, the transform of `δ₄`. -/
theorem missing_bitrev :
    fftIter 65521 7669 3 [0, 1, 0, 0, 0, 0, 0, 0] =
      [1, 7669, 41224, 8031, 65520, 57852, 24297, 57490] ∧
    fftIterNoBitrev 65521 7669 3 [0, 1, 0, 0, 0, 0, 0, 0] =
      [1, 65520, 1, 65520, 1, 65520, 1, 65520] := by
  decide +kernel

/-- The sequence of five ones and three zeros. -/
def fiveOnes : Nat → Nat := fun j => if j < 5 then 1 else 0

/-- Insufficient padding through the fast transform: for five ones and three zeros in both
sequences (`5 + 5 > 8 + 1`), the convolution through `fft` and `ifft` of the length 8 is the
cyclic convolution `(2, 2, 3, 4, 5, 4, 3, 2)`, and the linear convolution is
`(1, 2, 3, 4, 5, 4, 3, 2)`: they differ at the index `5 + 5 - 2 - 8 = 0`
(`cconv_ne_lconv_of_short`). ntt-convolution states the same pair for the direct transform
(`NttConvolution.padding_insufficient`). -/
theorem padding_short_fft :
    (List.range 8).map (ifft 65521 3 57490 57331
        (fun i => fft 65521 7669 3 fiveOnes i * fft 65521 7669 3 fiveOnes i % 65521)) =
      [2, 2, 3, 4, 5, 4, 3, 2] ∧
    (List.range 8).map (lconv 8 fiveOnes fiveOnes) = [1, 2, 3, 4, 5, 4, 3, 2] := by
  decide +kernel

/-- A modulus above `2^16`: the root `372528824` of order 8 modulo `998244353` turns half, but
the one-product multiplication of `fft8` needs `m ≤ 2^16`, and `kernel?` returns no program. -/
theorem rejected_large_modulus :
    HalfTurn 998244353 2 372528824 ∧ kernel? 998244353 372528824 = none := by
  decide +kernel

end Radix2Fft
