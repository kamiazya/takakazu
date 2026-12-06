import Radix2Fft.Fft

/-!
# Cyclic correlation and its convention

`ccorr n a b k` is the cyclic correlation over the integers, `Σ_i a i * b ((i + k) mod n)`
(`ccorr_eq`), written as a double sum with an indicator as `NttConvolution.cconv` is. Its
transform is the transform of `a` with the inverse root times the transform of `b`
(`ntt_ccorr`): over the complex numbers, for a real `a`, the transform with the conjugate root
is the conjugate of the transform, so this is the convention `conj(A) · B`, with `a` the
sequence that is conjugated. `fft_ccorr` states it for the fast transform, and
`fftCorr_ccorr` gives the correlation through the fast transform and its inverse.

This module depends on Lean core and `NttConvolution` only.
-/

namespace Radix2Fft

open NttConvolution

/-- The cyclic correlation: the sum of `a i * b j` over the pairs `i, j < n` with
`(i + k) % n = j`. -/
def ccorr (n : Nat) (a b : Nat → Nat) (k : Nat) : Nat :=
  sum n (fun i => sum n (fun j => if (i + k) % n = j then a i * b j else 0))

/-- The usual form of the cyclic correlation: the sum of `a i * b ((i + k) mod n)`. -/
theorem ccorr_eq {n : Nat} (hn : 0 < n) (a b : Nat → Nat) (k : Nat) :
    ccorr n a b k = sum n (fun i => a i * b ((i + k) % n)) :=
  sum_congr fun i _ => by
    rw [← sum_ite_eq (Nat.mod_lt (i + k) hn) (fun j => a i * b j)]
    apply sum_congr
    intro j _
    by_cases h : (i + k) % n = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun e => h e.symm)]

/-- A number below `2 * n` modulo `n`. -/
theorem mod_two_cases {x n : Nat} (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

/-- For `i, j, l < n`: `(i + l) % n = j` exactly when `l = (j + n - i) % n`. -/
theorem shift_iff {n i j l : Nat} (hi : i < n) (hj : j < n) (hl : l < n) :
    (i + l) % n = j ↔ l = (j + n - i) % n := by
  rw [mod_two_cases (by omega : i + l < 2 * n), mod_two_cases (by omega : j + n - i < 2 * n)]
  split <;> split <;> omega

/-- `(n - 1) * i + j` and `j + n - i` are congruent modulo `n`, for `i ≤ n`. -/
theorem neg_index_mod {n i j : Nat} (hi : i ≤ n) : ((n - 1) * i + j) % n = (j + n - i) % n := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.add_mod_right]
  · have h1 : (n - 1) * i + i = n * i := by
      rw [← Nat.succ_mul]; congr 1; omega
    have h2 : n * i = n * (i - 1) + n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [show (n - 1) * i + j = (j + n - i) + n * (i - 1) by omega, Nat.add_mul_mod_self_left]

/-- The correlation theorem: the transform of the cyclic correlation is the transform of `a`
with the inverse root `winv = w^(n-1)` times the transform of `b`, modulo `m`, on every index.
It needs `w^n = 1` modulo `m` and `n > 0` only. -/
theorem ntt_ccorr {m n w winv : Nat} (hroot : w ^ n % m = 1) (hn : 0 < n)
    (hwinv : winv % m = w ^ (n - 1) % m) (a b : Nat → Nat) (k : Nat) :
    ntt m n w (ccorr n a b) k = ntt m n winv a k * ntt m n w b k % m := by
  -- The sum over `l` picks `l = (j + n - i) % n`.
  have h1 : sum n (fun l => w ^ (l * k) * ccorr n a b l) =
      sum n (fun i => sum n (fun j => w ^ ((j + n - i) % n * k) * (a i * b j))) := by
    have e : ∀ l, w ^ (l * k) * ccorr n a b l = sum n (fun i => sum n (fun j =>
        if (i + l) % n = j then w ^ (l * k) * (a i * b j) else 0)) := by
      intro l
      rw [ccorr, mul_sum]
      apply sum_congr
      intro i _
      rw [mul_sum]
      apply sum_congr
      intro j _
      by_cases hl : (i + l) % n = j
      · rw [if_pos hl, if_pos hl]
      · rw [if_neg hl, if_neg hl, Nat.mul_zero]
    rw [sum_congr (fun l _ => e l), sum_comm]
    apply sum_congr
    intro i hi
    rw [sum_comm]
    apply sum_congr
    intro j hj
    rw [← sum_ite_eq (Nat.mod_lt (j + n - i) hn) (fun l => w ^ (l * k) * (a i * b j))]
    apply sum_congr
    intro l hl
    by_cases hc : (i + l) % n = j
    · rw [if_pos hc, if_pos ((shift_iff hi hj hl).1 hc)]
    · rw [if_neg hc, if_neg (fun e => hc ((shift_iff hi hj hl).2 e))]
  -- The product of the two sums, as a double sum.
  have h2 : sum n (fun i => winv ^ (i * k) * a i) * sum n (fun j => w ^ (j * k) * b j) =
      sum n (fun i => sum n (fun j => winv ^ (i * k) * w ^ (j * k) * (a i * b j))) := by
    rw [sum_mul]
    apply sum_congr
    intro i _
    rw [mul_sum]
    apply sum_congr
    intro j _
    rw [Nat.mul_mul_mul_comm]
  rw [ntt, ntt, ntt, ← Nat.mul_mod, h1, h2]
  refine sum_mod_congr fun i hi => sum_mod_congr fun j _ => mul_mod_congr_left _ ?_
  rw [Nat.mul_mod (winv ^ (i * k)), pow_mod winv, hwinv, ← pow_mod, ← Nat.pow_mul, ← Nat.mul_mod,
    ← Nat.pow_add]
  apply pow_mod_congr hroot
  rw [show (n - 1) * (i * k) + j * k = ((n - 1) * i + j) * k by
      rw [Nat.add_mul, Nat.mul_assoc],
    Nat.mul_mod ((j + n - i) % n), Nat.mod_mod, Nat.mul_mod ((n - 1) * i + j),
    neg_index_mod (Nat.le_of_lt hi)]

/-- The correlation theorem for the fast transform, for admissible parameters of the length
`2^s`, `winv = w^(n-1)` and `m > 1`, on every index below `2^s`. -/
theorem fft_ccorr {m s w ninv winv : Nat} (hm : 1 < m) (h : Admissible m (2 ^ s) w ninv)
    (hwinv : winv % m = w ^ (2 ^ s - 1) % m) (a b : Nat → Nat) {k : Nat} (hk : k < 2 ^ s) :
    fft m w s (ccorr (2 ^ s) a b) k = fft m winv s a k * fft m w s b k % m := by
  have hm0 : 0 < m := by omega
  rw [fft_eq_ntt hm0 s w _ (turns_of_admissible hm h) k hk,
    fft_eq_ntt hm0 s winv a (turns_inv_of_admissible hm h hwinv) k hk,
    fft_eq_ntt hm0 s w b (turns_of_admissible hm h) k hk]
  exact ntt_ccorr h.root (Nat.two_pow_pos s) hwinv a b k

/-- Correlation through the fast transform: the inverse fast transform of the product of the
transform of `a` with the inverse root and the transform of `b` is the cyclic correlation modulo
`m`, on every index below `2^s`. -/
theorem fftCorr_ccorr {m s w ninv winv : Nat} (hm : 1 < m) (h : Admissible m (2 ^ s) w ninv)
    (hwinv : winv % m = w ^ (2 ^ s - 1) % m) (a b : Nat → Nat) {k : Nat} (hk : k < 2 ^ s) :
    ifft m s winv ninv (fun i => fft m winv s a i * fft m w s b i % m) k =
      ccorr (2 ^ s) a b k % m := by
  have hm0 : 0 < m := by omega
  rw [ifft_eq_intt hm0 (turns_inv_of_admissible hm h hwinv) _ hk,
    intt_congr (y := fft m w s (ccorr (2 ^ s) a b)) (fun j hj => by
      rw [fft_ccorr hm h hwinv a b hj, Nat.mod_mod]),
    ← ifft_eq_intt hm0 (turns_inv_of_admissible hm h hwinv) _ hk, ifft_fft hm h hwinv _ hk]

end Radix2Fft
