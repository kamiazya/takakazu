import NttConvolution.Transform

/-!
# Cyclic and linear convolution: cropping and the necessity of padding

`NttConvolution.cconv_eq_lconv_of_padded` (experiments/ntt-convolution) proves that the cyclic
convolution of length `n` is the linear one when the sequences are zero from the indices `la`
and `lb` on and `la + lb ≤ n + 1`. This module adds:

* `lconv_crop`: under the same padding, the linear convolution is zero from the index
  `la + lb - 1` on, so its first `la + lb - 1` coefficients are all of it (cropping);
* `lconv_lt_cconv_of_short`, `cconv_ne_lconv_of_short`: the condition cannot be weakened for sequences of natural numbers
  whose last terms are not zero: with `la, lb ≤ n` and `n + 1 < la + lb`, the cyclic and the
  linear convolution differ at the index `la + lb - 2 - n`, where the product of the two last
  terms wraps around.

This module depends on Lean core and `NttConvolution` only.
-/

namespace Radix2Fft

open NttConvolution

theorem sum_zero {n : Nat} {f : Nat → Nat} (h : ∀ j, j < n → f j = 0) : sum n f = 0 := by
  rw [sum_congr (g := fun _ => 0) h, sum_const, Nat.mul_zero]

theorem sum_le_sum {n : Nat} {f g : Nat → Nat} (h : ∀ j, j < n → f j ≤ g j) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [sum]
    exact Nat.add_le_add (ih fun j hj => h j (by omega)) (h n (by omega))

/-- A sum with every term at most the other's and one term less is less. -/
theorem sum_lt_sum {n i : Nat} {f g : Nat → Nat} (h : ∀ j, j < n → f j ≤ g j) (hi : i < n)
    (hlt : f i < g i) : sum n f < sum n g := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    by_cases e : i = n
    · subst e
      exact Nat.add_lt_add_of_le_of_lt (sum_le_sum fun j hj => h j (by omega)) hlt
    · exact Nat.add_lt_add_of_lt_of_le (ih (fun j hj => h j (by omega)) (by omega)) (h n (by omega))

/-- Cropping: for sequences zero from the indices `la` and `lb` on, the linear convolution is
zero on every index from `la + lb - 1` on. -/
theorem lconv_crop {n la lb : Nat} {a b : Nat → Nat} (ha : ∀ i, la ≤ i → a i = 0)
    (hb : ∀ j, lb ≤ j → b j = 0) {k : Nat} (hk : la + lb - 1 ≤ k) : lconv n a b k = 0 :=
  sum_zero fun i _ => sum_zero fun j _ => by
    by_cases hij : i + j = k
    · rw [if_pos hij]
      by_cases hi : la ≤ i
      · rw [ha i hi, Nat.zero_mul]
      · rw [hb j (by omega), Nat.mul_zero]
    · rw [if_neg hij]

/-- Padding is necessary: for sequences of natural numbers zero from the indices `la` and `lb`
on, with non-zero terms at `la - 1` and `lb - 1`, `la, lb ≤ n` and `n + 1 < la + lb`, the cyclic
convolution of length `n` differs from the linear one at the index `la + lb - 2 - n`: it is
larger by at least `a (la - 1) * b (lb - 1)`. -/
theorem lconv_lt_cconv_of_short {n la lb : Nat} {a b : Nat → Nat} (ha : ∀ i, la ≤ i → a i = 0)
    (hb : ∀ j, lb ≤ j → b j = 0) (ha' : a (la - 1) ≠ 0) (hb' : b (lb - 1) ≠ 0) (hla : la ≤ n)
    (hlb : lb ≤ n) (hshort : n + 1 < la + lb) :
    lconv n a b (la + lb - 2 - n) < cconv n a b (la + lb - 2 - n) := by
  have hla1 : 1 ≤ la := by
    rcases Nat.eq_zero_or_pos la with h0 | h0
    · exact absurd (ha (la - 1) (by omega)) ha'
    · exact h0
  have hlb1 : 1 ≤ lb := by
    rcases Nat.eq_zero_or_pos lb with h0 | h0
    · exact absurd (hb (lb - 1) (by omega)) hb'
    · exact h0
  have hkn : la + lb - 2 - n < n := by omega
  -- Every term of the linear convolution is a term of the cyclic one.
  have hle : ∀ i j, (if i + j = la + lb - 2 - n then a i * b j else 0) ≤
      (if (i + j) % n = la + lb - 2 - n then a i * b j else 0) := by
    intro i j
    by_cases e : i + j = la + lb - 2 - n
    · rw [if_pos e, if_pos (by rw [e]; exact Nat.mod_eq_of_lt hkn)]
      exact Nat.le_refl _
    · rw [if_neg e]; exact Nat.zero_le _
  refine sum_lt_sum (fun i _ => sum_le_sum fun j _ => hle i j) (i := la - 1) (by omega) ?_
  refine sum_lt_sum (fun j _ => hle (la - 1) j) (i := lb - 1) (by omega) ?_
  -- The product of the last terms: at `la + lb - 2 = (la + lb - 2 - n) + n` it wraps around.
  rw [if_neg (by omega), if_pos (by
    rw [show la - 1 + (lb - 1) = (la + lb - 2 - n) + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hkn)]
  exact Nat.pos_of_ne_zero (Nat.mul_ne_zero ha' hb')

/-- The strict inequality as an inequality of the two convolutions. -/
theorem cconv_ne_lconv_of_short {n la lb : Nat} {a b : Nat → Nat} (ha : ∀ i, la ≤ i → a i = 0)
    (hb : ∀ j, lb ≤ j → b j = 0) (ha' : a (la - 1) ≠ 0) (hb' : b (lb - 1) ≠ 0) (hla : la ≤ n)
    (hlb : lb ≤ n) (hshort : n + 1 < la + lb) :
    cconv n a b (la + lb - 2 - n) ≠ lconv n a b (la + lb - 2 - n) :=
  Nat.ne_of_gt (lconv_lt_cconv_of_short ha hb ha' hb' hla hlb hshort)

end Radix2Fft
