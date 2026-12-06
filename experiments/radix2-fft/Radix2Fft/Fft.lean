import NttConvolution.Transform

/-!
# The radix-2 fast transform over residues

The direct transform `NttConvolution.ntt`, its inverse `NttConvolution.intt`, the cyclic and
linear convolutions `NttConvolution.cconv` and `NttConvolution.lconv`, the admissible
parameters `NttConvolution.Admissible` and the sums `NttConvolution.sum` are those of
`experiments/ntt-convolution`; nothing of them is redefined here.

* `fft m w s x k`: the radix-2 decimation-in-time transform of length `2^s` (Cooley and Tukey),
  by recursion on `s`: the transforms `E` and `O` of the even and the odd terms with the root
  `w^2`, and the butterfly `E k + w^k O k`, `E k - w^k O k`, modulo `m`.
* `HalfTurn m s w`: `w^(2^s) = -1` modulo `m`, the condition of the butterfly for the length
  `2^(s+1)`; `Turns m s w` is it for the length `2^s` (no condition for `s = 0`).
* `fft_eq_ntt`: the fast transform is the direct transform on every index below `2^s`, for
  every modulus and every root that turns half.
* `turns_of_admissible`, `turns_inv_of_admissible`: every root of admissible parameters of the length
  `2^s` turns half (for a modulus above 1), and so does its inverse `w^(n-1)`: the theorems of
  ntt-convolution carry over to the fast transform (`ifft_fft`, `fftConv_cconv`,
  `fftConv_exact`).
* `ifft m s winv ninv X k`: `ninv` times the fast transform with the inverse root, modulo `m`.

This module depends on Lean core and `NttConvolution` only.
-/

namespace Radix2Fft

open NttConvolution

/-! ## Sums split by parity -/

/-- A sum of `2 * h` terms is the sum of the even terms and the sum of the odd terms. -/
theorem sum_two_mul (h : Nat) (f : Nat → Nat) :
    sum (2 * h) f = sum h (fun i => f (2 * i)) + sum h (fun i => f (2 * i + 1)) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega]
    simp only [sum]
    rw [ih]
    omega

/-! ## The definition -/

/-- The even terms of a sequence. -/
def evens (x : Nat → Nat) : Nat → Nat := fun j => x (2 * j)

/-- The odd terms of a sequence. -/
def odds (x : Nat → Nat) : Nat → Nat := fun j => x (2 * j + 1)

/-- The radix-2 decimation-in-time transform of length `2^s` with the root `w`, modulo `m`:
`x 0` for the length 1; for the length `2^(s+1)`, with `E` and `O` the transforms of the even
and odd terms with the root `w^2`, and `t k = w^k * O k`, the butterfly `E k + t k` on the
indices `k < 2^s` and `E k + (m - t k)` on the indices `2^s + k`. -/
def fft (m : Nat) : (w s : Nat) → (Nat → Nat) → Nat → Nat
  | _, 0, x, _ => x 0 % m
  | w, s + 1, x, k =>
    if k < 2 ^ s then
      (fft m (w ^ 2 % m) s (evens x) k + w ^ k % m * fft m (w ^ 2 % m) s (odds x) k % m) % m
    else
      (fft m (w ^ 2 % m) s (evens x) (k - 2 ^ s) +
        (m - w ^ (k - 2 ^ s) % m * fft m (w ^ 2 % m) s (odds x) (k - 2 ^ s) % m)) % m

/-- `w^(2^s) = -1` modulo `m`: the root of the length `2^(s+1)` turns half at the half length. -/
def HalfTurn (m s w : Nat) : Prop := w ^ 2 ^ s % m = m - 1

instance (m s w : Nat) : Decidable (HalfTurn m s w) := inferInstanceAs (Decidable (_ = _))

/-- The condition of the fast transform of length `2^s`: none for the length 1, the half turn
otherwise. -/
def Turns (m : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | s + 1, w => HalfTurn m s w

/-! ## Equivalence with the direct transform -/

/-- The direct transform of length `2 * h` from the two transforms of length `h` of the even and
the odd terms, with the root `w^2`, on every index (no condition on `w`). -/
theorem ntt_two_mul (m h w : Nat) (x : Nat → Nat) (k : Nat) :
    ntt m (2 * h) w x k =
      (ntt m h (w ^ 2 % m) (evens x) k + w ^ k % m * ntt m h (w ^ 2 % m) (odds x) k % m) % m := by
  have he : sum h (fun i => (w ^ 2 % m) ^ (i * k) * evens x i) % m =
      sum h (fun i => w ^ (2 * i * k) * x (2 * i)) % m :=
    sum_mod_congr fun i _ => by
      rw [Nat.mul_mod, ← pow_mod, ← Nat.pow_mul, ← Nat.mul_mod, Nat.mul_assoc]
      rfl
  have ho : w ^ k % m * (sum h (fun i => (w ^ 2 % m) ^ (i * k) * odds x i) % m) % m =
      sum h (fun i => w ^ ((2 * i + 1) * k) * x (2 * i + 1)) % m := by
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, mul_sum]
    exact sum_mod_congr fun i _ => by
      rw [mul_mod_congr_right (w ^ k)
          (mul_mod_congr_left (odds x i) (pow_mod (w ^ 2) (i * k) m).symm),
        ← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add,
        show k + 2 * (i * k) = (2 * i + 1) * k by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_comm]]
      rfl
  rw [ntt, ntt, ntt, ho, sum_two_mul, he, ← Nat.add_mod]

/-- For `t < m`, `(m - 1) * t` is `m - t` modulo `m`. -/
theorem mul_pred_mod {m t : Nat} (ht : t < m) : (m - 1) * t % m = (m - t) % m := by
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0; simp
  · have h1 : (m - 1) * t + t = m * t := by
      rw [← Nat.succ_mul]; congr 1; omega
    have h2 : m * t = m * (t - 1) + m := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [show (m - 1) * t = (m - t) + m * (t - 1) by omega, Nat.add_mul_mod_self_left]

/-- The half turn of `w` for the length `2^(s+2)` is the half turn of `w^2` for `2^(s+1)`. -/
theorem halfTurn_sq {m s w : Nat} (h : HalfTurn m (s + 1) w) : HalfTurn m s (w ^ 2 % m) := by
  unfold HalfTurn at *
  rw [← pow_mod, ← Nat.pow_mul, ← Nat.pow_succ', h]

theorem turns_sq {m s w : Nat} (h : Turns m (s + 1) w) : Turns m s (w ^ 2 % m) := by
  cases s with
  | zero => trivial
  | succ s => exact halfTurn_sq h

/-- The fast transform is the direct transform on every index below `2^s`, for every modulus
`m > 0` and root `w` with `Turns m s w`. -/
theorem fft_eq_ntt {m : Nat} (hm : 0 < m) :
    ∀ (s w : Nat) (x : Nat → Nat), Turns m s w → ∀ k, k < 2 ^ s → fft m w s x k = ntt m (2 ^ s) w x k := by
  intro s
  induction s with
  | zero =>
    intro w x _ k hk
    have : k = 0 := by omega
    subst this
    simp [fft, ntt, sum]
  | succ s ih =>
    intro w x ht k hk
    have ihe := ih (w ^ 2 % m) (evens x) (turns_sq ht)
    have iho := ih (w ^ 2 % m) (odds x) (turns_sq ht)
    rw [Nat.pow_succ', ntt_two_mul]
    rcases Nat.lt_or_ge k (2 ^ s) with hlt | hge
    · rw [fft, if_pos hlt, ihe k hlt, iho k hlt]
    · -- The upper half: `k = 2^s + k'`.
      rcases Nat.lt_or_ge m 2 with hm1 | hm1
      · have : m = 1 := by omega
        subst this
        rw [Nat.mod_one, fft]
        split <;> exact Nat.mod_one _
      obtain ⟨k', rfl⟩ : ∃ k', k = 2 ^ s + k' := ⟨k - 2 ^ s, by omega⟩
      have hk' : k' < 2 ^ s := by rw [Nat.pow_succ] at hk; omega
      rw [fft, if_neg (by omega), Nat.add_sub_cancel_left, ihe k' hk', iho k' hk']
      -- `w^2` has `(w^2)^(2^s) = 1`, so the half transforms are periodic.
      have hroot : (w ^ 2 % m) ^ 2 ^ s % m = 1 := by
        have h2 : HalfTurn m s w := ht
        rw [← pow_mod, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul, pow_mod, h2]
        rw [show (m - 1) ^ 2 = (m - 1) * (m - 1) from Nat.pow_two _,
          mul_pred_mod (by omega : m - 1 < m), Nat.sub_sub_self (by omega),
          Nat.mod_eq_of_lt hm1]
      have hper : ∀ y : Nat → Nat, ntt m (2 ^ s) (w ^ 2 % m) y (2 ^ s + k') =
          ntt m (2 ^ s) (w ^ 2 % m) y k' := fun y =>
        sum_mod_congr fun j _ => mul_mod_congr_left _ (pow_mod_congr hroot (by
          rw [Nat.mul_add, Nat.add_comm, Nat.mul_comm j (2 ^ s), Nat.add_mul_mod_self_left]))
      rw [hper, hper]
      -- `w^(2^s + k') = -w^k'`.
      rw [Nat.add_mod (ntt m (2 ^ s) (w ^ 2 % m) (evens x) k'),
        Nat.add_mod (ntt m (2 ^ s) (w ^ 2 % m) (evens x) k') (w ^ (2 ^ s + k') % m * _ % m)]
      congr 2
      have hw : w ^ (2 ^ s + k') % m = (m - 1) * (w ^ k' % m) % m := by
        have h2 : HalfTurn m s w := ht
        rw [Nat.pow_add, Nat.mul_mod, h2]
      have ht' : w ^ k' % m * ntt m (2 ^ s) (w ^ 2 % m) (odds x) k' % m < m := Nat.mod_lt _ hm
      rw [← mul_pred_mod ht', Nat.mod_mod, hw, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]

/-! ## Admissible roots turn half -/

/-- Every root of admissible parameters of the length `2^(s+1)` turns half, for `m > 1`:
the sum of `w^(i * 2^s)` over `i < 2^(s+1)` is `2^s * (1 + w^(2^s))`, which must be `0`, and
`2^s` is invertible since `2^(s+1)` is. -/
theorem halfTurn_of_admissible {m s w ninv : Nat} (hm : 1 < m) (h : Admissible m (2 ^ (s + 1)) w ninv) :
    HalfTurn m s w := by
  have hh : 0 < 2 ^ s := Nat.two_pow_pos s
  have hn : 2 ^ (s + 1) = 2 * 2 ^ s := Nat.pow_succ'
  have h0 := h.ortho (2 ^ s) (by omega) hh
  rw [hn, sum_two_mul] at h0
  have he : sum (2 ^ s) (fun i => w ^ (2 * i * 2 ^ s)) % m = sum (2 ^ s) (fun _ => 1) % m :=
    sum_mod_congr fun i _ => by
      rw [pow_mod_period h.root, hn,
        show 2 * i * 2 ^ s = i * (2 * 2 ^ s) by rw [Nat.mul_comm 2 i, Nat.mul_assoc],
        Nat.mul_mod_left, Nat.pow_zero]
  have ho : sum (2 ^ s) (fun i => w ^ ((2 * i + 1) * 2 ^ s)) % m =
      sum (2 ^ s) (fun _ => w ^ 2 ^ s) % m :=
    sum_mod_congr fun i _ => pow_mod_congr h.root (by
      rw [hn, show (2 * i + 1) * 2 ^ s = 2 ^ s + i * (2 * 2 ^ s) by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 i, Nat.mul_assoc, Nat.add_comm],
        Nat.add_mul_mod_self_right])
  rw [Nat.add_mod, he, ho, ← Nat.add_mod, sum_const, sum_const, Nat.mul_one] at h0
  have h0' : 2 ^ s * (1 + w ^ 2 ^ s) % m = 0 := by rw [Nat.mul_add, Nat.mul_one]; exact h0
  -- Multiply by `2 * ninv`.
  have hinv := h.ninv
  rw [hn] at hinv
  have h1 : (1 + w ^ 2 ^ s) % m = 0 := by
    have e : (1 + w ^ 2 ^ s) % m = 2 * 2 ^ s * ninv * (1 + w ^ 2 ^ s) % m := by
      rw [Nat.mul_mod (2 * 2 ^ s * ninv), hinv, Nat.one_mul, Nat.mod_mod]
    rw [e, show 2 * 2 ^ s * ninv * (1 + w ^ 2 ^ s) = 2 * ninv * (2 ^ s * (1 + w ^ 2 ^ s)) by
      rw [Nat.mul_assoc 2, Nat.mul_comm (2 ^ s) ninv, ← Nat.mul_assoc, Nat.mul_assoc (2 * ninv)],
      Nat.mul_mod, h0', Nat.mul_zero, Nat.zero_mod]
  unfold HalfTurn
  have hr : w ^ 2 ^ s % m < m := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hm] at h1
  rcases Nat.lt_or_ge (1 + w ^ 2 ^ s % m) m with hl | hl
  · rw [Nat.mod_eq_of_lt hl] at h1; omega
  · omega

theorem turns_of_admissible {m s w ninv : Nat} (hm : 1 < m) (h : Admissible m (2 ^ s) w ninv) :
    Turns m s w := by
  cases s with
  | zero => trivial
  | succ s => exact halfTurn_of_admissible hm h

/-- The inverse root `winv = w^(n-1)` of admissible parameters of the length `2^(s+1)` turns
half too: `(2^(s+1) - 1) * 2^s` is `2^s` modulo `2^(s+1)`. -/
theorem halfTurn_inv_of_admissible {m s w ninv winv : Nat} (hm : 1 < m)
    (h : Admissible m (2 ^ (s + 1)) w ninv) (hwinv : winv % m = w ^ (2 ^ (s + 1) - 1) % m) :
    HalfTurn m s winv := by
  have hw := halfTurn_of_admissible hm h
  unfold HalfTurn at *
  rw [pow_mod, hwinv, ← pow_mod, ← Nat.pow_mul, ← hw]
  apply pow_mod_congr h.root
  obtain ⟨h', hh'⟩ : ∃ h', 2 ^ s = h' + 1 := ⟨2 ^ s - 1, by have := Nat.two_pow_pos s; omega⟩
  rw [Nat.pow_succ', hh', show 2 * (h' + 1) - 1 = 2 * h' + 1 by omega,
    show (2 * h' + 1) * (h' + 1) = (h' + 1) + h' * (2 * (h' + 1)) by
      have e : h' * (2 * h') = 2 * h' * h' := Nat.mul_comm _ _
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega,
    Nat.add_mul_mod_self_right]

theorem turns_inv_of_admissible {m s w ninv winv : Nat} (hm : 1 < m) (h : Admissible m (2 ^ s) w ninv)
    (hwinv : winv % m = w ^ (2 ^ s - 1) % m) : Turns m s winv := by
  cases s with
  | zero => trivial
  | succ s => exact halfTurn_inv_of_admissible hm h hwinv

/-! ## The inverse and the convolution through the fast transform -/

/-- The inverse fast transform: `ninv` times the fast transform with the inverse root, modulo
`m`. The forward transform has no factor; the factor `1/n` is on the inverse side only, as in
`NttConvolution.intt`. -/
def ifft (m s winv ninv : Nat) (X : Nat → Nat) (k : Nat) : Nat := ninv * fft m winv s X k % m

/-- The inverse fast transform is the inverse direct transform on every index below `2^s`. -/
theorem ifft_eq_intt {m s winv ninv : Nat} (hm : 0 < m) (ht : Turns m s winv) (X : Nat → Nat)
    {k : Nat} (hk : k < 2 ^ s) : ifft m s winv ninv X k = intt m (2 ^ s) winv ninv X k := by
  rw [ifft, intt, fft_eq_ntt hm s winv X ht k hk]

/-- The fast transform and the direct transform agree modulo `m` on the indices below `2^s`. -/
theorem fft_eq_ntt_mod {m s w : Nat} (hm : 0 < m) (ht : Turns m s w) (x : Nat → Nat) :
    ∀ j, j < 2 ^ s → fft m w s x j % m = ntt m (2 ^ s) w x j % m :=
  fun j hj => by rw [fft_eq_ntt hm s w x ht j hj]

/-- The inverse fast transform of the fast transform is the sequence modulo `m`, on every index
below `2^s`, for admissible parameters, `winv = w^(n-1)` and `m > 1`. -/
theorem ifft_fft {m s w ninv winv : Nat} (hm : 1 < m) (h : Admissible m (2 ^ s) w ninv)
    (hwinv : winv % m = w ^ (2 ^ s - 1) % m) (x : Nat → Nat) {k : Nat} (hk : k < 2 ^ s) :
    ifft m s winv ninv (fft m w s x) k = x k % m := by
  have hm0 : 0 < m := by omega
  rw [ifft_eq_intt hm0 (turns_inv_of_admissible hm h hwinv) _ hk,
    intt_congr (fft_eq_ntt_mod hm0 (turns_of_admissible hm h) x), intt_ntt h hwinv x hk]

/-- Convolution through the fast transform: the inverse fast transform of the pointwise product
of the fast transforms is the cyclic convolution modulo `m`, on every index below `2^s`. -/
theorem fftConv_cconv {m s w ninv winv : Nat} (hm : 1 < m) (h : Admissible m (2 ^ s) w ninv)
    (hwinv : winv % m = w ^ (2 ^ s - 1) % m) (a b : Nat → Nat) {k : Nat} (hk : k < 2 ^ s) :
    ifft m s winv ninv (fun i => fft m w s a i * fft m w s b i % m) k = cconv (2 ^ s) a b k % m := by
  have hm0 : 0 < m := by omega
  rw [ifft_eq_intt hm0 (turns_inv_of_admissible hm h hwinv) _ hk,
    intt_congr (y := fun i => ntt m (2 ^ s) w a i * ntt m (2 ^ s) w b i % m) (fun j hj => by
      rw [fft_eq_ntt hm0 s w a (turns_of_admissible hm h) j hj, fft_eq_ntt hm0 s w b (turns_of_admissible hm h) j hj]),
    intt_mul_ntt h hwinv a b hk]

/-- Exact integer convolution through the fast transform, under the bound `n * (A * B) < m`. -/
theorem fftConv_exact {m s w ninv winv A B : Nat} (hm : 1 < m) (h : Admissible m (2 ^ s) w ninv)
    (hwinv : winv % m = w ^ (2 ^ s - 1) % m) {a b : Nat → Nat} (ha : ∀ i, i < 2 ^ s → a i ≤ A)
    (hb : ∀ j, j < 2 ^ s → b j ≤ B) (hAB : 2 ^ s * (A * B) < m) {k : Nat} (hk : k < 2 ^ s) :
    ifft m s winv ninv (fun i => fft m w s a i * fft m w s b i % m) k = cconv (2 ^ s) a b k := by
  rw [fftConv_cconv hm h hwinv a b hk]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (cconv_le hk ha hb) hAB)

end Radix2Fft
