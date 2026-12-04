import NttConvolution.Sum
import ModularArithmetic.Kernel

/-!
# The number-theoretic transform and the cyclic convolution

Sequences are functions `Nat → Nat` read on the indices below the length `n`; residues modulo
`m` are natural numbers reduced with `%`, the numbers of the residues `Fin m` of
`ModularArithmetic` (`ModularArithmetic.val_reduce`, `ntt_val`).

* `ntt m n w x k`: the direct (quadratic) transform, the sum of `w^(j*k) * x j` over `j < n`,
  modulo `m`.
* `intt m n winv ninv X k`: `ninv` times the transform with the root `winv`, modulo `m`.
* `cconv n a b k`: the cyclic convolution over the integers, the sum of `a i * b j` over the
  pairs `i, j < n` with `(i + j) % n = k`; `cconv_eq` is the usual form, the sum of
  `a i * b ((k - i) mod n)`.
* `lconv n a b k`: the linear convolution, the sum of `a i * b j` over `i + j = k`.

The parameters are admissible (`Admissible m n w ninv`) when `w^n = 1`, the sum of `w^(i*e)`
over `i < n` is `0` for every `0 < e < n` (`w` is a principal `n`-th root of unity), and
`n * ninv = 1`, all modulo `m`. The modulus need not be prime and nothing here uses a field;
the three conditions are decidable and are checked by evaluation for an instance. They imply
that `w` has order exactly `n` (`Admissible.order`).

Under these conditions, for every length and modulus (`intt_ntt`, `intt_mul_ntt` and
`conv_exact` also need `winv = w^(n-1)` modulo `m`):

* `intt_ntt`: the inverse transform of the transform is the sequence, reduced modulo `m`;
* `ntt_cconv`: the transform of the cyclic convolution is the pointwise product of the
  transforms (the convolution theorem; it needs `w^n = 1` only);
* `intt_mul_ntt`: the inverse transform of the pointwise product is the cyclic convolution
  modulo `m`;
* `conv_exact`: it is the cyclic convolution over the integers when `n * (A * B) < m` for
  bounds `A` and `B` of the two sequences;
* `cconv_eq_lconv`: the cyclic convolution is the linear one when no product `a i * b j`
  with `i + j ≥ n` is non-zero, in particular for sequences padded with zeros from the
  indices `la` and `lb` with `la + lb ≤ n + 1` (`cconv_eq_lconv_of_padded`).

Searched before defining: the other experiments of this repository and evidentc have no
transform over residues, no root of unity and no convolution (`experiments/dct-lifting` has
the real cosine transform and integer lifting; `experiments/modular-arithmetic` has the
residues, their programs and the Chinese remainder reconstruction, used here). mathlib has
`IsPrimitiveRoot`, `ZMod` and the discrete Fourier transform on `ZMod n` over the complex
numbers (`ZMod.dft`), and no transform over `ZMod p` with a convolution theorem that this
package could name without depending on mathlib; the definitions here are home-made.

This module depends on Lean core and `ModularArithmetic` only.
-/

namespace NttConvolution

/-! ## Congruences -/

theorem mul_mod_congr_right {m a b : Nat} (c : Nat) (h : a % m = b % m) :
    c * a % m = c * b % m := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

theorem mul_mod_congr_left {m a b : Nat} (c : Nat) (h : a % m = b % m) :
    a * c % m = b * c % m := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

/-- A power modulo `m` is the power of the base reduced modulo `m`. (mathlib: `pow_mod`;
Lean core v4.19.0 has no such lemma.) -/
theorem pow_mod (a b m : Nat) : a ^ b % m = (a % m) ^ b % m := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    exact (Nat.mul_mod_mod _ _ _).symm

/-- With `w^n = 1` modulo `m`, a power of `w` depends on the exponent modulo `n` only. -/
theorem pow_mod_period {m n w : Nat} (h : w ^ n % m = 1) (e : Nat) :
    w ^ e % m = w ^ (e % n) % m := by
  have he : w ^ e = (w ^ n) ^ (e / n) * w ^ (e % n) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  rw [he, Nat.mul_mod, pow_mod, h, Nat.one_pow, ← Nat.mul_mod, Nat.one_mul]

/-- With `w^n = 1` modulo `m`, powers of `w` with exponents congruent modulo `n` are equal. -/
theorem pow_mod_congr {m n w : Nat} (h : w ^ n % m = 1) {e f : Nat} (hef : e % n = f % n) :
    w ^ e % m = w ^ f % m := by
  rw [pow_mod_period h e, pow_mod_period h f, hef]

/-! ## Admissible parameters -/

/-- `w` is a principal `n`-th root of unity modulo `m`, and `ninv` is an inverse of `n`. -/
structure Admissible (m n w ninv : Nat) : Prop where
  root : w ^ n % m = 1
  ortho : ∀ e, e < n → 0 < e → sum n (fun i => w ^ (i * e)) % m = 0
  ninv : n * ninv % m = 1

instance (m n w ninv : Nat) : Decidable (Admissible m n w ninv) :=
  decidable_of_iff
    (w ^ n % m = 1 ∧ (∀ e, e < n → 0 < e → sum n (fun i => w ^ (i * e)) % m = 0) ∧
      n * ninv % m = 1)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem Admissible.n_pos {m n w ninv : Nat} (h : Admissible m n w ninv) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have := h.ninv
    subst h0
    simp at this
  · exact h0

/-- The sum of the powers `w^(i*e)` is `0` for every `e` that `n` does not divide. -/
theorem Admissible.ortho_ne {m n w ninv : Nat} (h : Admissible m n w ninv) {e : Nat}
    (he : e % n ≠ 0) : sum n (fun i => w ^ (i * e)) % m = 0 := by
  rw [← h.ortho (e % n) (Nat.mod_lt e h.n_pos) (by omega)]
  exact sum_mod_congr fun i _ => pow_mod_congr h.root (by rw [Nat.mul_mod_mod])

/-- The sum of the powers `w^(i*e)` is `n` for every `e` that `n` divides. -/
theorem Admissible.ortho_eq {m n w ninv : Nat} (h : Admissible m n w ninv) {e : Nat}
    (he : e % n = 0) : sum n (fun i => w ^ (i * e)) % m = n % m := by
  have hc : sum n (fun i => w ^ (i * e)) % m = sum n (fun _ => 1) % m :=
    sum_mod_congr fun i _ => by
      rw [pow_mod_period h.root, Nat.mul_mod, he, Nat.mul_zero, Nat.zero_mod, Nat.pow_zero]
  rw [hc, sum_const, Nat.mul_one]

/-- The root of admissible parameters has order exactly `n`: `w^n = 1`, and no smaller
positive power of `w` is `1`. -/
theorem Admissible.order {m n w ninv : Nat} (h : Admissible m n w ninv) :
    w ^ n % m = 1 ∧ ∀ e, 0 < e → e < n → w ^ e % m ≠ 1 := by
  refine ⟨h.root, fun e he0 hen he => ?_⟩
  have hc : sum n (fun i => w ^ (i * e)) % m = sum n (fun _ => 1) % m :=
    sum_mod_congr fun i _ => by
      rw [Nat.mul_comm, Nat.pow_mul, pow_mod, he, Nat.one_pow]
  rw [h.ortho e hen he0, sum_const, Nat.mul_one] at hc
  have := h.ninv
  rw [Nat.mul_mod, ← hc, Nat.zero_mul, Nat.zero_mod] at this
  omega

/-! ## The transform -/

/-- The direct transform: `X k = Σ_{j<n} w^(j*k) * x j` modulo `m`. -/
def ntt (m n w : Nat) (x : Nat → Nat) (k : Nat) : Nat := sum n (fun j => w ^ (j * k) * x j) % m

/-- The inverse transform: `ninv` times the transform with the root `winv`, modulo `m`. -/
def intt (m n winv ninv : Nat) (X : Nat → Nat) (k : Nat) : Nat := ninv * ntt m n winv X k % m

/-- The transform is the number of a residue: `ModularArithmetic.reduce` of the integer sum. -/
theorem ntt_val (m n w : Nat) (hm : 0 < m) (x : Nat → Nat) (k : Nat) :
    ntt m n w x k = (ModularArithmetic.reduce m hm (sum n (fun j => w ^ (j * k) * x j))).val := rfl

/-- The transform reads the sequence on the indices below `n`, modulo `m`. -/
theorem ntt_congr {m n w : Nat} {x y : Nat → Nat} (h : ∀ j, j < n → x j % m = y j % m) (k : Nat) :
    ntt m n w x k = ntt m n w y k :=
  sum_mod_congr fun j hj => mul_mod_congr_right _ (h j hj)

theorem intt_congr {m n winv ninv : Nat} {x y : Nat → Nat} (h : ∀ j, j < n → x j % m = y j % m)
    (k : Nat) : intt m n winv ninv x k = intt m n winv ninv y k := by
  rw [intt, intt, ntt_congr h]

theorem ntt_lt {m : Nat} (hm : 0 < m) (n w : Nat) (x : Nat → Nat) (k : Nat) : ntt m n w x k < m :=
  Nat.mod_lt _ hm

/-- The exponent `(n - 1) * k + j` is divisible by `n` exactly when `j = k`, for `j, k < n`. -/
theorem exponent_mod {n j k : Nat} (hj : j < n) (hk : k < n) :
    ((n - 1) * k + j) % n = 0 ↔ j = k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  constructor
  · intro h0
    have h1 : (n' * k + j + k) % (n' + 1) = j := by
      rw [show n' * k + j + k = j + (n' + 1) * k by rw [Nat.succ_mul]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have h2 : (n' * k + j + k) % (n' + 1) = k := by
      rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
    omega
  · rintro rfl
    rw [← Nat.succ_mul]
    exact Nat.mul_mod_right _ _

/-- The inverse transform of the transform is the sequence modulo `m`, on every index below
`n`: for admissible parameters and `winv = w^(n-1)` modulo `m`. -/
theorem intt_ntt {m n w ninv winv : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) (x : Nat → Nat) {k : Nat} (hk : k < n) :
    intt m n winv ninv (ntt m n w x) k = x k % m := by
  -- The double sum, with the powers of `w` collected.
  have h1 : sum n (fun i => winv ^ (i * k) * ntt m n w x i) % m =
      sum n (fun i => sum n (fun j => w ^ (i * ((n - 1) * k + j)) * x j)) % m :=
    sum_mod_congr fun i _ => by
      rw [ntt, Nat.mul_mod_mod, Nat.mul_mod, pow_mod, hwinv, ← pow_mod, ← Nat.mul_mod,
        mul_sum]
      congr 1
      apply sum_congr
      intro j _
      rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm j i]
  -- Exchanged, the inner sum is `n` for `j = k` and `0` otherwise.
  have h2 : sum n (fun i => sum n (fun j => w ^ (i * ((n - 1) * k + j)) * x j)) % m =
      sum n (fun j => if j = k then n * x j else 0) % m := by
    rw [sum_comm]
    apply sum_mod_congr
    intro j hj
    show sum n (fun i => w ^ (i * ((n - 1) * k + j)) * x j) % m = _
    rw [← sum_mul]
    by_cases hjk : j = k
    · rw [if_pos hjk]
      exact mul_mod_congr_left _ (h.ortho_eq ((exponent_mod hj hk).2 hjk))
    · rw [if_neg hjk, Nat.mul_mod, h.ortho_ne (fun h0 => hjk ((exponent_mod hj hk).1 h0)),
        Nat.zero_mul]
  rw [intt, ntt, Nat.mul_mod_mod, Nat.mul_mod, h1, h2, sum_ite_eq hk (fun j => n * x j),
    ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm ninv n, Nat.mul_mod, h.ninv, Nat.one_mul,
    Nat.mod_mod]

/-! ## Convolution -/

/-- The cyclic convolution over the integers: the sum of `a i * b j` over `(i + j) % n = k`. -/
def cconv (n : Nat) (a b : Nat → Nat) (k : Nat) : Nat :=
  sum n (fun i => sum n (fun j => if (i + j) % n = k then a i * b j else 0))

/-- The linear convolution over the integers, of the terms of index below `n`: the sum of
`a i * b j` over `i + j = k`. -/
def lconv (n : Nat) (a b : Nat → Nat) (k : Nat) : Nat :=
  sum n (fun i => sum n (fun j => if i + j = k then a i * b j else 0))

/-- The usual form of the cyclic convolution: the sum of `a i * b ((k - i) mod n)`. -/
theorem cconv_eq {n k : Nat} (hk : k < n) (a b : Nat → Nat) :
    cconv n a b k = sum n (fun i => a i * b ((k + n - i) % n)) := by
  apply sum_congr
  intro i hi
  have hr : (k + n - i) % n < n := Nat.mod_lt _ (by omega)
  rw [← sum_ite_eq hr (fun j => a i * b j)]
  apply sum_congr
  intro j hj
  have hc : (i + j) % n = k ↔ j = (k + n - i) % n := by
    have e1 : (i + j) % n = if i + j < n then i + j else i + j - n := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · exact ModularArithmetic.mod_of_ge_of_lt (by omega) (by omega)
    have e2 : (k + n - i) % n = if k + n - i < n then k + n - i else k + n - i - n := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · exact ModularArithmetic.mod_of_ge_of_lt (by omega) (by omega)
    rw [e1, e2]
    split <;> split <;> omega
  simp only [hc]

/-- A coefficient of the cyclic convolution of sequences bounded by `A` and `B` is at most
`n * (A * B)`. -/
theorem cconv_le {n k A B : Nat} (hk : k < n) {a b : Nat → Nat} (ha : ∀ i, i < n → a i ≤ A)
    (hb : ∀ j, j < n → b j ≤ B) : cconv n a b k ≤ n * (A * B) := by
  rw [cconv_eq hk]
  exact sum_le fun i hi => Nat.mul_le_mul (ha i hi) (hb _ (Nat.mod_lt _ (by omega)))

/-- The convolution theorem: the transform of the cyclic convolution is the pointwise product
of the transforms, modulo `m`. It needs `w^n = 1` modulo `m` only. -/
theorem ntt_cconv {m n w : Nat} (hroot : w ^ n % m = 1) (hn : 0 < n) (a b : Nat → Nat) (k : Nat) :
    ntt m n w (cconv n a b) k = ntt m n w a k * ntt m n w b k % m := by
  -- The sum over `l` of `w^(l*k)` times the terms with `(i + j) % n = l` picks `l = (i + j) % n`.
  have h1 : sum n (fun l => w ^ (l * k) * cconv n a b l) =
      sum n (fun i => sum n (fun j => w ^ ((i + j) % n * k) * (a i * b j))) := by
    have e : ∀ l, w ^ (l * k) * cconv n a b l =
        sum n (fun i => sum n (fun j => if l = (i + j) % n then w ^ (l * k) * (a i * b j) else 0)) := by
      intro l
      rw [cconv, mul_sum]
      apply sum_congr
      intro i _
      rw [mul_sum]
      apply sum_congr
      intro j _
      by_cases hl : (i + j) % n = l
      · rw [if_pos hl, if_pos hl.symm]
      · rw [if_neg hl, if_neg (fun h => hl h.symm), Nat.mul_zero]
    rw [sum_congr (fun l _ => e l), sum_comm]
    apply sum_congr
    intro i _
    rw [sum_comm]
    apply sum_congr
    intro j _
    exact sum_ite_eq (Nat.mod_lt _ hn) (fun l => w ^ (l * k) * (a i * b j))
  -- The product of the two sums, as a double sum.
  have h2 : sum n (fun i => w ^ (i * k) * a i) * sum n (fun j => w ^ (j * k) * b j) =
      sum n (fun i => sum n (fun j => w ^ ((i + j) * k) * (a i * b j))) := by
    rw [sum_mul]
    apply sum_congr
    intro i _
    rw [mul_sum]
    apply sum_congr
    intro j _
    rw [Nat.add_mul, Nat.pow_add, Nat.mul_mul_mul_comm]
  rw [ntt, ntt, ntt, ← Nat.mul_mod, h1, h2]
  exact sum_mod_congr fun i _ => sum_mod_congr fun j _ =>
    mul_mod_congr_left _ (pow_mod_congr hroot (by rw [Nat.mod_mul_mod]))

/-- Convolution through the transform: the inverse transform of the pointwise product of the
transforms is the cyclic convolution modulo `m`, on every index below `n`. -/
theorem intt_mul_ntt {m n w ninv winv : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) (a b : Nat → Nat) {k : Nat} (hk : k < n) :
    intt m n winv ninv (fun i => ntt m n w a i * ntt m n w b i % m) k = cconv n a b k % m := by
  rw [show (fun i => ntt m n w a i * ntt m n w b i % m) = ntt m n w (cconv n a b) from
    funext fun i => (ntt_cconv h.root h.n_pos a b i).symm]
  exact intt_ntt h hwinv _ hk

/-- Exact integer convolution: for sequences bounded by `A` and `B` on the indices below `n`
with `n * (A * B) < m`, convolution through the transform returns the cyclic convolution over
the integers, not only its residue. -/
theorem conv_exact {m n w ninv winv A B : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) {a b : Nat → Nat} (ha : ∀ i, i < n → a i ≤ A)
    (hb : ∀ j, j < n → b j ≤ B) (hAB : n * (A * B) < m) {k : Nat} (hk : k < n) :
    intt m n winv ninv (fun i => ntt m n w a i * ntt m n w b i % m) k = cconv n a b k := by
  rw [intt_mul_ntt h hwinv a b hk]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (cconv_le hk ha hb) hAB)

/-- The cyclic convolution is the linear convolution when every product `a i * b j` with
`i + j ≥ n` is zero: nothing wraps around. -/
theorem cconv_eq_lconv {n : Nat} {a b : Nat → Nat}
    (h : ∀ i j, i < n → j < n → n ≤ i + j → a i * b j = 0) (k : Nat) :
    cconv n a b k = lconv n a b k := by
  apply sum_congr
  intro i hi
  apply sum_congr
  intro j hj
  by_cases hij : i + j < n
  · rw [Nat.mod_eq_of_lt hij]
  · rw [h i j hi hj (by omega)]
    simp

/-- Padding: for sequences that are zero from the indices `la` and `lb` on, with
`la + lb ≤ n + 1`, the cyclic convolution of length `n` is the linear convolution. -/
theorem cconv_eq_lconv_of_padded {n la lb : Nat} {a b : Nat → Nat} (ha : ∀ i, la ≤ i → a i = 0)
    (hb : ∀ j, lb ≤ j → b j = 0) (hl : la + lb ≤ n + 1) (k : Nat) :
    cconv n a b k = lconv n a b k :=
  cconv_eq_lconv (fun i j _ _ hij => by
    by_cases hi : la ≤ i
    · rw [ha i hi, Nat.zero_mul]
    · rw [hb j (by omega), Nat.mul_zero]) k

end NttConvolution
