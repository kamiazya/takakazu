import IntegerSqrt.Model

/-!
# A windowed variance and a clamped gain, on natural numbers

The model of the composite kernel. A window is `N` samples `f 0, ..., f (N - 1)`; with
`S = Σ f j` and `Q = Σ (f j)²`:

* `varNum f N = N · Q - S²` is `N²` times the population variance `V = Q / N - (S / N)²`. The
  subtraction never truncates: `S² ≤ N · Q` (`sum_sq_le`, the Cauchy–Schwarz inequality).
* `variance f N = ⌊V⌋ = varNum f N / N²` (`variance_spec`).
* `gainRoot k d g v = isqrt (g² · (v + k) / (k · d²))` is **exactly** `⌊g · √((v + k) / k) / d⌋`:
  it is the `r` with `r² · (k · d²) ≤ g² · (v + k) < (r + 1)² · (k · d²)` (`gainRoot_spec`), which
  is `r ≤ g · √((v + k) / k) / d < r + 1` with the square root and the denominators multiplied
  out. The inner division loses nothing because `⌊√x⌋ = ⌊√⌊x⌋⌋`.
* `gain c k d g v = min c (gainRoot k d g v)` is the clamped gain, monotone in `v`
  (`gain_mono`) and in `g` (`gain_mono_gain`).

The kernel applies `gain` to the integer variance `v = ⌊V⌋`. Against the exact rational variance
`V` the result is bracketed (`gain_brackets`): if `R = ⌊g · √((V + k) / k) / d⌋`, stated as
`R² · (k · d² · N²) ≤ g² · (N² · V + k · N²) < (R + 1)² · (k · d² · N²)`, then
`gain c k d g v ≤ min c R ≤ gain c k d g (v + 1)`. The two can differ: flooring the variance
first is a choice of the kernel, and the model says which quantity is computed.

`window_range` is the range of the instance (`N = 49` samples of at most `255`, `k = 29`,
`d = 16`, a gain `g ≤ 256`): every intermediate value of the kernel is below `2^32`.

Everything here is about `Nat`; no real number occurs.
-/

namespace IntegerSqrt

/-- `f 0 + f 1 + ... + f (n - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k

/-- The square of each sample. -/
def sq (f : Nat → Nat) : Nat → Nat := fun j => f j * f j

/-- A sum of terms that are each at most `b`. -/
theorem sumTo_le (f : Nat → Nat) (b : Nat) : ∀ n, (∀ j, j < n → f j ≤ b) → sumTo f n ≤ n * b
  | 0, _ => by simp [sumTo]
  | n + 1, h => by
    have ih := sumTo_le f b n (fun j hj => h j (by omega))
    have hn := h n (by omega)
    rw [sumTo, Nat.succ_mul]
    omega

/-- `a < (a / b + 1) · b`. -/
theorem lt_div_succ_mul (a : Nat) {b : Nat} (hb : 0 < b) : a < (a / b + 1) * b :=
  (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self _)

/-- Division by a fixed divisor is monotone. -/
theorem div_mono {a b : Nat} (h : a ≤ b) (c : Nat) : a / c ≤ b / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · exact (Nat.le_div_iff_mul_le hc).2 (Nat.le_trans (Nat.div_mul_le_self a c) h)

theorem two_mul_le_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d a]
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d b]
    omega

theorem cross_le (f : Nat → Nat) (x : Nat) :
    ∀ n, 2 * (sumTo f n * x) ≤ sumTo (sq f) n + n * (x * x)
  | 0 => by simp [sumTo]
  | n + 1 => by
    have ih := cross_le f x n
    have h := two_mul_le_sq (f n) x
    simp only [sumTo, sq, Nat.add_mul, Nat.succ_mul] at ih ⊢
    omega

/-- The Cauchy–Schwarz inequality for a sum of `n` terms: `(Σ f j)² ≤ n · Σ (f j)²`. -/
theorem sum_sq_le (f : Nat → Nat) : ∀ n, sumTo f n * sumTo f n ≤ n * sumTo (sq f) n
  | 0 => by simp [sumTo]
  | n + 1 => by
    have ih := sum_sq_le f n
    have h := cross_le f (f n) n
    simp only [sumTo, sq, Nat.add_mul, Nat.mul_add, Nat.succ_mul,
      Nat.mul_comm (f n) (sumTo f n)] at ih h ⊢
    omega

/-- `N · Σ (f j)² - (Σ f j)²`: the population variance times `N²`. -/
def varNum (f : Nat → Nat) (N : Nat) : Nat := N * sumTo (sq f) N - sumTo f N * sumTo f N

/-- The subtraction of `varNum` is exact. -/
theorem varNum_add (f : Nat → Nat) (N : Nat) :
    varNum f N + sumTo f N * sumTo f N = N * sumTo (sq f) N := by
  have := sum_sq_le f N
  unfold varNum
  omega

/-- The population variance, rounded down. -/
def variance (f : Nat → Nat) (N : Nat) : Nat := varNum f N / (N * N)

/-- `variance f N = ⌊V⌋` for the exact variance `V = varNum f N / N²`. -/
theorem variance_spec (f : Nat → Nat) (N : Nat) (hN : 0 < N) :
    variance f N * (N * N) ≤ varNum f N ∧ varNum f N < (variance f N + 1) * (N * N) := by
  have hp : 0 < N * N := Nat.mul_pos hN hN
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  exact lt_div_succ_mul _ hp

/-- `⌊g · √((v + k) / k) / d⌋`, computed as `isqrt (g² · (v + k) / (k · d²))`. -/
def gainRoot (k d g v : Nat) : Nat := isqrt (g * g * (v + k) / (k * d * d))

/-- `gainRoot k d g v` is the `r` with `r ≤ g · √((v + k) / k) / d < r + 1`, written without the
square root: `r² · (k · d²) ≤ g² · (v + k) < (r + 1)² · (k · d²)`. -/
theorem gainRoot_spec (k d g v : Nat) (hk : 0 < k) (hd : 0 < d) :
    gainRoot k d g v * gainRoot k d g v * (k * d * d) ≤ g * g * (v + k) ∧
      g * g * (v + k) < (gainRoot k d g v + 1) * (gainRoot k d g v + 1) * (k * d * d) := by
  have hD : 0 < k * d * d := Nat.mul_pos (Nat.mul_pos hk hd) hd
  unfold gainRoot
  generalize g * g * (v + k) = X
  generalize k * d * d = D at hD
  obtain ⟨s1, s2⟩ := isqrt_spec (X / D)
  generalize isqrt (X / D) = r at s1 s2
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_right D s1) (Nat.div_mul_le_self X D)
  · have h2 : (X / D + 1) * D ≤ (r + 1) * (r + 1) * D := Nat.mul_le_mul_right D s2
    exact Nat.lt_of_lt_of_le (lt_div_succ_mul X hD) h2

/-- The specification determines the value: an `r` with
`r² · (k · d²) ≤ g² · (v + k) < (r + 1)² · (k · d²)` is `gainRoot k d g v`. -/
theorem gainRoot_unique (k d g v r : Nat) (hk : 0 < k) (hd : 0 < d)
    (h1 : r * r * (k * d * d) ≤ g * g * (v + k))
    (h2 : g * g * (v + k) < (r + 1) * (r + 1) * (k * d * d)) : r = gainRoot k d g v := by
  have hD : 0 < k * d * d := Nat.mul_pos (Nat.mul_pos hk hd) hd
  unfold gainRoot
  generalize g * g * (v + k) = X at h1 h2
  generalize k * d * d = D at hD h1 h2
  apply isqrt_unique
  · exact (Nat.le_div_iff_mul_le hD).2 h1
  · exact (Nat.div_lt_iff_lt_mul hD).2 h2

/-- The clamped gain `min(c, ⌊g · √((v + k) / k) / d⌋)`. -/
def gain (c k d g v : Nat) : Nat := min c (gainRoot k d g v)

theorem gain_le (c k d g v : Nat) : gain c k d g v ≤ c := Nat.min_le_left _ _

/-- The gain is monotone in the variance. -/
theorem gain_mono (c k d g : Nat) {v v' : Nat} (h : v ≤ v') : gain c k d g v ≤ gain c k d g v' := by
  have h1 : g * g * (v + k) ≤ g * g * (v' + k) := Nat.mul_le_mul_left _ (by omega)
  have h2 : gainRoot k d g v ≤ gainRoot k d g v' := isqrt_mono (div_mono h1 _)
  unfold gain
  omega

/-- The gain is monotone in the factor `g`. -/
theorem gain_mono_gain (c k d v : Nat) {g g' : Nat} (h : g ≤ g') :
    gain c k d g v ≤ gain c k d g' v := by
  have h1 : g * g * (v + k) ≤ g' * g' * (v + k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)
  have h2 : gainRoot k d g v ≤ gainRoot k d g' v := isqrt_mono (div_mono h1 _)
  unfold gain
  omega

/-- Against the exact variance `V = M / NN` (`M = N² · V`, `NN = N²`): with `v = ⌊V⌋` and
`R = ⌊g · √((V + k) / k) / d⌋`, stated as
`R² · (k · d² · NN) ≤ g² · (M + k · NN) < (R + 1)² · (k · d² · NN)`, the gain of the rounded
variance is at most the gain of the exact one, which is at most the gain of `v + 1`. -/
theorem gain_brackets (c k d g M NN R : Nat) (hk : 0 < k) (hd : 0 < d) (hN : 0 < NN)
    (hR1 : R * R * (k * d * d * NN) ≤ g * g * (M + k * NN))
    (hR2 : g * g * (M + k * NN) < (R + 1) * (R + 1) * (k * d * d * NN)) :
    gain c k d g (M / NN) ≤ min c R ∧ min c R ≤ gain c k d g (M / NN + 1) := by
  have hv1 : M / NN * NN ≤ M := Nat.div_mul_le_self M NN
  have hv2 : M < (M / NN + 1) * NN := lt_div_succ_mul M hN
  generalize M / NN = v at hv1 hv2
  unfold gain
  obtain ⟨a1, -⟩ := gainRoot_spec k d g v hk hd
  obtain ⟨-, b2⟩ := gainRoot_spec k d g (v + 1) hk hd
  generalize gainRoot k d g v = r at a1 ⊢
  generalize gainRoot k d g (v + 1) = r' at b2 ⊢
  generalize k * d * d = D at hR1 hR2 a1 b2
  have lo : r ≤ R := by
    apply Nat.le_of_not_lt
    intro hc
    have hc' : R + 1 ≤ r := hc
    have h3 : (R + 1) * (R + 1) * D * NN ≤ g * g * (v + k) * NN :=
      Nat.mul_le_mul_right NN (Nat.le_trans (Nat.mul_le_mul_right D (Nat.mul_le_mul hc' hc')) a1)
    have h4 : (v + k) * NN ≤ M + k * NN := by rw [Nat.add_mul]; omega
    have h5 : g * g * ((v + k) * NN) ≤ g * g * (M + k * NN) := Nat.mul_le_mul_left _ h4
    rw [Nat.mul_assoc ((R + 1) * (R + 1)), Nat.mul_assoc (g * g)] at h3
    omega
  have hi : R ≤ r' := by
    apply Nat.le_of_not_lt
    intro hc
    have hc' : r' + 1 ≤ R := hc
    have h3 : g * g * (v + 1 + k) * NN < (r' + 1) * (r' + 1) * D * NN :=
      Nat.mul_lt_mul_of_pos_right b2 hN
    have h4 : (r' + 1) * (r' + 1) * D * NN ≤ R * R * D * NN :=
      Nat.mul_le_mul_right NN (Nat.mul_le_mul_right D (Nat.mul_le_mul hc' hc'))
    have h5 : M + k * NN ≤ (v + 1 + k) * NN := by rw [Nat.add_mul (v + 1)]; omega
    have h6 : g * g * (M + k * NN) ≤ g * g * ((v + 1 + k) * NN) := Nat.mul_le_mul_left _ h5
    rw [Nat.mul_assoc (g * g)] at h3
    rw [Nat.mul_assoc (R * R)] at h4
    omega
  omega

/-! ## The instance: a 7×7 window of bytes -/

/-- The gain of a window of 49 samples: `min(8, ⌊g · √((v + 29) / 29) / 16⌋)` with
`v = variance f 49`. -/
def windowGain (f : Nat → Nat) (g : Nat) : Nat := gain 8 29 16 g (variance f 49)

/-- The range of the instance: for 49 samples of at most `255` and `g ≤ 256`, the sum is at most
`12495`, the sum of squares at most `3186225`, `49 · Q` and the argument of the square root
are below `2^32`, and the subtraction `49 · Q - S²` does not truncate. -/
theorem window_range (f : Nat → Nat) (g : Nat) (hf : ∀ j, j < 49 → f j ≤ 255) (hg : g ≤ 256) :
    sumTo f 49 ≤ 12495 ∧ sumTo (sq f) 49 ≤ 3186225 ∧ 49 * sumTo (sq f) 49 < 2 ^ 32 ∧
      sumTo f 49 * sumTo f 49 ≤ 49 * sumTo (sq f) 49 ∧ variance f 49 ≤ 65025 ∧
      g * g * (variance f 49 + 29) < 2 ^ 32 := by
  have hS := sumTo_le f 255 49 hf
  have hQ := sumTo_le (sq f) 65025 49 (fun j hj => Nat.mul_le_mul (hf j hj) (hf j hj))
  have hcs := sum_sq_le f 49
  have hv : variance f 49 ≤ 65025 := by
    unfold variance varNum
    omega
  have hgg : g * g * (variance f 49 + 29) ≤ 256 * 256 * (65025 + 29) :=
    Nat.mul_le_mul (Nat.mul_le_mul hg hg) (by omega)
  exact ⟨by omega, by omega, by omega, hcs, hv, Nat.lt_of_le_of_lt hgg (by decide)⟩

end IntegerSqrt
