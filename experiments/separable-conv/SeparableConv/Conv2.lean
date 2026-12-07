import SeparableConv.Certificate

/-!
# The two-dimensional convolutions and the separable forms (H2)

Over `Int`, with `isum n f = f 0 + … + f (n - 1)` and its lemmas (written here because the
`sum` of `experiments/ntt-convolution` and its lemmas are over `Nat`; the names follow it and
mathlib's `Finset.sum` lemmas):

* `cconv`, `lconv`, `trunc`: the one-dimensional cyclic and linear convolutions and the
  truncation, of the same form as `cconv` and `lconv` of ntt-convolution and `trunc` of
  conv-cost-model, over `Int`;
* `cconv2`, `lconv2`: the direct two-dimensional convolutions, cyclic on both axes and full
  linear (zero-padded) on both axes;
* `sepC`, `sepL`: the separable forms, rows first (`v` along the second index), then columns
  (`u` along the first index).

`sepC_eq` and `sepL_eq` prove the separable form equal to the direct one with the kernel
`outer u v`, for every size, image and index in range (the cyclic one for `k1 ≤ n1`,
`k2 ≤ n2`); `accepted_sepC` and `accepted_sepL` compose them with the checker (H1).
`cconv2_eq` and `lconv2_eq` give the usual forms, a sum over the kernel's indices.
-/

namespace SeparableConv

/-! ## Sums of integers -/

/-- `f 0 + f 1 + … + f (n - 1)`. -/
def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => isum n f + f n

theorem isum_congr {n : Nat} {f g : Nat → Int} (h : ∀ j, j < n → f j = g j) :
    isum n f = isum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [isum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem isum_add (n : Nat) (f g : Nat → Int) :
    isum n (fun j => f j + g j) = isum n f + isum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [isum, ih]; omega

theorem isum_zero (n : Nat) : isum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [isum, ih]

theorem mul_isum (c : Int) (n : Nat) (f : Nat → Int) : c * isum n f = isum n (fun j => c * f j) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp only [isum, Int.mul_add, ih]

theorem isum_mul (n : Nat) (f : Nat → Int) (c : Int) : isum n f * c = isum n (fun j => f j * c) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp only [isum, Int.add_mul, ih]

/-- Two sums can be exchanged. -/
theorem isum_comm (n k : Nat) (f : Nat → Nat → Int) :
    isum n (fun i => isum k (fun j => f i j)) = isum k (fun j => isum n (fun i => f i j)) := by
  induction n with
  | zero => simp [isum, isum_zero]
  | succ n ih =>
    simp only [isum]
    rw [ih]
    exact (isum_add k (fun j => isum n (fun i => f i j)) (fun j => f n j)).symm

/-- A sum whose terms are zero except the one of index `k` is that term. -/
theorem isum_ite_eq {n k : Nat} (hk : k < n) (f : Nat → Int) :
    isum n (fun j => if j = k then f j else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [isum]
    by_cases h : n = k
    · subst h
      rw [if_pos rfl, isum_congr (g := fun _ => 0) (fun j hj => if_neg (by omega)), isum_zero]
      omega
    · rw [if_neg h, ih (by omega)]
      omega

/-- The terms from `k` on are zero, so the sum stops at `k`. -/
theorem isum_stop {n k : Nat} {f : Nat → Int} (h : ∀ p, (n ≤ p ∨ k ≤ p) → f p = 0) :
    isum n f = isum k f := by
  have up : ∀ m l, l ≤ m → (∀ p, l ≤ p → f p = 0) → isum m f = isum l f := by
    intro m l hl hz
    induction m with
    | zero => rw [Nat.le_zero.1 hl]
    | succ m ih =>
      by_cases e : l = m + 1
      · rw [e]
      · rw [isum, ih (by omega), hz m (by omega), Int.add_zero]
  rcases Nat.le_total k n with hkn | hnk
  · exact up n k hkn fun p hp => h p (.inr hp)
  · exact (up k n hnk fun p hp => h p (.inl hp)).symm

/-- The term of the one index that satisfies the condition. -/
theorem isum_pick {n r : Nat} (hr : r < n) {c : Nat → Prop} [DecidablePred c]
    (hc : ∀ i, i < n → (c i ↔ i = r)) (f : Nat → Int) :
    isum n (fun i => if c i then f i else 0) = f r := by
  rw [isum_congr (g := fun i => if i = r then f i else 0) (fun i hi => by simp only [hc i hi]),
    isum_ite_eq hr]

theorem isum_none {n : Nat} {c : Nat → Prop} [DecidablePred c] (hc : ∀ i, i < n → ¬ c i)
    (f : Nat → Int) : isum n (fun i => if c i then f i else 0) = 0 := by
  rw [isum_congr (g := fun _ => 0) (fun i hi => if_neg (hc i hi)), isum_zero]

theorem mod_lt_two {m n : Nat} (h : m < n + n) : m % n = if m < n then m else m - n := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The cyclic index: `(i + p) % n = a` has the one solution `i = (a + n - p) % n` below `n`. -/
theorem isum_mod {n p a : Nat} (hp : p < n) (ha : a < n) (f : Nat → Int) :
    isum n (fun i => if (i + p) % n = a then f i else 0) = f ((a + n - p) % n) :=
  isum_pick (Nat.mod_lt _ (by omega)) (fun i hi => by
    rw [mod_lt_two (by omega : i + p < n + n), mod_lt_two (by omega : a + n - p < n + n)]
    split <;> split <;> omega) f

/-- The linear index: `i + p = a` has the solution `a - p` when `p ≤ a` and `a - p < n`. -/
theorem isum_add_eq {n p a : Nat} (f : Nat → Int) :
    isum n (fun i => if i + p = a then f i else 0) = if p ≤ a ∧ a - p < n then f (a - p) else 0 := by
  split
  · exact isum_pick (by omega) (fun i _ => ⟨fun _ => by omega, fun _ => by omega⟩) f
  · exact isum_none (fun i hi => by omega) f

/-- Four sums: the two outer ones exchanged with the two inner ones. -/
theorem isum4_swap (n1 n2 k1 k2 : Nat) (F : Nat → Nat → Nat → Nat → Int) :
    isum n1 (fun i => isum n2 (fun j => isum k1 (fun p => isum k2 (fun q => F i j p q)))) =
      isum k1 (fun p => isum k2 (fun q => isum n1 (fun i => isum n2 (fun j => F i j p q)))) := by
  rw [isum_congr fun i _ => isum_comm n2 k1 _, isum_comm n1 k1]
  refine isum_congr fun p _ => ?_
  rw [isum_congr fun i _ => isum_comm n2 k2 _, isum_comm n1 k2]

/-- A condition on the outer index of two sums. -/
theorem isum2_and (n1 n2 : Nat) (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (g : Nat → Nat → Int) :
    isum n1 (fun i => isum n2 (fun j => if P i ∧ Q j then g i j else 0)) =
      isum n1 (fun i => if P i then isum n2 (fun j => if Q j then g i j else 0) else 0) :=
  isum_congr fun i _ => by by_cases h : P i <;> simp [h, isum_zero]

/-! ## The convolutions -/

/-- The sequence `f` read below `l`, zero from `l` on. -/
def trunc (l : Nat) (f : Nat → Int) : Nat → Int := fun i => if i < l then f i else 0

/-- The cyclic convolution: the sum of `a i * b j` over `i, j < n` with `(i + j) % n = k`. -/
def cconv (n : Nat) (a b : Nat → Int) (k : Nat) : Int :=
  isum n (fun i => isum n (fun j => if (i + j) % n = k then a i * b j else 0))

/-- The linear convolution of the terms below `n`: the same with `i + j = k`. -/
def lconv (n : Nat) (a b : Nat → Int) (k : Nat) : Int :=
  isum n (fun i => isum n (fun j => if i + j = k then a i * b j else 0))

/-- The direct two-dimensional cyclic convolution of the image `x` (`n1 × n2`) by the kernel `K`
(`k1 × k2`): the sum of `x i j * K p q` over `i < n1`, `j < n2`, `p < k1`, `q < k2` with
`(i + p) % n1 = a` and `(j + q) % n2 = b`. -/
def cconv2 (n1 n2 k1 k2 : Nat) (x K : Nat → Nat → Int) (a b : Nat) : Int :=
  isum n1 fun i => isum n2 fun j => isum k1 fun p => isum k2 fun q =>
    if (i + p) % n1 = a ∧ (j + q) % n2 = b then x i j * K p q else 0

/-- The direct two-dimensional full linear convolution: the same with `i + p = a` and
`j + q = b`; the result has `(n1 + k1 - 1) × (n2 + k2 - 1)` entries. -/
def lconv2 (n1 n2 k1 k2 : Nat) (x K : Nat → Nat → Int) (a b : Nat) : Int :=
  isum n1 fun i => isum n2 fun j => isum k1 fun p => isum k2 fun q =>
    if i + p = a ∧ j + q = b then x i j * K p q else 0

/-- The separable cyclic form: each row `i < n1` convolved with `v`, then each column with `u`. -/
def sepC (n1 n2 k1 k2 : Nat) (u v : Nat → Int) (x : Nat → Nat → Int) (a b : Nat) : Int :=
  cconv n1 (fun i => cconv n2 (x i) (trunc k2 v) b) (trunc k1 u) a

/-- The separable full linear form. -/
def sepL (n1 n2 k1 k2 : Nat) (u v : Nat → Int) (x : Nat → Nat → Int) (a b : Nat) : Int :=
  lconv (n1 + k1 - 1) (trunc n1 (fun i => lconv (n2 + k2 - 1) (trunc n2 (x i)) (trunc k2 v) b))
    (trunc k1 u) a

/-! ## Usual forms: sums over the kernel's indices -/

theorem cconv_eq {n k : Nat} (hk : k < n) (a h : Nat → Int) :
    cconv n a h k = isum n (fun p => a ((k + n - p) % n) * h p) := by
  rw [cconv, isum_comm]
  exact isum_congr fun p hp => isum_mod hp hk (fun i => a i * h p)

theorem lconv_eq {n k : Nat} (hk : k < n) (a h : Nat → Int) :
    lconv n a h k = isum n (fun p => if p ≤ k then a (k - p) * h p else 0) := by
  rw [lconv, isum_comm]
  refine isum_congr fun p _ => ?_
  rw [isum_add_eq (fun i => a i * h p)]
  by_cases hp : p ≤ k <;> simp [hp] <;> omega

theorem cconv2_eq {n1 n2 k1 k2 a b : Nat} (ha : a < n1) (hb : b < n2) (h1 : k1 ≤ n1) (h2 : k2 ≤ n2)
    (x K : Nat → Nat → Int) :
    cconv2 n1 n2 k1 k2 x K a b =
      isum k1 (fun p => isum k2 (fun q => x ((a + n1 - p) % n1) ((b + n2 - q) % n2) * K p q)) := by
  rw [cconv2, isum4_swap]
  refine isum_congr fun p hp => isum_congr fun q hq => ?_
  rw [isum2_and, isum_congr fun i _ => by rw [isum_mod (by omega) hb (fun j => x i j * K p q)]]
  exact isum_mod (by omega) ha (fun i => x i ((b + n2 - q) % n2) * K p q)

theorem lconv2_eq (n1 n2 k1 k2 a b : Nat) (x K : Nat → Nat → Int) :
    lconv2 n1 n2 k1 k2 x K a b = isum k1 (fun p => isum k2 (fun q =>
      if p ≤ a ∧ a - p < n1 then
        (if q ≤ b ∧ b - q < n2 then x (a - p) (b - q) * K p q else 0) else 0)) := by
  rw [lconv2, isum4_swap]
  refine isum_congr fun p _ => isum_congr fun q _ => ?_
  rw [isum2_and, isum_congr fun i _ => by rw [isum_add_eq (fun j => x i j * K p q)]]
  exact isum_add_eq (fun i => if q ≤ b ∧ b - q < n2 then x i (b - q) * K p q else 0)

/-- The convolutions read the kernel below `k1 × k2` only. -/
theorem cconv2_congr {n1 n2 k1 k2 : Nat} {x K K' : Nat → Nat → Int}
    (h : ∀ p, p < k1 → ∀ q, q < k2 → K p q = K' p q) (a b : Nat) :
    cconv2 n1 n2 k1 k2 x K a b = cconv2 n1 n2 k1 k2 x K' a b :=
  isum_congr fun _ _ => isum_congr fun _ _ => isum_congr fun p hp => isum_congr fun q hq => by
    rw [h p hp q hq]

theorem lconv2_congr {n1 n2 k1 k2 : Nat} {x K K' : Nat → Nat → Int}
    (h : ∀ p, p < k1 → ∀ q, q < k2 → K p q = K' p q) (a b : Nat) :
    lconv2 n1 n2 k1 k2 x K a b = lconv2 n1 n2 k1 k2 x K' a b :=
  isum_congr fun _ _ => isum_congr fun _ _ => isum_congr fun p hp => isum_congr fun q hq => by
    rw [h p hp q hq]

/-! ## Separable equals direct -/

theorem isum_trunc {n k : Nat} (hk : k ≤ n) (g u : Nat → Int) :
    isum n (fun p => g p * trunc k u p) = isum k (fun p => g p * u p) := by
  rw [isum_stop (k := k) fun p hp => by simp [trunc, show ¬ p < k by omega]]
  exact isum_congr fun p hp => by simp [trunc, hp]

/-- The separable cyclic form equals the direct one with the kernel `u ⊗ v`, for every image and
index in range, when the kernel is no larger than the image. -/
theorem sepC_eq {n1 n2 k1 k2 a b : Nat} (ha : a < n1) (hb : b < n2) (h1 : k1 ≤ n1) (h2 : k2 ≤ n2)
    (u v : Nat → Int) (x : Nat → Nat → Int) :
    sepC n1 n2 k1 k2 u v x a b = cconv2 n1 n2 k1 k2 x (outer u v) a b := by
  rw [sepC, cconv_eq ha, isum_trunc h1, cconv2_eq ha hb h1 h2]
  refine isum_congr fun p _ => ?_
  rw [cconv_eq hb, isum_trunc h2, isum_mul]
  exact isum_congr fun q _ => by simp only [outer, Int.mul_assoc, Int.mul_comm (v q)]

/-- The separable full linear form equals the direct one with the kernel `u ⊗ v`, for every
size, image and index of the result. -/
theorem sepL_eq {n1 n2 k1 k2 a b : Nat} (ha : a < n1 + k1 - 1) (hb : b < n2 + k2 - 1)
    (u v : Nat → Int) (x : Nat → Nat → Int) :
    sepL n1 n2 k1 k2 u v x a b = lconv2 n1 n2 k1 k2 x (outer u v) a b := by
  rw [sepL, lconv_eq ha, lconv2_eq, isum_stop (k := k1) fun p hp => by
    by_cases h : p ≤ a
    · simp [trunc, h, show ¬ p < k1 by omega]
    · simp [h]]
  refine isum_congr fun p hp => ?_
  by_cases c1 : p ≤ a ∧ a - p < n1
  · simp only [c1.1, c1.2, and_self, if_true, trunc, hp]
    rw [lconv_eq hb, isum_stop (k := k2) (fun q hq => by
      by_cases h : q ≤ b
      · simp [trunc, h, show ¬ q < k2 by omega]
      · simp [h]), isum_mul]
    refine isum_congr fun q hq => ?_
    by_cases c2 : q ≤ b ∧ b - q < n2
    · simp [c2.1, c2.2, hq, trunc, outer, Int.mul_assoc, Int.mul_comm (v q)]
    · rcases (by omega : ¬ q ≤ b ∨ ¬ b - q < n2) with h | h <;> simp [h, c2, trunc]
  · rw [isum_congr (g := fun _ => 0) (fun q _ => if_neg c1), isum_zero]
    rcases (by omega : ¬ p ≤ a ∨ ¬ a - p < n1) with h | h <;> simp [h, trunc]

/-- For every kernel `K` that the checker accepts with `(u, v)`, the separable cyclic form
equals the direct convolution by `K`. -/
theorem accepted_sepC {n1 n2 k1 k2 a b : Nat} {K : Nat → Nat → Int} {u v : Nat → Int}
    (hc : check k1 k2 K u v = true) (ha : a < n1) (hb : b < n2) (h1 : k1 ≤ n1) (h2 : k2 ≤ n2)
    (x : Nat → Nat → Int) : sepC n1 n2 k1 k2 u v x a b = cconv2 n1 n2 k1 k2 x K a b :=
  (sepC_eq ha hb h1 h2 u v x).trans
    (cconv2_congr (fun p hp q hq => ((check_iff k1 k2 K u v).1 hc p hp q hq).symm) a b)

theorem accepted_sepL {n1 n2 k1 k2 a b : Nat} {K : Nat → Nat → Int} {u v : Nat → Int}
    (hc : check k1 k2 K u v = true) (ha : a < n1 + k1 - 1) (hb : b < n2 + k2 - 1)
    (x : Nat → Nat → Int) : sepL n1 n2 k1 k2 u v x a b = lconv2 n1 n2 k1 k2 x K a b :=
  (sepL_eq ha hb u v x).trans
    (lconv2_congr (fun p hp q hq => ((check_iff k1 k2 K u v).1 hc p hp q hq).symm) a b)

end SeparableConv
