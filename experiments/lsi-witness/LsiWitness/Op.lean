import NttConvolution.Transform

/-!
# Operators on cyclic sequences of residues, linearity and shift invariance

Sequences are functions `Nat → Nat` read on the indices below the length `n`, as in
`experiments/ntt-convolution`; residues modulo `m` are natural numbers reduced with `%`.

`Op` is a reified operator with one input sequence `x`; `eval n m op x` is its output, whose
values on the indices below `n` are residues (the values at other indices are not used):

* `input`: `x i % m`;
* `shift k a`: the cyclic delay of `a` by `k`, `a ((i + n - k % n) % n)`;
* `scale c a`, `add a b`: `c * a i` and `a i + b i`, modulo `m`;
* `mul a b`, `square a`: the pointwise products `a i * b i` and `a i * a i`, modulo `m`;
* `addConst c a`: `a i + c[i]` modulo `m`, for a list `c` (zero past its end);
* `zshift k a`: the zero-padded delay, `a (i - k)` for `k ≤ i` and `0` below;
* `trunc l a`: `a i` for `i < l` and `0` from `l` on.

`Linear` and `ShiftInvariant` are the two properties, compared on the indices below `n`.
`cv n h x i` is the cyclic convolution in its usual form, the sum of `h j * x ((i + n - j) % n)`
over `j < n`, which is `NttConvolution.cconv n h x i` for `i < n` (`NttConvolution.cconv_eq`).
`cv_linear` and `cv_shiftInvariant`: an operator that is the cyclic convolution with some `h`
modulo `m` on every input is linear and shift invariant. `cv_shift` is the reindexing that a
delay of the impulse response needs (`sum_rotate`).

Searched before defining: the IR of evidentc, `experiments/model-frontend`,
`experiments/transform-composition` and `experiments/modular-arithmetic` have scalar
expressions and programs of words only, with no term for a sequence-valued operator
(PREREGISTRATION.md, section 2). The sums, the convolution and its usual form are those of
`experiments/ntt-convolution`, used here.

This module imports Lean core and `NttConvolution` only; through `NttConvolution` it depends
transitively on `experiments/modular-arithmetic` and evidentc.
-/

namespace LsiWitness

open NttConvolution

/-- A reified operator on one input sequence. -/
inductive Op where
  | input
  | shift (k : Nat) (a : Op)
  | scale (c : Nat) (a : Op)
  | add (a b : Op)
  | mul (a b : Op)
  | addConst (c : List Nat) (a : Op)
  | square (a : Op)
  | zshift (k : Nat) (a : Op)
  | trunc (l : Nat) (a : Op)
  deriving Repr, DecidableEq, Inhabited

/-- The index that the cyclic delay by `s` reads at the index `i`. -/
def cidx (n s i : Nat) : Nat := (i + n - s % n) % n

/-- The cyclic delay of a sequence by `s`. -/
def cshift (n s : Nat) (x : Nat → Nat) : Nat → Nat := fun i => x (cidx n s i)

/-- A list as a sequence, zero past its end. -/
def ofList (l : List Nat) : Nat → Nat := fun i => l.getD i 0

/-- The output of the operator on the input `x`. -/
def eval (n m : Nat) : Op → (Nat → Nat) → Nat → Nat
  | .input, x, i => x i % m
  | .shift k a, x, i => eval n m a x (cidx n k i)
  | .scale c a, x, i => c * eval n m a x i % m
  | .add a b, x, i => (eval n m a x i + eval n m b x i) % m
  | .mul a b, x, i => eval n m a x i * eval n m b x i % m
  | .addConst c a, x, i => (eval n m a x i + c.getD i 0) % m
  | .square a, x, i => eval n m a x i * eval n m a x i % m
  | .zshift k a, x, i => if k ≤ i then eval n m a x (i - k) else 0
  | .trunc l a, x, i => if i < l then eval n m a x i else 0

/-- Additive and homogeneous on the indices below `n`, modulo `m`. -/
def Linear (n m : Nat) (op : Op) : Prop :=
  (∀ (x y : Nat → Nat) (i : Nat), i < n →
    eval n m op (fun j => x j + y j) i = (eval n m op x i + eval n m op y i) % m) ∧
  (∀ (c : Nat) (x : Nat → Nat) (i : Nat), i < n →
    eval n m op (fun j => c * x j) i = c * eval n m op x i % m)

/-- Commutes with every cyclic delay, on the indices below `n`. -/
def ShiftInvariant (n m : Nat) (op : Op) : Prop :=
  ∀ (x : Nat → Nat) (s i : Nat), i < n →
    eval n m op (cshift n s x) i = cshift n s (eval n m op x) i

/-- The cyclic convolution in its usual form. -/
def cv (n : Nat) (h x : Nat → Nat) (i : Nat) : Nat := sum n (fun j => h j * x ((i + n - j) % n))

theorem cconv_eq_cv {n i : Nat} (hi : i < n) (h x : Nat → Nat) : cconv n h x i = cv n h x i :=
  cconv_eq hi h x

/-! ## Indices -/

theorem sub_mod_eq {a b n : Nat} (ha : a < n) (hb : b < n) :
    (a + n - b) % n = if b ≤ a then a - b else a + n - b := by
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · exact Nat.mod_eq_of_lt (by omega)

theorem add_mod_eq {a b n : Nat} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem cidx_lt {n s i : Nat} (hi : i < n) : cidx n s i < n := Nat.mod_lt _ (by omega)

/-- Two cyclic differences commute. -/
theorem idx_comm {n i j t : Nat} (hi : i < n) (hj : j < n) (ht : t < n) :
    ((i + n - j) % n + n - t) % n = ((i + n - t) % n + n - j) % n := by
  have h1 := sub_mod_eq hi hj
  have h2 := sub_mod_eq hi ht
  have h3 := sub_mod_eq (Nat.mod_lt (i + n - j) (by omega)) ht
  have h4 := sub_mod_eq (Nat.mod_lt (i + n - t) (by omega)) hj
  rw [h3, h4]
  split at h1 <;> split at h2 <;> split <;> split <;> omega

/-! ## Sums under a rotation of the index -/

theorem sum_succ_left (n : Nat) (f : Nat → Nat) : sum (n + 1) f = f 0 + sum n (fun j => f (j + 1)) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [show sum (n + 1 + 1) f = sum (n + 1) f + f (n + 1) from rfl, ih,
      show sum (n + 1) (fun j => f (j + 1)) = sum n (fun j => f (j + 1)) + f (n + 1) from rfl]
    omega

theorem sum_rotate1 {n : Nat} (hn : 0 < n) (g : Nat → Nat) :
    sum n (fun j => g ((j + 1) % n)) = sum n g := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [sum_succ_left n' g]
  show sum n' (fun j => g ((j + 1) % (n' + 1))) + g ((n' + 1) % (n' + 1)) = _
  rw [Nat.mod_self, sum_congr (g := fun j => g (j + 1))
    (fun j hj => by rw [Nat.mod_eq_of_lt (by omega)])]
  omega

/-- A sum over the indices below `n` does not change when the index is rotated by `t`. -/
theorem sum_rotate {n : Nat} (hn : 0 < n) (t : Nat) (g : Nat → Nat) :
    sum n (fun j => g ((j + t) % n)) = sum n g := by
  induction t with
  | zero => exact sum_congr (fun j hj => by rw [Nat.add_zero, Nat.mod_eq_of_lt hj])
  | succ t ih =>
    rw [← ih, ← sum_rotate1 hn (fun u => g ((u + t) % n))]
    apply sum_congr
    intro j _
    rw [Nat.mod_add_mod, show j + 1 + t = j + (t + 1) by omega]

/-! ## The convolution -/

theorem cv_congr {n m : Nat} {h h' : Nat → Nat} (hh : ∀ j, j < n → h j % m = h' j % m)
    (x : Nat → Nat) (i : Nat) : cv n h x i % m = cv n h' x i % m :=
  sum_mod_congr fun j hj => by rw [Nat.mul_mod, hh j hj, ← Nat.mul_mod]

theorem cv_add_left (n : Nat) (h h' x : Nat → Nat) (i : Nat) :
    cv n (fun j => h j + h' j) x i = cv n h x i + cv n h' x i := by
  unfold cv
  rw [← sum_add]
  exact sum_congr fun j _ => Nat.add_mul _ _ _

theorem cv_scale_left (n c : Nat) (h x : Nat → Nat) (i : Nat) :
    cv n (fun j => c * h j) x i = c * cv n h x i := by
  unfold cv
  rw [mul_sum]
  exact sum_congr fun j _ => Nat.mul_assoc _ _ _

theorem cv_add_right (n : Nat) (h x y : Nat → Nat) (i : Nat) :
    cv n h (fun j => x j + y j) i = cv n h x i + cv n h y i := by
  unfold cv
  rw [← sum_add]
  exact sum_congr fun j _ => Nat.mul_add _ _ _

theorem cv_scale_right (n c : Nat) (h x : Nat → Nat) (i : Nat) :
    cv n h (fun j => c * x j) i = c * cv n h x i := by
  unfold cv
  rw [mul_sum]
  exact sum_congr fun j _ => Nat.mul_left_comm _ _ _

/-- The convolution with an impulse: `δ_0` gives the input back. -/
theorem cv_delta {n : Nat} {h : Nat → Nat} (hh : ∀ j, j < n → h j = if j = 0 then 1 else 0)
    (x : Nat → Nat) {i : Nat} (hi : i < n) : cv n h x i = x i := by
  unfold cv
  rw [sum_congr (g := fun j => if j = 0 then x ((i + n - j) % n) else 0) (fun j hj => by
    rw [hh j hj]; split <;> simp [*])]
  rw [sum_ite_eq (by omega) (fun j => x ((i + n - j) % n))]
  simp only [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Delaying the impulse response delays the output. -/
theorem cv_shift {n : Nat} (s : Nat) (h x : Nat → Nat) {i : Nat} (hi : i < n) :
    cv n (fun j => h (cidx n s j)) x i = cv n h x (cidx n s i) := by
  have hn : 0 < n := by omega
  have ht : s % n < n := Nat.mod_lt _ hn
  unfold cv cidx
  conv => lhs; rw [← sum_rotate hn (s % n)]
  apply sum_congr
  intro u hu
  have e1 := add_mod_eq hu ht
  have l1 : (u + s % n) % n < n := Nat.mod_lt _ hn
  have e2 := sub_mod_eq l1 ht
  have e3 := sub_mod_eq hi l1
  have e4 := sub_mod_eq hi ht
  have e5 := sub_mod_eq (Nat.mod_lt (i + n - s % n) hn) hu
  have A : ((u + s % n) % n + n - s % n) % n = u := by
    rw [e2]; split at e1 <;> split <;> omega
  have B : (i + n - (u + s % n) % n) % n = ((i + n - s % n) % n + n - u) % n := by
    rw [e3, e5]; split at e1 <;> split at e4 <;> split <;> split <;> omega
  dsimp only
  rw [A, B]

/-- An operator that is the cyclic convolution with `h` modulo `m` is linear. -/
theorem cv_linear {n m : Nat} {op : Op} {h : Nat → Nat}
    (H : ∀ x k, k < n → eval n m op x k = cv n h x k % m) : Linear n m op := by
  constructor
  · intro x y i hi
    rw [H _ _ hi, H _ _ hi, H _ _ hi, cv_add_right, Nat.add_mod]
  · intro c x i hi
    rw [H _ _ hi, H _ _ hi, cv_scale_right, Nat.mul_mod_mod]

/-- An operator that is the cyclic convolution with `h` modulo `m` is shift invariant. -/
theorem cv_shiftInvariant {n m : Nat} {op : Op} {h : Nat → Nat}
    (H : ∀ x k, k < n → eval n m op x k = cv n h x k % m) : ShiftInvariant n m op := by
  intro x s i hi
  have hn : 0 < n := by omega
  unfold cshift
  rw [H _ _ hi, H _ _ (cidx_lt hi)]
  unfold cv cidx
  congr 1
  apply sum_congr
  intro j hj
  dsimp only
  rw [idx_comm hi hj (Nat.mod_lt _ hn)]

end LsiWitness
