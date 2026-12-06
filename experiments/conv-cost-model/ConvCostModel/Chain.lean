import Radix2Fft

/-!
# Chains of convolutions with fixed filters

A request applies `s` fixed filters in turn to a signal. The filters are given as a function
`hs : Nat → Nat → Nat` (the `i`-th filter is `hs i`) and a list of declared lengths: the `i`-th
filter is read below its length and zero from it on (`trunc`). `chainWith st hs i lens x` applies
the step `st` with each truncated filter in turn, starting from the filter `i`.

* `cconv_mod_congr`: the cyclic convolution modulo `m` depends on its arguments modulo `m` only.
* `chainWith_mod`: a step that returns the cyclic convolution modulo `m` on the indices below `n`
  gives, filter after filter, the chain of cyclic convolutions modulo `m`.
* `chain_cconv_lconv`: with enough padding (the signal of length `la`, the filters of lengths
  `l_i ≥ 1`, `la + Σ (l_i - 1) ≤ L ≤ n`), the chain of cyclic convolutions of length `n` is the
  chain of linear convolutions of length `L` on every index. This extends
  `NttConvolution.cconv_eq_lconv_of_padded` (two sequences) to a chain of any length.
* `chainWith_tab`: a chain whose intermediate results are tabulated below `n` has the same values
  below `n`, for steps that read their argument below `n` only (used by the generator).

The convolutions `cconv`, `lconv` and the sums are those of `experiments/ntt-convolution`, and
`lconv_crop` is that of `experiments/radix2-fft`; nothing of them is redefined.
-/

namespace ConvCostModel

open NttConvolution

/-- The sequence `f` read below `l`, zero from `l` on. -/
def trunc (l : Nat) (f : Nat → Nat) : Nat → Nat := fun i => if i < l then f i else 0

theorem trunc_zero {l i : Nat} (f : Nat → Nat) (h : l ≤ i) : trunc l f i = 0 := by
  simp [trunc, Nat.not_lt.2 h]

/-- Apply the step `st` with the truncated filters `trunc l (hs i)`, `trunc l' (hs (i+1))`, … in
turn, starting from `x`. -/
def chainWith (st : (Nat → Nat) → (Nat → Nat) → Nat → Nat) (hs : Nat → Nat → Nat) :
    Nat → List Nat → (Nat → Nat) → Nat → Nat
  | _, [], x => x
  | i, l :: ls, x => chainWith st hs (i + 1) ls (st x (trunc l (hs i)))

/-- The sum of `l - 1` over the declared lengths: how much a linear chain lengthens a signal. -/
def growth : List Nat → Nat
  | [] => 0
  | l :: ls => (l - 1) + growth ls

/-! ## Congruence modulo `m` -/

theorem cconv_mod_congr {m n : Nat} {a a' b b' : Nat → Nat} (ha : ∀ j, j < n → a j % m = a' j % m)
    (hb : ∀ j, j < n → b j % m = b' j % m) (k : Nat) :
    cconv n a b k % m = cconv n a' b' k % m :=
  sum_mod_congr fun i hi => sum_mod_congr fun j hj => by
    split
    · rw [Nat.mul_mod, ha i hi, hb j hj, ← Nat.mul_mod]
    · rfl

/-- A step that returns the cyclic convolution modulo `m` below `n` gives the chain of cyclic
convolutions modulo `m` below `n`, from any two signals equal modulo `m` below `n`. -/
theorem chainWith_mod {m n : Nat} {st : (Nat → Nat) → (Nat → Nat) → Nat → Nat}
    (hst : ∀ y h k, k < n → st y h k = cconv n y h k % m) (hs : Nat → Nat → Nat) :
    ∀ (lens : List Nat) (i : Nat) (x x' : Nat → Nat), (∀ j, j < n → x j % m = x' j % m) →
      ∀ k, k < n → chainWith st hs i lens x k % m =
        chainWith (fun y h => cconv n y h) hs i lens x' k % m
  | [], _, _, _, hx, k, hk => hx k hk
  | l :: ls, i, x, x', hx, k, hk =>
    chainWith_mod hst hs ls (i + 1) _ _ (fun j hj => by
      rw [hst x _ j hj, Nat.mod_mod, cconv_mod_congr hx (fun _ _ => rfl)]) k hk

/-! ## Cyclic and linear chains -/

/-- The linear convolution of length `N` does not change when `N` grows beyond the lengths of
both sequences. -/
theorem lconv_extend {la lb N : Nat} {a b : Nat → Nat} (ha : ∀ i, la ≤ i → a i = 0)
    (hb : ∀ j, lb ≤ j → b j = 0) (hla : la ≤ N) (hlb : lb ≤ N) (k : Nat) :
    ∀ d, lconv (N + d) a b k = lconv N a b k := by
  -- One more index adds an outer term whose `a` is zero and an inner term whose `b` is zero.
  have inner : ∀ (M i d : Nat), N ≤ M →
      sum (M + d) (fun j => if i + j = k then a i * b j else 0) =
        sum M (fun j => if i + j = k then a i * b j else 0) := by
    intro M i d hM
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc]
      simp only [sum]
      rw [ih, hb (M + d) (by omega), Nat.mul_zero, ite_self, Nat.add_zero]
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold lconv at ih ⊢
    calc sum (N + (d + 1)) (fun i => sum (N + (d + 1)) (fun j => if i + j = k then a i * b j else 0))
        = sum (N + d + 1) (fun i => sum N (fun j => if i + j = k then a i * b j else 0)) :=
          sum_congr fun i _ => inner N i (d + 1) (Nat.le_refl _)
      _ = sum (N + d) (fun i => sum N (fun j => if i + j = k then a i * b j else 0)) +
            sum N (fun j => if N + d + j = k then a (N + d) * b j else 0) := rfl
      _ = sum (N + d) (fun i => sum (N + d) (fun j => if i + j = k then a i * b j else 0)) := by
          have h0 : sum N (fun j => if N + d + j = k then a (N + d) * b j else 0) = 0 :=
            Radix2Fft.sum_zero fun j _ => by rw [ha (N + d) (by omega), Nat.zero_mul, ite_self]
          rw [h0, Nat.add_zero]
          exact sum_congr fun i _ => (inner N i d (Nat.le_refl _)).symm
      _ = _ := ih

/-- With enough padding, the chain of cyclic convolutions of length `n` is the chain of linear
convolutions of length `L`, on every index. -/
theorem chain_cconv_lconv {n L : Nat} (hL : L ≤ n) (hs : Nat → Nat → Nat) :
    ∀ (lens : List Nat) (i la : Nat) (x : Nat → Nat), (∀ j, la ≤ j → x j = 0) → 1 ≤ la →
      (∀ l ∈ lens, 1 ≤ l) → la + growth lens ≤ L →
      chainWith (fun y h => cconv n y h) hs i lens x = chainWith (fun y h => lconv L y h) hs i lens x
  | [], _, _, _, _, _, _, _ => rfl
  | l :: ls, i, la, x, hx, hla, hl, hpad => by
    have hl1 : 1 ≤ l := hl l (List.mem_cons_self ..)
    have hg : la + (l - 1) + growth ls ≤ L := by simp only [growth] at hpad; omega
    have hb : ∀ j, l ≤ j → trunc l (hs i) j = 0 := fun j hj => trunc_zero _ hj
    have hstep : (fun k => cconv n x (trunc l (hs i)) k) = lconv L x (trunc l (hs i)) := by
      funext k
      rw [cconv_eq_lconv_of_padded hx hb (by omega),
        show n = L + (n - L) by omega, lconv_extend hx hb (by omega) (by omega) k]
    simp only [chainWith]
    rw [show cconv n x (trunc l (hs i)) = lconv L x (trunc l (hs i)) from hstep]
    exact chain_cconv_lconv hL hs ls (i + 1) (la + l - 1) _
      (fun j hj => Radix2Fft.lconv_crop hx hb (by omega)) (by omega)
      (fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')) (by omega)

/-! ## Tabulation -/

/-- Read an array as a sequence, zero after its end. -/
def tabAt (a : Array Nat) (j : Nat) : Nat := a.getD j 0

/-- The values of `f` below `n` in an array, read back as a sequence (zero from `n` on). Written
as a partial application of `tabAt`, so that compiled code computes the array once. -/
def tab (n : Nat) (f : Nat → Nat) : Nat → Nat := tabAt ((List.range n).map f).toArray

theorem tab_eq {n j : Nat} (f : Nat → Nat) (hj : j < n) : tab n f j = f j := by
  simp [tab, tabAt, Array.getD, hj]

/-- A step reads its argument below `n` only. -/
def ReadsBelow (n : Nat) (st : (Nat → Nat) → (Nat → Nat) → Nat → Nat) : Prop :=
  ∀ y y' h, (∀ j, j < n → y j = y' j) → ∀ k, k < n → st y h k = st y' h k

/-- Tabulating each intermediate result below `n` does not change the chain below `n`. -/
theorem chainWith_tab {n : Nat} {st : (Nat → Nat) → (Nat → Nat) → Nat → Nat}
    (hst : ReadsBelow n st) (hs : Nat → Nat → Nat) :
    ∀ (lens : List Nat) (i : Nat) (x x' : Nat → Nat), (∀ j, j < n → x j = x' j) →
      ∀ k, k < n → chainWith (fun y h => tab n (st y h)) hs i lens x k = chainWith st hs i lens x' k
  | [], _, _, _, hx, k, hk => hx k hk
  | l :: ls, i, x, x', hx, k, hk =>
    chainWith_tab hst hs ls (i + 1) _ _ (fun j hj => by
      simp only []
      rw [tab_eq _ hj]; exact hst x x' _ hx j hj) k hk

theorem cconv_reads (n : Nat) : ReadsBelow n (fun y h => cconv n y h) := fun y y' h hy k _ =>
  sum_congr fun i hi => by rw [hy i hi]

theorem lconv_reads (n : Nat) : ReadsBelow n (fun y h => lconv n y h) := fun y y' h hy k _ =>
  sum_congr fun i hi => by rw [hy i hi]

end ConvCostModel
