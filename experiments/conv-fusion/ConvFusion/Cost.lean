import ConvFusion.Fusion

/-!
# Static counts of the staged and fused realizations

A count of the plans as written, not of executed or generated code, and not a time. A direct
(quadratic) transform of length `n` is one forward or one inverse transform and costs `n * n`
products (`Count.products`); a pointwise product of two spectra costs `n` products; a direct
convolution of length `n` costs `n * n` products. `s` filters are applied to each of `k`
signals.

| Plan | Per filter, once | Per signal |
|---|---|---|
| `stagedRecomputed` | nothing | each filter: 2 forward (signal, filter), `n` products, 1 inverse |
| `stagedPre` | 1 forward (its spectrum) | each filter: 1 forward, `n` products, 1 inverse |
| `fusedPre` | 1 forward, and `n` products for each filter after the first (`spec12`) | 1 forward, `n` products, 1 inverse |
| `directStaged` | nothing | each filter: a direct convolution |
| `directCombined` | a direct convolution for each filter after the first (`cconv_assoc`) | one direct convolution |

The closed forms are proven for every `n, s, k`; `fused_le_stagedPre` and
`fused_transforms_eq_iff` compare fused and staged; `directCombined_lt_fused` shows that, with
direct transforms, the fused plan always costs more products than direct convolution with the
filters combined first.

This module depends on Lean core only.
-/

namespace ConvFusion

/-- Forward transforms, inverse transforms, pointwise products of spectra, products of
direct convolutions. -/
@[ext] structure Count where
  fwd : Nat
  inv : Nat
  pw : Nat
  direct : Nat
  deriving DecidableEq, Repr

instance : Add Count :=
  ⟨fun a b => ⟨a.fwd + b.fwd, a.inv + b.inv, a.pw + b.pw, a.direct + b.direct⟩⟩
instance : Zero Count := ⟨⟨0, 0, 0, 0⟩⟩

theorem Count.add_def (a b : Count) :
    a + b = ⟨a.fwd + b.fwd, a.inv + b.inv, a.pw + b.pw, a.direct + b.direct⟩ := rfl

/-- `k` repetitions of a count. -/
def Count.times : Nat → Count → Count
  | 0, _ => 0
  | k + 1, c => Count.times k c + c

/-- The products of a count, with direct transforms of length `n`. -/
def Count.products (n : Nat) (c : Count) : Nat := (c.fwd + c.inv) * (n * n) + c.pw + c.direct

/-- The transforms of a count. -/
def Count.transforms (c : Count) : Nat := c.fwd + c.inv

theorem Count.times_eq (k : Nat) (c : Count) :
    Count.times k c = ⟨k * c.fwd, k * c.inv, k * c.pw, k * c.direct⟩ := by
  induction k with
  | zero => simp [Count.times]; rfl
  | succ k ih =>
    rw [Count.times, ih]
    show Count.mk _ _ _ _ = _
    simp only [Nat.succ_mul]

def stagedRecomputed (n s k : Nat) : Count := Count.times k (Count.times s ⟨2, 1, n, 0⟩)
def stagedPre (n s k : Nat) : Count :=
  Count.times s ⟨1, 0, 0, 0⟩ + Count.times k (Count.times s ⟨1, 1, n, 0⟩)
def fusedPre (n s k : Nat) : Count :=
  Count.times s ⟨1, 0, 0, 0⟩ + Count.times (s - 1) ⟨0, 0, n, 0⟩ +
    Count.times k ⟨1, 1, n, 0⟩
def directStaged (n s k : Nat) : Count := Count.times k (Count.times s ⟨0, 0, 0, n * n⟩)
def directCombined (n s k : Nat) : Count :=
  Count.times (s - 1) ⟨0, 0, 0, n * n⟩ + Count.times k ⟨0, 0, 0, n * n⟩

theorem stagedRecomputed_eq (n s k : Nat) :
    stagedRecomputed n s k = ⟨k * (s * 2), k * s, k * (s * n), 0⟩ := by
  simp only [stagedRecomputed, Count.times_eq, Nat.mul_one, Nat.mul_zero]

theorem stagedPre_eq (n s k : Nat) :
    stagedPre n s k = ⟨s + k * s, k * s, k * (s * n), 0⟩ := by
  apply Count.ext <;>
    simp only [stagedPre, Count.times_eq, Count.add_def, Nat.mul_one, Nat.mul_zero] <;> omega

theorem fusedPre_eq (n s k : Nat) :
    fusedPre n s k = ⟨s + k, k, (s - 1) * n + k * n, 0⟩ := by
  apply Count.ext <;>
    simp only [fusedPre, Count.times_eq, Count.add_def, Nat.mul_one, Nat.mul_zero] <;> omega

theorem directStaged_eq (n s k : Nat) : directStaged n s k = ⟨0, 0, 0, k * (s * (n * n))⟩ := by
  simp only [directStaged, Count.times_eq, Nat.mul_zero]

theorem directCombined_eq (n s k : Nat) :
    directCombined n s k = ⟨0, 0, 0, (s - 1) * (n * n) + k * (n * n)⟩ := by
  apply Count.ext <;>
    simp only [directCombined, Count.times_eq, Count.add_def, Nat.mul_one, Nat.mul_zero] <;> omega

/-- With `s ≥ 1` filters and `k ≥ 1` signals, the fused plan has at most the transforms and
the pointwise products of the staged plan with precomputed spectra. -/
theorem fused_le_stagedPre (n s k : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (fusedPre n s k).transforms ≤ (stagedPre n s k).transforms ∧
      (fusedPre n s k).pw ≤ (stagedPre n s k).pw := by
  rw [fusedPre_eq, stagedPre_eq]
  simp only [Count.transforms]
  have h1 : k ≤ k * s := Nat.le_mul_of_pos_right k hs
  refine ⟨by omega, ?_⟩
  -- (s - 1) * n + k * n ≤ k * (s * n), since (s - 1) ≤ k * (s - 1).
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  have : t * n ≤ j * (t * n) + t * n := Nat.le_add_left _ _
  have h2 : j * (t * n) = j * t * n := (Nat.mul_assoc j t n).symm
  omega

/-- With `k ≥ 1` signals, the transforms are equal exactly when there is one filter. -/
theorem fused_transforms_eq_iff (n s k : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (fusedPre n s k).transforms = (stagedPre n s k).transforms ↔ s = 1 := by
  rw [fusedPre_eq, stagedPre_eq]
  simp only [Count.transforms]
  constructor
  · intro h
    have e : k * s = k * 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) e
  · rintro rfl
    simp

/-- With direct transforms, the fused plan always costs more products than direct convolution
with the filters combined first, for every `n, s, k ≥ 1`. -/
theorem directCombined_lt_fused (n s k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (directCombined n s k).products n < (fusedPre n s k).products n := by
  rw [directCombined_eq, fusedPre_eq]
  simp only [Count.products, Nat.add_zero, Nat.zero_add]
  have hnn : 1 ≤ n * n := Nat.mul_le_mul hn hn
  have hs : (s - 1) * (n * n) ≤ s * (n * n) := Nat.mul_le_mul_right _ (Nat.sub_le s 1)
  have e : (s + k + k) * (n * n) = s * (n * n) + k * (n * n) + k * (n * n) := by
    rw [Nat.add_mul, Nat.add_mul]
  have hk2 : n * n ≤ k * (n * n) := Nat.le_mul_of_pos_left _ hk
  omega

/-- The predicted numbers for `n = 8`, `s = 2`, `k = 4`: transforms, pointwise products and
products. -/
theorem counts_8_2_4 :
    (stagedRecomputed 8 2 4).transforms = 24 ∧ (stagedRecomputed 8 2 4).pw = 64 ∧
      (stagedRecomputed 8 2 4).products 8 = 1600 ∧
    (stagedPre 8 2 4).transforms = 18 ∧ (stagedPre 8 2 4).pw = 64 ∧
      (stagedPre 8 2 4).products 8 = 1216 ∧
    (fusedPre 8 2 4).transforms = 10 ∧ (fusedPre 8 2 4).pw = 40 ∧
      (fusedPre 8 2 4).products 8 = 680 ∧
    (directStaged 8 2 4).products 8 = 512 ∧ (directCombined 8 2 4).products 8 = 320 := by
  decide

end ConvFusion
