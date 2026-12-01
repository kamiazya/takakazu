import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy stability of the exact step of the damped 2-D wave equation

The exact real-number step of `WaveGrid` (the step that the `f32` program approximates): on the
grid `ℤ × ℤ`, with a finite set `Ω` of updated cells and every other cell held at `0` (fixed,
zero borders), the fields `a` (next), `b` (current) and `c` (previous) satisfy, at every cell
`x ∈ Ω`,

```
(a x - 2 b x + c x) + β (a x - c x) = C² (Δ b) x,
(Δ b) x = b (x + e₁) + b (x - e₁) + b (x + e₂) + b (x - e₂) - 4 b x
```

(`IsStep`), where `C² = c² Δt² / Δx²` and `β = γ Δt / 2`. `step` solves it for `a`, and
`step_coefficients` gives the form that the program evaluates:
`a = A (sum of the four neighbours) + B b - D c` with `A = C² / (1 + β)`,
`B = (2 - 4 C²) / (1 + β)` and `D = (1 - β) / (1 + β)`.

The discrete energy of two consecutive fields is

```
E (a, b) = Σ (a - b)² + C² Σ_{d ∈ {e₁, e₂}} Σ (a (x + d) - a x) (b (x + d) - b x)
```

(`energy`), a sum over all cells of finitely many nonzero terms (`finsum`).

* `energy_step`: for every step, `E (a, b) = E (b, c) - β Σ (a - c)²`, whatever `C²` and `β`;
  so the energy does not increase when `β ≥ 0` (it is conserved when `β = 0`).
* `energy_lower`: for `C² ≥ 0`, `E (a, b) ≥ (1 - 2 C²) Σ (a - b)²`; with the Courant condition
  `C² ≤ 1/2` the energy is therefore nonnegative (`energy_nonneg`).
* `energy_bound`: for a sequence of fields in which each one is a step from the two before,
  with `C² ≥ 0` and `β ≥ 0`, `E (u (k + 1), u k) ≤ E (u 1, u 0)` and
  `(1 - 2 C²) Σ (u (k + 1) - u k)² ≤ E (u 1, u 0)` for every `k`. Under the strict Courant
  condition `C² < 1/2` the factor `1 - 2 C²` is positive, so the discrete time derivative stays
  bounded by the initial energy, whatever the number of steps; at `C² = 1/2` the factor is `0`
  and only the energy is bounded (it is nonnegative and does not increase).

These are the standard energy estimates of the explicit (leapfrog) scheme. They are about the
exact step over ℝ only. Nothing here bounds the rounding of the `f32` program, and the fields
are zero outside `Ω`: a field with nonzero fixed border values is reduced to this case by
subtracting a second solution with the same border values, since the step is affine; that
reduction is not proven here.

## Searched before writing

mathlib v4.19.0 (`Mathlib/Analysis`, `Mathlib/Algebra/BigOperators`, `Mathlib/Combinatorics`,
`Mathlib/LinearAlgebra`) has no discrete Laplacian on `ℤ × ℤ`, no summation by parts on `ℤ²`
and no finite difference scheme; `Finset.sum_range_by_parts` is summation by parts on ranges of
`ℕ`. The sums here are `finsum` over `ℤ × ℤ`; the summation by parts is a translation of the
index (`finsum_comp_equiv` with `Equiv.addRight`).
-/

namespace WaveEnergy

open Function

/-- A field on the grid: a real value per cell. -/
abbrev Field := ℤ × ℤ → ℝ

/-- The unit steps along the two axes. -/
def e₁ : ℤ × ℤ := (1, 0)
def e₂ : ℤ × ℤ := (0, 1)

/-- The five-point Laplacian. -/
def lap (b : Field) (x : ℤ × ℤ) : ℝ :=
  b (x + e₁) + b (x - e₁) + b (x + e₂) + b (x - e₂) - 4 * b x

/-- `a` is the exact step from `b` and `c` on the cells `Ω`, every other cell held at `0`. -/
def IsStep (C2 β : ℝ) (Ω : Finset (ℤ × ℤ)) (a b c : Field) : Prop :=
  (∀ x ∉ Ω, a x = 0) ∧ ∀ x ∈ Ω, (a x - 2 * b x + c x) + β * (a x - c x) = C2 * lap b x

/-- The step solved for the next field. -/
noncomputable def step (C2 β : ℝ) (Ω : Finset (ℤ × ℤ)) (b c : Field) : Field := fun x =>
  if x ∈ Ω then (2 * b x - (1 - β) * c x + C2 * lap b x) / (1 + β) else 0

theorem step_isStep (C2 β : ℝ) (hβ : 0 ≤ β) (Ω : Finset (ℤ × ℤ)) (b c : Field) :
    IsStep C2 β Ω (step C2 β Ω b c) b c := by
  refine ⟨fun x hx => by simp [step, hx], fun x hx => ?_⟩
  have h : (1 + β) ≠ 0 := by positivity
  simp only [step, if_pos hx]
  field_simp
  ring

/-- The step in the form that the `f32` program evaluates: `A` times the sum of the four
neighbours, plus `B` times the cell, minus `D` times the previous cell. -/
theorem step_coefficients (C2 β : ℝ) (hβ : 0 ≤ β) (Ω : Finset (ℤ × ℤ)) (b c : Field)
    (x : ℤ × ℤ) (hx : x ∈ Ω) :
    step C2 β Ω b c x =
      C2 / (1 + β) * ((b (x - e₁) + b (x + e₁)) + (b (x - e₂) + b (x + e₂))) +
        (2 - 4 * C2) / (1 + β) * b x - (1 - β) / (1 + β) * c x := by
  have h : (1 + β) ≠ 0 := by positivity
  simp only [step, if_pos hx, lap]
  field_simp
  ring

/-- The forward difference along `d`. -/
def diff (d : ℤ × ℤ) (f : Field) (x : ℤ × ℤ) : ℝ := f (x + d) - f x

/-- The energy density at a cell. -/
def density (C2 : ℝ) (a b : Field) (x : ℤ × ℤ) : ℝ :=
  (a x - b x) ^ 2 + C2 * (diff e₁ a x * diff e₁ b x + diff e₂ a x * diff e₂ b x)

/-- The discrete energy of two consecutive fields. -/
noncomputable def energy (C2 : ℝ) (a b : Field) : ℝ := ∑ᶠ x, density C2 a b x

/-- `Σ (a - b)²`. -/
noncomputable def sqDist (a b : Field) : ℝ := ∑ᶠ x, (a x - b x) ^ 2

/-! ## Finite supports -/

/-- A function that vanishes outside a finite set has a finite support. -/
theorem finite_of_vanish {f : ℤ × ℤ → ℝ} (S : Finset (ℤ × ℤ)) (h : ∀ x ∉ S, f x = 0) :
    (support f).Finite :=
  S.finite_toSet.subset fun x hx => by
    by_contra hS
    exact hx (h x hS)

/-- The cells of `Ω` and the cells one step before them along `e₁` or `e₂`: outside, a field
that vanishes outside `Ω` and its forward differences vanish. -/
def hull (Ω : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  Ω ∪ Ω.image (· - e₁) ∪ Ω.image (· - e₂)

theorem not_mem_hull {Ω : Finset (ℤ × ℤ)} {x : ℤ × ℤ} (h : x ∉ hull Ω) :
    x ∉ Ω ∧ x + e₁ ∉ Ω ∧ x + e₂ ∉ Ω := by
  simp only [hull, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at h
  refine ⟨h.1.1, fun h1 => h.1.2 _ h1 (by abel), fun h2 => h.2 _ h2 (by abel)⟩

/-- Vanishing outside `Ω`. -/
def Vanish (Ω : Finset (ℤ × ℤ)) (f : Field) : Prop := ∀ x ∉ Ω, f x = 0

theorem finite_const_mul {f : ℤ × ℤ → ℝ} (hf : (support f).Finite) (r : ℝ) :
    (support fun x => r * f x).Finite :=
  hf.subset (support_mul_subset_right (fun _ => r) f)

theorem finite_sub {f g : ℤ × ℤ → ℝ} (hf : (support f).Finite) (hg : (support g).Finite) :
    (support fun x => f x - g x).Finite :=
  (hf.union hg).subset (support_sub _ _)

theorem finite_add {f g : ℤ × ℤ → ℝ} (hf : (support f).Finite) (hg : (support g).Finite) :
    (support fun x => f x + g x).Finite :=
  (hf.union hg).subset (support_add _ _)

theorem finite_shift {f : ℤ × ℤ → ℝ} (hf : (support f).Finite) (d : ℤ × ℤ) :
    (support fun x => f (x + d)).Finite := by
  have : (support fun x => f (x + d)) = (· + d) ⁻¹' support f := rfl
  rw [this]
  exact hf.preimage (add_left_injective d).injOn

/-- A sum of differences of a function and its translate is zero. -/
theorem finsum_sub_shift {f : ℤ × ℤ → ℝ} (hf : (support f).Finite) (d : ℤ × ℤ) :
    ∑ᶠ x, (f x - f (x + d)) = 0 := by
  rw [finsum_sub_distrib hf (finite_shift hf d)]
  have : ∑ᶠ x, f (x + d) = ∑ᶠ x, f x := finsum_comp_equiv (Equiv.addRight d)
  rw [this, sub_self]

/-! ## The energy identity -/

/-- Summation by parts, pointwise: `w (Δ b)` plus the products of the forward differences of
`w` and `b` is a sum of differences of two functions and their translates. -/
theorem lap_by_parts (w b : Field) (x : ℤ × ℤ) :
    w x * lap b x + (diff e₁ w x * diff e₁ b x + diff e₂ w x * diff e₂ b x) =
      ((w x * (b (x - e₁) - b x)) - (w (x + e₁) * (b (x + e₁ - e₁) - b (x + e₁)))) +
      ((w x * (b (x - e₂) - b x)) - (w (x + e₂) * (b (x + e₂ - e₂) - b (x + e₂)))) := by
  simp only [lap, diff, add_sub_cancel_right]
  ring

/-- The energy identity of one step: `E (a, b) = E (b, c) - β Σ (a - c)²`, for every `C²` and
`β`, when `b` and `c` vanish outside `Ω` (and `a` does, being a step). -/
theorem energy_step (C2 β : ℝ) (Ω : Finset (ℤ × ℤ)) (a b c : Field) (h : IsStep C2 β Ω a b c)
    (hb : Vanish Ω b) (hc : Vanish Ω c) :
    energy C2 a b = energy C2 b c - β * sqDist a c := by
  obtain ⟨ha, hs⟩ := h
  -- Every function below vanishes outside `hull Ω`.
  have fin : ∀ f : ℤ × ℤ → ℝ, (∀ x, x ∉ Ω → x + e₁ ∉ Ω → x + e₂ ∉ Ω → f x = 0) →
      (support f).Finite := fun f hf =>
    finite_of_vanish (hull Ω) fun x hx => by
      obtain ⟨h0, h1, h2⟩ := not_mem_hull hx
      exact hf x h0 h1 h2
  have fab : (support (density C2 a b)).Finite := fin _ fun x h0 h1 h2 => by
    simp [density, diff, ha x h0, hb x h0, ha _ h1, hb _ h1, ha _ h2, hb _ h2]
  have fbc : (support (density C2 b c)).Finite := fin _ fun x h0 h1 h2 => by
    simp [density, diff, hc x h0, hb x h0, hc _ h1, hb _ h1, hc _ h2, hb _ h2]
  have fac : (support fun x => (a x - c x) ^ 2).Finite := fin _ fun x h0 _ _ => by
    simp [ha x h0, hc x h0]
  -- The functions whose translates telescope: `w (b (· - d) - b)` with `w = a - c`.
  let g (d : ℤ × ℤ) (x : ℤ × ℤ) : ℝ := (a x - c x) * (b (x - d) - b x)
  have fg : ∀ d, (support (g d)).Finite := fun d => fin _ fun x h0 _ _ => by
    simp [g, ha x h0, hc x h0]
  have pointwise : ∀ x, density C2 a b x - density C2 b c x + β * (a x - c x) ^ 2 =
      C2 * ((g e₁ x - g e₁ (x + e₁)) + (g e₂ x - g e₂ (x + e₂))) := by
    intro x
    have key : (a x - b x) ^ 2 - (b x - c x) ^ 2 + β * (a x - c x) ^ 2 =
        C2 * ((a x - c x) * lap b x) := by
      by_cases hx : x ∈ Ω
      · have := hs x hx
        linear_combination (a x - c x) * this
      · simp [ha x hx, hb x hx, hc x hx]
    have hp := lap_by_parts (fun x => a x - c x) b x
    simp only [diff] at hp ⊢
    simp only [density, diff, g]
    linear_combination key + C2 * hp
  have hsum : ∑ᶠ x, (density C2 a b x - density C2 b c x + β * (a x - c x) ^ 2) = 0 := by
    rw [finsum_congr pointwise, ← mul_finsum _ _ ((finite_of_vanish (hull Ω) fun x hx => ?_))]
    · rw [finsum_add_distrib (finite_sub (fg e₁) (finite_shift (fg e₁) e₁))
          (finite_sub (fg e₂) (finite_shift (fg e₂) e₂)),
        finsum_sub_shift (fg e₁), finsum_sub_shift (fg e₂), add_zero, mul_zero]
    · obtain ⟨h0, h1, h2⟩ := not_mem_hull hx
      simp [g, ha x h0, hc x h0, ha _ h1, hc _ h1, ha _ h2, hc _ h2]
  rw [finsum_add_distrib (finite_sub fab fbc) (finite_const_mul fac β), finsum_sub_distrib fab fbc,
    ← mul_finsum _ _ fac] at hsum
  simp only [energy, sqDist]
  linarith

/-! ## A lower bound of the energy -/

/-- For `C² ≥ 0`, `E (a, b) ≥ (1 - 2 C²) Σ (a - b)²`, for fields that vanish outside `Ω`. -/
theorem energy_lower (C2 : ℝ) (hC : 0 ≤ C2) (Ω : Finset (ℤ × ℤ)) (a b : Field)
    (ha : Vanish Ω a) (hb : Vanish Ω b) :
    (1 - 2 * C2) * sqDist a b ≤ energy C2 a b := by
  have fin : ∀ f : ℤ × ℤ → ℝ, (∀ x, x ∉ Ω → x + e₁ ∉ Ω → x + e₂ ∉ Ω → f x = 0) →
      (support f).Finite := fun f hf =>
    finite_of_vanish (hull Ω) fun x hx => by
      obtain ⟨h0, h1, h2⟩ := not_mem_hull hx
      exact hf x h0 h1 h2
  let v (x : ℤ × ℤ) : ℝ := (a x - b x) ^ 2
  have fv : (support v).Finite := fin _ fun x h0 _ _ => by simp [v, ha x h0, hb x h0]
  have fab : (support (density C2 a b)).Finite := fin _ fun x h0 h1 h2 => by
    simp [density, diff, ha x h0, hb x h0, ha _ h1, hb _ h1, ha _ h2, hb _ h2]
  -- The pointwise lower bound, by polarization and `(p - q)² ≤ 2p² + 2q²`.
  let low (x : ℤ × ℤ) : ℝ :=
    (1 - 2 * C2) * v x + C2 / 2 * ((v x - v (x + e₁)) + (v x - v (x + e₂)))
  have hlow : ∀ x, low x ≤ density C2 a b x := by
    intro x
    simp only [low, v, density, diff]
    nlinarith [mul_nonneg hC (sq_nonneg (a (x + e₁) + b (x + e₁) - a x - b x)),
      mul_nonneg hC (sq_nonneg (a (x + e₂) + b (x + e₂) - a x - b x)),
      mul_nonneg hC (sq_nonneg (a (x + e₁) - b (x + e₁) + a x - b x)),
      mul_nonneg hC (sq_nonneg (a (x + e₂) - b (x + e₂) + a x - b x))]
  have fd : ∀ d, (support fun x => v x - v (x + d)).Finite := fun d =>
    finite_sub fv (finite_shift fv d)
  have fdd := finite_add (fd e₁) (fd e₂)
  have flow : (support low).Finite :=
    finite_add (finite_const_mul fv _) (finite_const_mul fdd _)
  have hsum : ∑ᶠ x, low x = (1 - 2 * C2) * sqDist a b := by
    simp only [low]
    rw [finsum_add_distrib (finite_const_mul fv _) (finite_const_mul fdd _),
      ← mul_finsum _ _ fv, ← mul_finsum _ _ fdd,
      finsum_add_distrib (fd e₁) (fd e₂), finsum_sub_shift fv, finsum_sub_shift fv]
    simp [sqDist, v]
  rw [← hsum]
  have : 0 ≤ ∑ᶠ x, (density C2 a b x - low x) := finsum_nonneg fun x => sub_nonneg.mpr (hlow x)
  rw [finsum_sub_distrib fab flow] at this
  simp only [energy]
  linarith

/-- With the Courant condition `0 ≤ C² ≤ 1/2`, the energy is nonnegative. -/
theorem energy_nonneg (C2 : ℝ) (hC : 0 ≤ C2) (hC' : C2 ≤ 1 / 2) (Ω : Finset (ℤ × ℤ)) (a b : Field)
    (ha : Vanish Ω a) (hb : Vanish Ω b) : 0 ≤ energy C2 a b := by
  have h := energy_lower C2 hC Ω a b ha hb
  have : 0 ≤ sqDist a b := finsum_nonneg fun x => sq_nonneg _
  nlinarith

/-! ## Many steps -/

/-- For a sequence of fields that vanish outside `Ω`, in which each field is the step from the
two before it, with `C² ≥ 0` and `β ≥ 0`: for every `k`, the energy is at most the initial
one, and `(1 - 2 C²) Σ (u (k + 1) - u k)² ≤ E (u 1, u 0)`, a bound on the differences when
`C² < 1/2`. -/
theorem energy_bound (C2 β : ℝ) (hC : 0 ≤ C2) (hβ : 0 ≤ β) (Ω : Finset (ℤ × ℤ)) (u : ℕ → Field)
    (h0 : Vanish Ω (u 0)) (h1 : Vanish Ω (u 1))
    (hstep : ∀ k, IsStep C2 β Ω (u (k + 2)) (u (k + 1)) (u k)) (k : ℕ) :
    energy C2 (u (k + 1)) (u k) ≤ energy C2 (u 1) (u 0) ∧
      (1 - 2 * C2) * sqDist (u (k + 1)) (u k) ≤ energy C2 (u 1) (u 0) := by
  have hv : ∀ k, Vanish Ω (u k) := by
    intro k
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 => exact (hstep k).1
  have mono : ∀ k, energy C2 (u (k + 1)) (u k) ≤ energy C2 (u 1) (u 0) := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      rw [energy_step C2 β Ω _ _ _ (hstep k) (hv (k + 1)) (hv k)]
      have : 0 ≤ sqDist (u (k + 2)) (u k) := finsum_nonneg fun x => sq_nonneg _
      nlinarith
  exact ⟨mono k, (energy_lower C2 hC Ω _ _ (hv (k + 1)) (hv k)).trans (mono k)⟩

end WaveEnergy
