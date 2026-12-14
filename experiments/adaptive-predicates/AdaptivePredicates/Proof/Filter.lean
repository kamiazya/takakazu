import AdaptivePredicates.Proof.Round

/-!
# The filter: an error enclosure of the orientation computed in binary32

With every coordinate of magnitude at most `2^60`, every operation of the filter is finite,
and the computed `det = (d₁ ⊗ d₂) ⊖ (d₃ ⊗ d₄)`, with `p = d₁ ⊗ d₂` and `q = d₃ ⊗ d₄`, satisfies

  `|det - D| ≤ (4u + 2^-44) · (|p| + |q|) + 3 · 2^-150`

where `D` is the exact orientation expression and `u = 2^-24` (`fast_facts`). The proof
(`orient_err_real`) writes each difference as `Dᵢ(1 + δᵢ)` (sums do not underflow,
`sub_grid`), each product as `dᵢdⱼ(1 + δ) + η`, and the last difference as `(p - q)(1 + δ₇)`;
the three relative errors of a product combine to at most `γ = 3u + 3u² + u³`
(`three_factor`), and the exact products are bounded by the computed ones,
`|P|(1 - γ) ≤ |p| + 2^-150`.

The bound that the filter computes, `e = (C ⊗ (|p| ⊕ |q|)) ⊕ A` with `C = 2^-22 + 2^-40` and
`A = 2^-147`, rounded to nearest, is at least the enclosure (`errBound_ge`): three roundings
lose at most a factor `(1 - u)^3` and `2^-150`, which `C > 4u + 2^-44` and `A` cover.

So when `e < |det|`, the computed and the exact values have the same sign (`filter_sound`).

The constant is this proof's, not the smaller one that Shewchuk (1997) derives for the same
expression (`(3 + 16ε)ε` in his notation, with an analysis of the error relative to the
computed sum `|p| + |q|`); that constant is not proven here.

Searched before writing (AGENTS.md): mathlib v4.19.0 has orientations of modules
(`Mathlib/LinearAlgebra/Orientation.lean`, `Orientation` in
`Mathlib/Analysis/InnerProductSpace/TwoDim.lean`), not a sign of a determinant of points with a
rounding error, and no accumulation of relative rounding errors (Higham's `γ_n`);
`Binary32Real` has the per-operation models used here. `three_factor` is a bound of the kind
of Higham's Lemma 3.1, `(1 + u)^3 - 1` for three factors, proven directly.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace AdaptivePredicates

open Evidentc Evidentc.Binary32 Binary32Real

/-- The relative error of a product of three rounded factors. -/
theorem three_factor {a b c : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ u) (hc : |c| ≤ u) :
    |(1 + a) * (1 + b) * (1 + c) - 1| ≤ 3 * u + 3 * u ^ 2 + u ^ 3 := by
  have hu := u_pos.le
  have e : (1 + a) * (1 + b) * (1 + c) - 1 = a + b + c + (a * b + a * c + b * c) + a * b * c := by
    ring
  have h2 : ∀ {x y : ℝ}, |x| ≤ u → |y| ≤ u → |x * y| ≤ u ^ 2 := fun hx hy => by
    rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hu
  have habc : |a * b * c| ≤ u ^ 3 := by
    rw [abs_mul, abs_mul]
    calc |a| * |b| * |c| ≤ u * u * u :=
          mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hu) hc (abs_nonneg _) (by positivity)
      _ = u ^ 3 := by ring
  have hab := h2 ha hb
  have hac := h2 ha hc
  have hbc := h2 hb hc
  rw [e]
  calc _ ≤ |a + b + c + (a * b + a * c + b * c)| + |a * b * c| := abs_add_le _ _
    _ ≤ |a + b + c| + |a * b + a * c + b * c| + |a * b * c| := by gcongr; exact abs_add_le _ _
    _ ≤ (|a + b| + |c|) + (|a * b + a * c| + |b * c|) + |a * b * c| := by
        gcongr <;> exact abs_add_le _ _
    _ ≤ (|a| + |b| + |c|) + (|a * b| + |a * c| + |b * c|) + |a * b * c| := by
        gcongr <;> exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- A product of two rounded differences, rounded: `p = P(1 + θ) + η` with `|θ| ≤ γ`, and
`|P| (1 - γ) ≤ |p| + 2^-150`. -/
theorem prod_shape {D1 D2 δ1 δ2 δ5 η p : ℝ} (h1 : |δ1| ≤ u) (h2 : |δ2| ≤ u) (h5 : |δ5| ≤ u)
    (hη : |η| ≤ 1 / 2 ^ 150) (hp : p = D1 * (1 + δ1) * (D2 * (1 + δ2)) * (1 + δ5) + η) :
    ∃ θ : ℝ, |θ| ≤ 3 * u + 3 * u ^ 2 + u ^ 3 ∧ p = D1 * D2 * (1 + θ) + η ∧
      |D1 * D2| * (1 - (3 * u + 3 * u ^ 2 + u ^ 3)) ≤ |p| + 1 / 2 ^ 150 := by
  have hθ := three_factor h1 h2 h5
  refine ⟨(1 + δ1) * (1 + δ2) * (1 + δ5) - 1, hθ, by rw [hp]; ring, ?_⟩
  set θ := (1 + δ1) * (1 + δ2) * (1 + δ5) - 1
  have hp' : D1 * D2 = p - D1 * D2 * θ - η := by rw [hp]; ring
  have hm : |D1 * D2 * θ| ≤ |D1 * D2| * (3 * u + 3 * u ^ 2 + u ^ 3) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hθ (abs_nonneg _)
  have : |D1 * D2| ≤ |p| + |D1 * D2 * θ| + |η| := by
    calc |D1 * D2| = |p - D1 * D2 * θ - η| := by rw [← hp']
      _ ≤ |p - D1 * D2 * θ| + |η| := abs_sub _ _
      _ ≤ |p| + |D1 * D2 * θ| + |η| := by gcongr; exact abs_sub _ _
  linarith

/-- **The error enclosure of the filter, over ℝ**: with relative errors `δᵢ` of at most `u`
and absolute errors `η` of at most `2^-150` in the products,
`|(p - q)(1 + δ₇) - (D₁D₂ - D₃D₄)| ≤ (4u + 2^-44)(|p| + |q|) + 3 · 2^-150`. -/
theorem orient_err_real {D1 D2 D3 D4 δ1 δ2 δ3 δ4 δ5 δ6 δ7 η5 η6 p q : ℝ}
    (h1 : |δ1| ≤ u) (h2 : |δ2| ≤ u) (h3 : |δ3| ≤ u) (h4 : |δ4| ≤ u) (h5 : |δ5| ≤ u)
    (h6 : |δ6| ≤ u) (h7 : |δ7| ≤ u) (hη5 : |η5| ≤ 1 / 2 ^ 150) (hη6 : |η6| ≤ 1 / 2 ^ 150)
    (hp : p = D1 * (1 + δ1) * (D2 * (1 + δ2)) * (1 + δ5) + η5)
    (hq : q = D3 * (1 + δ3) * (D4 * (1 + δ4)) * (1 + δ6) + η6) :
    |(p - q) * (1 + δ7) - (D1 * D2 - D3 * D4)| ≤
      (4 * u + 1 / 2 ^ 44) * (|p| + |q|) + 3 / 2 ^ 150 := by
  obtain ⟨θp, hθp, hp', hP⟩ := prod_shape h1 h2 h5 hη5 hp
  obtain ⟨θq, hθq, hq', hQ⟩ := prod_shape h3 h4 h6 hη6 hq
  have e : (p - q) * (1 + δ7) - (D1 * D2 - D3 * D4) =
      (p - q) * δ7 + D1 * D2 * θp + η5 - (D3 * D4 * θq + η6) := by
    rw [hp', hq']; ring
  have hpq : |(p - q) * δ7| ≤ (|p| + |q|) * u := by
    rw [abs_mul]
    exact mul_le_mul (abs_sub _ _) h7 (abs_nonneg _) (by positivity)
  have hPθ : |D1 * D2 * θp| ≤ |D1 * D2| * (3 * u + 3 * u ^ 2 + u ^ 3) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hθp (abs_nonneg _)
  have hQθ : |D3 * D4 * θq| ≤ |D3 * D4| * (3 * u + 3 * u ^ 2 + u ^ 3) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hθq (abs_nonneg _)
  have hsum : |(p - q) * δ7 + D1 * D2 * θp + η5 - (D3 * D4 * θq + η6)| ≤
      |(p - q) * δ7| + |D1 * D2 * θp| + |η5| + (|D3 * D4 * θq| + |η6|) := by
    calc _ ≤ |(p - q) * δ7 + D1 * D2 * θp + η5| + |D3 * D4 * θq + η6| := abs_sub _ _
      _ ≤ _ := by
        gcongr
        · calc _ ≤ |(p - q) * δ7 + D1 * D2 * θp| + |η5| := abs_add_le _ _
            _ ≤ _ := by gcongr; exact abs_add_le _ _
        · exact abs_add_le _ _
  rw [e]
  have hP0 := abs_nonneg (D1 * D2)
  have hQ0 := abs_nonneg (D3 * D4)
  unfold u at *
  linarith

/-! ## The operations of the filter -/

theorem overflow_of_le {t : ℝ} {k : ℕ} (h : |t| ≤ 2 ^ k) (hk : k ≤ 127) :
    |t| < overflowThreshold :=
  lt_of_le_of_lt (le_trans h (pow_le_pow_right₀ (by norm_num) hk)) overflowThreshold_gt

theorem abs_one_add_le {δ : ℝ} (h : |δ| ≤ u) : |1 + δ| ≤ 1 + u := by
  calc |1 + δ| ≤ |1| + |δ| := abs_add_le _ _
    _ ≤ 1 + u := by rw [abs_one]; linarith

/-- A difference of two inputs of the filter: finite, relative error only, at most `2^62`. -/
theorem diff_step {x y : BitVec 32} (hx : inRange x = true) (hy : inRange y = true) :
    isFinite (sub x y) = true ∧ |toReal (sub x y)| ≤ 2 ^ 62 ∧
      ∃ δ : ℝ, |δ| ≤ u ∧ toReal (sub x y) = (toReal x - toReal y) * (1 + δ) := by
  obtain ⟨fx, bx⟩ := abs_le_of_inRange hx
  obtain ⟨fy, bY⟩ := abs_le_of_inRange hy
  have hd : |toReal x - toReal y| ≤ 2 ^ 61 := by
    calc _ ≤ |toReal x| + |toReal y| := abs_sub _ _
      _ ≤ 2 ^ 61 := by linarith
  obtain ⟨hf, δ, hδ, hv⟩ := sub_grid fx fy (overflow_of_le hd (by norm_num))
  refine ⟨hf, ?_, δ, hδ, hv⟩
  rw [hv, abs_mul]
  have h1 := abs_one_add_le hδ
  have : 1 + u ≤ 2 := by unfold u; norm_num
  calc |toReal x - toReal y| * |1 + δ| ≤ 2 ^ 61 * 2 :=
        mul_le_mul hd (le_trans h1 this) (abs_nonneg _) (by positivity)
    _ = 2 ^ 62 := by norm_num

/-- A product of two differences: finite, `d₁d₂(1 + δ) + η`, at most `2^125`. -/
theorem prod_step {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true)
    (bx : |toReal x| ≤ 2 ^ 62) (bY : |toReal y| ≤ 2 ^ 62) :
    isFinite (mul x y) = true ∧ |toReal (mul x y)| ≤ 2 ^ 125 ∧
      ∃ δ η : ℝ, |δ| ≤ u ∧ |η| ≤ 1 / 2 ^ 150 ∧
        toReal (mul x y) = toReal x * toReal y * (1 + δ) + η := by
  have hxy : |toReal x * toReal y| ≤ 2 ^ 124 := by
    rw [abs_mul]
    calc |toReal x| * |toReal y| ≤ 2 ^ 62 * 2 ^ 62 :=
          mul_le_mul bx bY (abs_nonneg _) (by positivity)
      _ = 2 ^ 124 := by norm_num
  obtain ⟨hf, δ, η, hδ, hη, -, -, hv⟩ := mul_err x y hx hy (overflow_of_le hxy (by norm_num))
  refine ⟨hf, ?_, δ, η, hδ, hη, hv⟩
  rw [hv]
  have h1 := abs_one_add_le hδ
  calc |toReal x * toReal y * (1 + δ) + η| ≤ |toReal x * toReal y * (1 + δ)| + |η| := abs_add_le _ _
    _ ≤ 2 ^ 124 * (1 + u) + 1 / 2 ^ 150 := by
        rw [abs_mul]; gcongr
    _ ≤ 2 ^ 125 := by unfold u; norm_num

/-- **The filter's arithmetic, with every coordinate in range**: `det`, `p` and `q` are
finite, `|p|, |q| ≤ 2^125`, and
`|det - D| ≤ (4u + 2^-44) · (|p| + |q|) + 3 · 2^-150` for the exact value `D`. -/
theorem fast_facts (a b c : Point) (h : allInRange a b c = true) :
    isFinite (detFast a b c).1 = true ∧ isFinite (detFast a b c).2.1 = true ∧
      isFinite (detFast a b c).2.2 = true ∧
      |toReal (detFast a b c).2.1| ≤ 2 ^ 125 ∧ |toReal (detFast a b c).2.2| ≤ 2 ^ 125 ∧
      |toReal (detFast a b c).1 - orientReal a b c| ≤
        (4 * u + 1 / 2 ^ 44) * (|toReal (detFast a b c).2.1| + |toReal (detFast a b c).2.2|) +
          3 / 2 ^ 150 := by
  simp only [allInRange, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hax, hay⟩, hbx⟩, hby⟩, hcx⟩, hcy⟩ := h
  obtain ⟨f1, b1, δ1, h1, v1⟩ := diff_step hbx hax
  obtain ⟨f2, b2, δ2, h2, v2⟩ := diff_step hcy hay
  obtain ⟨f3, b3, δ3, h3, v3⟩ := diff_step hby hay
  obtain ⟨f4, b4, δ4, h4, v4⟩ := diff_step hcx hax
  obtain ⟨fp, bp, δ5, η5, h5, hη5, vp⟩ := prod_step f1 f2 b1 b2
  obtain ⟨fq, bq, δ6, η6, h6, hη6, vq⟩ := prod_step f3 f4 b3 b4
  have hpq : |toReal (mul (sub b.x a.x) (sub c.y a.y)) - toReal (mul (sub b.y a.y) (sub c.x a.x))|
      ≤ 2 ^ 126 := by
    have := abs_sub (toReal (mul (sub b.x a.x) (sub c.y a.y))) (toReal (mul (sub b.y a.y) (sub c.x a.x)))
    linarith
  obtain ⟨fd, δ7, h7, vd⟩ := sub_grid fp fq (overflow_of_le hpq (by norm_num))
  refine ⟨fd, fp, fq, bp, bq, ?_⟩
  show |toReal (sub (mul (sub b.x a.x) (sub c.y a.y)) (mul (sub b.y a.y) (sub c.x a.x))) -
      orientReal a b c| ≤ _
  rw [vd]
  unfold orientReal
  rw [v1, v2] at vp
  rw [v3, v4] at vq
  exact orient_err_real h1 h2 h3 h4 h5 h6 h7 hη5 hη6 vp vq

/-! ## The bound that the filter computes -/

theorem toReal_coefC : toReal coefC = 1 / 2 ^ 22 + 1 / 2 ^ 40 := by
  rw [toReal_def, show signedUnits coefC = 8388640 * 2 ^ 104 by decide +kernel]
  norm_num

theorem toReal_absA : toReal absA = 4 / 2 ^ 149 := by
  rw [toReal_def, show signedUnits absA = 4 by decide +kernel]
  norm_num

/-- **The computed bound covers the enclosure**: for finite `p`, `q` with `|p|, |q| ≤ 2^125`,
`e = (C ⊗ (|p| ⊕ |q|)) ⊕ A` is finite and at least `(4u + 2^-44)(|p| + |q|) + 3 · 2^-150`. -/
theorem errBound_ge {p q : BitVec 32} (hp : isFinite p = true) (hq : isFinite q = true)
    (bp : |toReal p| ≤ 2 ^ 125) (bq : |toReal q| ≤ 2 ^ 125) :
    isFinite (errBoundWith coefC absA p q) = true ∧
      (4 * u + 1 / 2 ^ 44) * (|toReal p| + |toReal q|) + 3 / 2 ^ 150 ≤
        toReal (errBoundWith coefC absA p q) := by
  obtain ⟨fap, vap⟩ := absB_spec hp
  obtain ⟨faq, vaq⟩ := absB_spec hq
  have hT0 : 0 ≤ |toReal p| + |toReal q| := by positivity
  have hT1 : |toReal p| + |toReal q| ≤ 2 ^ 126 := by linarith
  have hTb : |toReal (absB p) + toReal (absB q)| ≤ 2 ^ 126 := by
    rw [vap, vaq, abs_of_nonneg hT0]; exact hT1
  obtain ⟨fS, δa, ha, vS⟩ := add_grid fap faq (overflow_of_le hTb (by norm_num))
  rw [vap, vaq] at vS
  unfold errBoundWith
  generalize add (absB p) (absB q) = S at fS vS ⊢
  generalize |toReal p| + |toReal q| = T at hT0 hT1 vS ⊢
  have hC := toReal_coefC
  have hA := toReal_absA
  have fC : isFinite coefC = true := by decide
  have fA : isFinite absA = true := by decide
  have hu : u = 1 / 2 ^ 24 := rfl
  have hua : -u ≤ δa ∧ δa ≤ u := abs_le.1 ha
  rw [hu] at hua
  have hS0 : 0 ≤ toReal S := by rw [vS]; nlinarith
  have hS1 : T * (1 - 1 / 2 ^ 24) ≤ toReal S := by rw [vS]; nlinarith
  have hSb : toReal S ≤ 2 ^ 127 := by rw [vS]; nlinarith
  have hCS0 : 0 ≤ toReal coefC * toReal S := by rw [hC]; positivity
  have hCS : |toReal coefC * toReal S| ≤ 2 ^ 106 := by
    rw [abs_of_nonneg hCS0, hC]; nlinarith
  obtain ⟨fM, δb, ηb, hb, hηb, -, -, vM⟩ :=
    mul_err coefC S fC fS (overflow_of_le hCS (by norm_num))
  generalize mul coefC S = M at fM vM ⊢
  have hub : -u ≤ δb ∧ δb ≤ u := abs_le.1 hb
  rw [hu] at hub
  have hηb' : -(1 / 2 ^ 150) ≤ ηb ∧ ηb ≤ 1 / 2 ^ 150 := abs_le.1 hηb
  rw [abs_of_nonneg hCS0] at hCS
  have hMlo : toReal coefC * toReal S * (1 - 1 / 2 ^ 24) - 1 / 2 ^ 150 ≤ toReal M := by
    rw [vM]; nlinarith
  have hMhi : toReal M ≤ 2 ^ 107 := by rw [vM]; nlinarith
  have hMA0 : 0 ≤ toReal M + toReal absA := by
    rw [hA]; nlinarith
  have hMA : |toReal M + toReal absA| ≤ 2 ^ 108 := by
    rw [abs_of_nonneg hMA0, hA]; linarith
  obtain ⟨fE, δc, hc, vE⟩ := add_grid fM fA (overflow_of_le hMA (by norm_num))
  refine ⟨fE, ?_⟩
  have huc : -u ≤ δc ∧ δc ≤ u := abs_le.1 hc
  rw [hu] at huc
  have hE : (toReal M + toReal absA) * (1 - 1 / 2 ^ 24) ≤ toReal (add M absA) := by
    rw [vE]; nlinarith
  have hMlo' : toReal coefC * (T * (1 - 1 / 2 ^ 24)) * (1 - 1 / 2 ^ 24) - 1 / 2 ^ 150 ≤
      toReal M := by
    have : toReal coefC * (T * (1 - 1 / 2 ^ 24)) ≤ toReal coefC * toReal S :=
      mul_le_mul_of_nonneg_left hS1 (by rw [hC]; positivity)
    have := mul_le_mul_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 24)
    linarith
  rw [hC] at hMlo'
  rw [hA] at hE
  rw [hu]
  linarith

/-! ## Soundness of the filter -/

/-- A computed value that is farther from zero than from the exact value has its sign. -/
theorem sign_of_close {t D : ℝ} (h : |t - D| < |t|) : (0 ≤ t → 0 < D) ∧ (t ≤ 0 → D < 0) := by
  constructor
  · intro ht; rw [abs_of_nonneg ht] at h; have := le_abs_self (t - D); linarith
  · intro ht; rw [abs_of_nonpos ht] at h; have := neg_abs_le (t - D); linarith

/-- The filter returns `pos`, `neg` or `undecided`, never `zero` or `exhausted`. -/
theorem filterWith_cases (C A : BitVec 32) (a b c : Point) :
    filterWith C A a b c = .pos ∨ filterWith C A a b c = .neg ∨
      filterWith C A a b c = .undecided := by
  unfold filterWith; dsimp only
  split_ifs <;> simp

/-- **The filter never returns a wrong sign**: if the filter (stage 1 alone) returns `pos`,
the exact orientation is positive; if it returns `neg`, negative. -/
theorem filter_sound (a b c : Point) :
    (filter a b c = .pos → 0 < orientReal a b c) ∧ (filter a b c = .neg → orientReal a b c < 0) := by
  unfold filter filterWith; dsimp only
  by_cases hc : (allInRange a b c && isFinite (detFast a b c).1 &&
      isFinite (errBoundWith coefC absA (detFast a b c).2.1 (detFast a b c).2.2) &&
      decide (signedUnits (errBoundWith coefC absA (detFast a b c).2.1 (detFast a b c).2.2) <
        units (detFast a b c).1)) = true
  · rw [if_pos hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hr, -⟩, -⟩, hlt⟩ := hc
    obtain ⟨-, fp, fq, bp, bq, herr⟩ := fast_facts a b c hr
    obtain ⟨-, hge⟩ := errBound_ge fp fq bp bq
    have hlt' : toReal (errBoundWith coefC absA (detFast a b c).2.1 (detFast a b c).2.2) <
        |toReal (detFast a b c).1| := by
      rw [abs_toReal, toReal_def]
      have : ((signedUnits (errBoundWith coefC absA (detFast a b c).2.1 (detFast a b c).2.2) : ℤ) : ℝ)
          < ((units (detFast a b c).1 : ℕ) : ℝ) := by exact_mod_cast hlt
      exact div_lt_div_of_pos_right this (by positivity)
    have hclose := sign_of_close (lt_of_le_of_lt (le_trans herr hge) hlt')
    have hv := toReal_signBit (detFast a b c).1
    have h0 : (0 : ℝ) ≤ (units (detFast a b c).1 : ℝ) / 2 ^ 149 := by positivity
    cases hs : signBit (detFast a b c).1
    · simp only [Bool.false_eq_true, if_false, reduceCtorEq, false_implies, and_true]
      intro _
      rw [hs] at hv; simp only [Bool.false_eq_true, if_false] at hv
      exact hclose.1 (by rw [hv]; exact h0)
    · simp only [if_true, reduceCtorEq, false_implies, true_and]
      intro _
      rw [hs] at hv; simp only [if_true] at hv
      exact hclose.2 (by rw [hv]; linarith)
  · rw [if_neg hc]
    simp

end AdaptivePredicates
