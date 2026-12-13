import LogDomain.Table
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
# What the values denote, and the error of the operations, over ℝ

`Val.toReal` is the real number that a value denotes: `0`, or `±2^(e/64)` (`Real.rpow`).
With `step = 2^(1/64)` and `halfStep = 2^(1/128)`:

* the product, the quotient and the negation are exact (`mul_exact`, `div_exact`,
  `neg_exact`): whenever the model returns a value, it denotes the product, the quotient or
  the negation of what the operands denote;
* the sum is within half a step (`add_error`): whenever the model returns a value `c` for
  `a + b`, `c = r · (a + b)` over ℝ with `2^(-1/128) ≤ r ≤ 2^(1/128)`, a relative error of at
  most `2^(1/128) - 1`, below `0.55 %` (`halfStep_lt`). The same holds for the difference
  (`sub_error`);
* a product of a list is exact (`prod_exact`), and a sum of `n` non-negative values is within
  `n - 1` half steps (`sum_error`);
* an exponent that passes the test of the conversion is within half a step of the rational
  (`nearestExp_real`, `encode_error`).

The statements about the tables are derived from the integer certificates of
`LogDomain.Table`, with `rootL / 2^96 ≤ step ≤ rootH / 2^96` (`scaled_bounds`).

Searched before writing (AGENTS.md): mathlib v4.19.0 has `Real.rpow`, used for the denotation,
and no logarithmic number system or Gaussian logarithm.
-/

namespace LogDomain

open Real

/-- One step of the exponent: `2^(1/64)`. -/
noncomputable def step : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 64)

/-- Half a step: `2^(1/128)`. -/
noncomputable def halfStep : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 128)

/-- The sign as a real number. -/
def sgn (s : Bool) : ℝ := if s then -1 else 1

/-- The real number that a value denotes: `0`, or `±2^(e/64)`. -/
noncomputable def Val.toReal : Val → ℝ
  | .zero => 0
  | .nz s e => sgn s * (2 : ℝ) ^ ((e : ℝ) / 64)

theorem step_pos : 0 < step := rpow_pos_of_pos (by norm_num) _

theorem halfStep_pos : 0 < halfStep := rpow_pos_of_pos (by norm_num) _

theorem step_pow : step ^ 64 = 2 := by
  rw [step, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num

theorem halfStep_sq : halfStep ^ 2 = step := by
  rw [halfStep, step, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num

theorem one_lt_step : 1 < step := one_lt_rpow (by norm_num) (by norm_num)

theorem one_lt_halfStep : 1 < halfStep := one_lt_rpow (by norm_num) (by norm_num)

theorem halfStep_inv_lt_one : halfStep⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_halfStep

/-- Half a step is a relative change below `0.55 %`: `2^(1/128) < 1.0055`. -/
theorem halfStep_lt : halfStep < 1.0055 := by
  have h : halfStep ^ 128 = 2 := by
    rw [halfStep, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  by_contra hc
  push_neg at hc
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.0055) hc 128
  rw [h] at this
  norm_num at this

/-- `2^(e/64)` is the integer power `step^e`. -/
theorem rpow_eq_zpow (e : ℤ) : (2 : ℝ) ^ ((e : ℝ) / 64) = step ^ e := by
  rw [step, ← rpow_intCast, ← rpow_mul (by norm_num)]
  congr 1; ring

theorem toReal_nz (s : Bool) (e : ℤ) : (Val.nz s e).toReal = sgn s * step ^ e := by
  rw [Val.toReal, rpow_eq_zpow]

theorem sgn_xor (a b : Bool) : sgn (a != b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

theorem sgn_not (a : Bool) : sgn (!a) = -sgn a := by cases a <;> simp [sgn]

theorem sgn_mul_self (a : Bool) : sgn a * sgn a = 1 := by cases a <;> simp [sgn]

/-! ## The exact operations -/

/-- The product is exact: a value that the model returns denotes the product. -/
theorem mul_exact {a b c : Val} (h : mul a b = .ok c) : c.toReal = a.toReal * b.toReal := by
  cases a with
  | zero => simp only [mul] at h; cases Res.ok.inj h; simp [Val.toReal]
  | nz sa ea =>
    cases b with
    | zero => simp only [mul] at h; cases Res.ok.inj h; simp [Val.toReal]
    | nz sb eb =>
      obtain ⟨rfl, -, -⟩ := fit_ok h
      rw [toReal_nz, toReal_nz, toReal_nz, sgn_xor, zpow_add₀ step_pos.ne']
      ring

/-- The quotient is exact: a value that the model returns denotes the quotient. The model
returns no value for a zero divisor (`div_divByZero_iff`). -/
theorem div_exact {a b c : Val} (h : div a b = .ok c) : c.toReal = a.toReal / b.toReal := by
  cases b with
  | zero => cases a <;> simp [div] at h
  | nz sb eb =>
    cases a with
    | zero => simp only [div] at h; cases Res.ok.inj h; simp [Val.toReal]
    | nz sa ea =>
      obtain ⟨rfl, -, -⟩ := fit_ok h
      rw [toReal_nz, toReal_nz, toReal_nz, sgn_xor, zpow_sub₀ step_pos.ne']
      have hi : (sgn sb)⁻¹ = sgn sb := by cases sb <;> norm_num [sgn]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, hi]; ring

/-- The negation is exact. -/
theorem neg_exact (a : Val) : (neg a).toReal = -a.toReal := by
  cases a with
  | zero => simp [neg, Val.toReal]
  | nz s e => rw [neg, toReal_nz, toReal_nz, sgn_not]; ring

/-! ## The tables over ℝ -/

/-- `step` scaled by the denominator of the enclosure. -/
noncomputable def scaled : ℝ := step * (rootD : ℝ)

theorem rootD_pos : (0 : ℝ) < (rootD : ℝ) := by
  have : 0 < rootD := by decide
  exact_mod_cast this

theorem scaled_pos : 0 < scaled := mul_pos step_pos rootD_pos

/-- `rootL / 2^96 ≤ 2^(1/64) ≤ rootH / 2^96`, with the denominator multiplied out. -/
theorem scaled_bounds : (rootL : ℝ) ≤ scaled ∧ scaled ≤ (rootH : ℝ) := by
  obtain ⟨h1, h2, -⟩ := root_enclosure
  have e : scaled ^ 64 = 2 * (rootD : ℝ) ^ 64 := by rw [scaled, mul_pow, step_pow]
  have h1' : (rootL : ℝ) ^ 64 ≤ scaled ^ 64 := by rw [e]; exact_mod_cast h1
  have h2' : scaled ^ 64 ≤ (rootH : ℝ) ^ 64 := by rw [e]; exact_mod_cast h2
  exact ⟨(pow_le_pow_iff_left₀ (Nat.cast_nonneg _) scaled_pos.le (by norm_num)).1 h1',
    (pow_le_pow_iff_left₀ scaled_pos.le (Nat.cast_nonneg _) (by norm_num)).1 h2'⟩

theorem rootD_le_rootL : (rootD : ℝ) ≤ (rootL : ℝ) := by
  exact_mod_cast root_enclosure.2.2

/-- A pair `(d, T)` that passes `addOk`: `step^(2T - 1) ≤ (1 + step^(-d))^2 ≤ step^(2T + 1)`,
with the negative powers multiplied out. -/
theorem addOk_real {d T : ℕ} (h : addOk d T = true) :
    step ^ (2 * T + 2 * d) ≤ step * (step ^ d + 1) ^ 2 ∧
      (step ^ d + 1) ^ 2 ≤ step ^ (2 * T + 1 + 2 * d) := by
  simp only [addOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (rootH : ℝ) ^ (2 * T + 2 * d) * (rootD : ℝ) ^ (1 + 2 * d) ≤
      (rootL : ℝ) * ((rootL : ℝ) ^ d + (rootD : ℝ) ^ d) ^ 2 * (rootD : ℝ) ^ (2 * T + 2 * d) := by
    exact_mod_cast h1
  have h2' : ((rootH : ℝ) ^ d + (rootD : ℝ) ^ d) ^ 2 * (rootD : ℝ) ^ (2 * T + 1 + 2 * d) ≤
      (rootL : ℝ) ^ (2 * T + 1 + 2 * d) * (rootD : ℝ) ^ (2 * d) := by
    exact_mod_cast h2
  obtain ⟨hl, hh⟩ := scaled_bounds
  have hD := rootD_pos
  have hS := scaled_pos
  have hL : (0 : ℝ) ≤ (rootL : ℝ) := Nat.cast_nonneg _
  have hH : (0 : ℝ) ≤ (rootH : ℝ) := Nat.cast_nonneg _
  constructor
  · have k : scaled ^ (2 * T + 2 * d) * (rootD : ℝ) ^ (1 + 2 * d) ≤
        scaled * (scaled ^ d + (rootD : ℝ) ^ d) ^ 2 * (rootD : ℝ) ^ (2 * T + 2 * d) :=
      calc scaled ^ (2 * T + 2 * d) * (rootD : ℝ) ^ (1 + 2 * d)
          ≤ (rootH : ℝ) ^ (2 * T + 2 * d) * (rootD : ℝ) ^ (1 + 2 * d) := by gcongr
        _ ≤ _ := h1'
        _ ≤ _ := by gcongr
    have hK : (0 : ℝ) < (rootD : ℝ) ^ (2 * T + 2 * d) * (rootD : ℝ) ^ (1 + 2 * d) := by positivity
    refine le_of_mul_le_mul_right ?_ hK
    calc step ^ (2 * T + 2 * d) * ((rootD : ℝ) ^ (2 * T + 2 * d) * (rootD : ℝ) ^ (1 + 2 * d))
        = scaled ^ (2 * T + 2 * d) * (rootD : ℝ) ^ (1 + 2 * d) := by rw [scaled]; ring
      _ ≤ _ := k
      _ = _ := by rw [scaled]; ring
  · have k : (scaled ^ d + (rootD : ℝ) ^ d) ^ 2 * (rootD : ℝ) ^ (2 * T + 1 + 2 * d) ≤
        scaled ^ (2 * T + 1 + 2 * d) * (rootD : ℝ) ^ (2 * d) :=
      calc (scaled ^ d + (rootD : ℝ) ^ d) ^ 2 * (rootD : ℝ) ^ (2 * T + 1 + 2 * d)
          ≤ ((rootH : ℝ) ^ d + (rootD : ℝ) ^ d) ^ 2 * (rootD : ℝ) ^ (2 * T + 1 + 2 * d) := by gcongr
        _ ≤ _ := h2'
        _ ≤ _ := by gcongr
    have hK : (0 : ℝ) < (rootD : ℝ) ^ (2 * T + 1 + 2 * d) * (rootD : ℝ) ^ (2 * d) := by positivity
    refine le_of_mul_le_mul_right ?_ hK
    calc (step ^ d + 1) ^ 2 * ((rootD : ℝ) ^ (2 * T + 1 + 2 * d) * (rootD : ℝ) ^ (2 * d))
        = (scaled ^ d + (rootD : ℝ) ^ d) ^ 2 * (rootD : ℝ) ^ (2 * T + 1 + 2 * d) := by
          rw [scaled]; ring
      _ ≤ _ := k
      _ = _ := by rw [scaled]; ring

theorem cast_sub_pow_L (d : ℕ) :
    ((rootL ^ d - rootD ^ d : ℕ) : ℝ) = (rootL : ℝ) ^ d - (rootD : ℝ) ^ d := by
  rw [Nat.cast_sub (Nat.pow_le_pow_left root_enclosure.2.2 d)]; push_cast; rfl

theorem cast_sub_pow_H (d : ℕ) :
    ((rootH ^ d - rootD ^ d : ℕ) : ℝ) = (rootH : ℝ) ^ d - (rootD : ℝ) ^ d := by
  have : rootD ≤ rootH := le_trans root_enclosure.2.2 (Nat.le_succ _)
  rw [Nat.cast_sub (Nat.pow_le_pow_left this d)]; push_cast; rfl

/-- A pair `(d, U)` that passes `subOk`: `step^(-2U - 1) ≤ (1 - step^(-d))^2 ≤ step^(-2U + 1)`,
with the negative powers multiplied out. -/
theorem subOk_real {d U : ℕ} (h : subOk d U = true) :
    step ^ (2 * d) ≤ step ^ (2 * U + 1) * (step ^ d - 1) ^ 2 ∧
      step ^ (2 * U) * (step ^ d - 1) ^ 2 ≤ step ^ (2 * d + 1) := by
  simp only [subOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (rootH : ℝ) ^ (2 * d) * (rootD : ℝ) ^ (2 * U + 1) ≤
      (rootL : ℝ) ^ (2 * U + 1) * ((rootL : ℝ) ^ d - (rootD : ℝ) ^ d) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    simpa only [Nat.cast_mul, Nat.cast_pow, cast_sub_pow_L] using this
  have h2' : (rootH : ℝ) ^ (2 * U) * ((rootH : ℝ) ^ d - (rootD : ℝ) ^ d) ^ 2 *
      (rootD : ℝ) ^ (2 * d + 1) ≤
      (rootL : ℝ) ^ (2 * d + 1) * (rootD : ℝ) ^ (2 * U) * (rootD : ℝ) ^ (2 * d) := by
    have := (Nat.cast_le (α := ℝ)).2 h2
    simpa only [Nat.cast_mul, Nat.cast_pow, cast_sub_pow_H] using this
  obtain ⟨hl, hh⟩ := scaled_bounds
  have hD := rootD_pos
  have hS := scaled_pos
  have hL : (0 : ℝ) ≤ (rootL : ℝ) := Nat.cast_nonneg _
  have hLd : (0 : ℝ) ≤ (rootL : ℝ) ^ d - (rootD : ℝ) ^ d :=
    sub_nonneg.2 (pow_le_pow_left₀ hD.le rootD_le_rootL d)
  have hSd : (0 : ℝ) ≤ scaled ^ d - (rootD : ℝ) ^ d :=
    le_trans hLd (sub_le_sub_right (pow_le_pow_left₀ hL hl d) _)
  constructor
  · have k : scaled ^ (2 * d) * (rootD : ℝ) ^ (2 * U + 1) ≤
        scaled ^ (2 * U + 1) * (scaled ^ d - (rootD : ℝ) ^ d) ^ 2 :=
      calc scaled ^ (2 * d) * (rootD : ℝ) ^ (2 * U + 1)
          ≤ (rootH : ℝ) ^ (2 * d) * (rootD : ℝ) ^ (2 * U + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS.le hh _) (by positivity)
        _ ≤ _ := h1'
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hL hl _)
            (pow_le_pow_left₀ hLd (sub_le_sub_right (pow_le_pow_left₀ hL hl d) _) 2)
            (sq_nonneg _) (by positivity)
    have hK : (0 : ℝ) < (rootD : ℝ) ^ (2 * d) * (rootD : ℝ) ^ (2 * U + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hK
    calc step ^ (2 * d) * ((rootD : ℝ) ^ (2 * d) * (rootD : ℝ) ^ (2 * U + 1))
        = scaled ^ (2 * d) * (rootD : ℝ) ^ (2 * U + 1) := by rw [scaled]; ring
      _ ≤ _ := k
      _ = _ := by rw [scaled]; ring
  · have k : scaled ^ (2 * U) * (scaled ^ d - (rootD : ℝ) ^ d) ^ 2 * (rootD : ℝ) ^ (2 * d + 1) ≤
        scaled ^ (2 * d + 1) * (rootD : ℝ) ^ (2 * U) * (rootD : ℝ) ^ (2 * d) :=
      calc scaled ^ (2 * U) * (scaled ^ d - (rootD : ℝ) ^ d) ^ 2 * (rootD : ℝ) ^ (2 * d + 1)
          ≤ (rootH : ℝ) ^ (2 * U) * ((rootH : ℝ) ^ d - (rootD : ℝ) ^ d) ^ 2 *
              (rootD : ℝ) ^ (2 * d + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hS.le hh _)
              (pow_le_pow_left₀ hSd (sub_le_sub_right (pow_le_pow_left₀ hS.le hh d) _) 2)
              (sq_nonneg _) (by positivity)) (by positivity)
        _ ≤ _ := h2'
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hL hl _) (by positivity)) (by positivity)
    have hK : (0 : ℝ) < (rootD : ℝ) ^ (2 * U) * (rootD : ℝ) ^ (2 * d) * (rootD : ℝ) ^ (2 * d + 1) := by
      positivity
    refine le_of_mul_le_mul_right ?_ hK
    calc step ^ (2 * U) * (step ^ d - 1) ^ 2 *
          ((rootD : ℝ) ^ (2 * U) * (rootD : ℝ) ^ (2 * d) * (rootD : ℝ) ^ (2 * d + 1))
        = scaled ^ (2 * U) * (scaled ^ d - (rootD : ℝ) ^ d) ^ 2 * (rootD : ℝ) ^ (2 * d + 1) := by
          rw [scaled]; ring
      _ ≤ _ := k
      _ = _ := by rw [scaled]; ring

/-- Every entry that the sum reads, at every difference `d` (the entries of `addTable`, and
`0` beyond it), satisfies `step^(2T - 1) ≤ (1 + step^(-d))^2 ≤ step^(2T + 1)` for
`T = addTable.getD d 0`, with the negative powers multiplied out. Read in logarithms, `T` is an
integer nearest to `64 · log2 (1 + 2^(-d/64))`; that reading is not stated in Lean. -/
theorem add_cert (d : ℕ) :
    step ^ (2 * addTable.getD d 0 + 2 * d) ≤ step * (step ^ d + 1) ^ 2 ∧
      (step ^ d + 1) ^ 2 ≤ step ^ (2 * addTable.getD d 0 + 1 + 2 * d) := by
  by_cases hd : d < tableLen
  · exact addOk_real (addOk_entry d hd)
  · have h0 : addTable.getD d 0 = 0 :=
      List.getD_eq_default _ _ (by rw [table_lengths.1]; omega)
    rw [h0]
    have c := (addOk_real (addOk_entry 483 (by decide))).2
    rw [table_last.1] at c
    obtain ⟨k, rfl⟩ : ∃ k, d = 483 + k := ⟨d - 483, by simp only [tableLen] at hd; omega⟩
    have hk : 1 ≤ step ^ k := one_le_pow₀ one_lt_step.le
    have hx : 0 < step ^ (483 + k) := pow_pos step_pos _
    constructor
    · calc step ^ (2 * 0 + 2 * (483 + k)) = (step ^ (483 + k)) ^ 2 := by ring
        _ ≤ (step ^ (483 + k) + 1) ^ 2 :=
            pow_le_pow_left₀ hx.le (le_add_of_nonneg_right zero_le_one) 2
        _ ≤ step * (step ^ (483 + k) + 1) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) one_lt_step.le
    · have : step ^ (483 + k) + 1 ≤ step ^ k * (step ^ 483 + 1) := by
        rw [pow_add, show step ^ k * (step ^ 483 + 1) = step ^ 483 * step ^ k + step ^ k by ring]
        exact add_le_add le_rfl hk
      calc (step ^ (483 + k) + 1) ^ 2 ≤ (step ^ k * (step ^ 483 + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) this 2
        _ = (step ^ k) ^ 2 * (step ^ 483 + 1) ^ 2 := by ring
        _ ≤ (step ^ k) ^ 2 * step ^ (2 * 0 + 1 + 2 * 483) :=
            mul_le_mul_of_nonneg_left c (sq_nonneg _)
        _ = step ^ (2 * 0 + 1 + 2 * (483 + k)) := by ring

/-- Every entry that the difference reads, at every `d ≥ 1` (the entries of `subTable`, and
`0` beyond it), satisfies `step^(-2U - 1) ≤ (1 - step^(-d))^2 ≤ step^(-2U + 1)` for
`U = subTable.getD d 0`, with the negative powers multiplied out. Read in logarithms, `U` is an
integer nearest to `-64 · log2 (1 - 2^(-d/64))`; that reading is not stated in Lean. -/
theorem sub_cert (d : ℕ) (hd0 : 0 < d) :
    step ^ (2 * d) ≤ step ^ (2 * subTable.getD d 0 + 1) * (step ^ d - 1) ^ 2 ∧
      step ^ (2 * subTable.getD d 0) * (step ^ d - 1) ^ 2 ≤ step ^ (2 * d + 1) := by
  by_cases hd : d < tableLen
  · exact subOk_real (subOk_entry d hd0 hd)
  · have h0 : subTable.getD d 0 = 0 :=
      List.getD_eq_default _ _ (by rw [table_lengths.2]; omega)
    rw [h0]
    have c := (subOk_real (subOk_entry 483 (by decide) (by decide))).1
    rw [table_last.2] at c
    obtain ⟨k, rfl⟩ : ∃ k, d = 483 + k := ⟨d - 483, by simp only [tableLen] at hd; omega⟩
    have hk : 1 ≤ step ^ k := one_le_pow₀ one_lt_step.le
    have h483 : 1 ≤ step ^ 483 := one_le_pow₀ one_lt_step.le
    have hx : 1 ≤ step ^ (483 + k) := one_le_pow₀ one_lt_step.le
    constructor
    · have : step ^ k * (step ^ 483 - 1) ≤ step ^ (483 + k) - 1 := by
        rw [pow_add, show step ^ 483 * step ^ k - 1 =
          step ^ k * (step ^ 483 - 1) + (step ^ k - 1) by ring]
        exact le_add_of_nonneg_right (sub_nonneg.2 hk)
      calc step ^ (2 * (483 + k)) = (step ^ k) ^ 2 * step ^ (2 * 483) := by ring
        _ ≤ (step ^ k) ^ 2 * (step ^ (2 * 0 + 1) * (step ^ 483 - 1) ^ 2) :=
            mul_le_mul_of_nonneg_left c (sq_nonneg _)
        _ = step ^ (2 * 0 + 1) * (step ^ k * (step ^ 483 - 1)) ^ 2 := by ring
        _ ≤ step ^ (2 * 0 + 1) * (step ^ (483 + k) - 1) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) this 2)
              (pow_pos step_pos _).le
    · calc step ^ (2 * 0) * (step ^ (483 + k) - 1) ^ 2 = (step ^ (483 + k) - 1) ^ 2 := by ring
        _ ≤ (step ^ (483 + k)) ^ 2 :=
            pow_le_pow_left₀ (sub_nonneg.2 hx) (sub_le_self _ zero_le_one) 2
        _ ≤ (step ^ (483 + k)) ^ 2 * step := le_mul_of_one_le_right (sq_nonneg _) one_lt_step.le
        _ = step ^ (2 * (483 + k) + 1) := by ring

/-- For non-negative `x` and `y`, `x^2 ≤ y^2` gives `x ≤ y`. -/
theorem le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  push_neg at hc
  nlinarith

/-! ## The sum -/

/-- The sum of `step^e` and `step^(e - d)` against `step^(e + T)`, `T` the table entry. -/
theorem add_same (e : ℤ) (d : ℕ) :
    halfStep⁻¹ * (step ^ e + step ^ (e - (d : ℤ))) ≤ step ^ (e + (addTable.getD d 0 : ℕ)) ∧
      step ^ (e + (addTable.getD d 0 : ℕ)) ≤ halfStep * (step ^ e + step ^ (e - (d : ℤ))) := by
  obtain ⟨c1, c2⟩ := add_cert d
  generalize addTable.getD d 0 = T at c1 c2 ⊢
  rw [zpow_add₀ step_pos.ne', zpow_sub₀ step_pos.ne', zpow_natCast, zpow_natCast]
  have hP : 0 < step ^ e := zpow_pos step_pos e
  have hx : 0 < step ^ d := pow_pos step_pos d
  have hy : 0 < step ^ T := pow_pos step_pos T
  have hh := halfStep_pos
  have hsq := halfStep_sq
  generalize step ^ e = P at hP ⊢
  have e1 : step ^ (2 * T + 2 * d) = (step ^ T * step ^ d) ^ 2 := by ring
  have e2 : step ^ (2 * T + 1 + 2 * d) = step * (step ^ T * step ^ d) ^ 2 := by ring
  rw [e1] at c1
  rw [e2] at c2
  generalize step ^ d = x at hx c1 c2 ⊢
  generalize step ^ T = y at hy c1 c2 ⊢
  rw [← hsq] at c1 c2
  have k1 : y * x ≤ halfStep * (x + 1) :=
    le_of_sq_le (by positivity) (by nlinarith)
  have k2 : x + 1 ≤ halfStep * (y * x) :=
    le_of_sq_le (by positivity) (by nlinarith)
  have hsum : P + P / x = P * ((x + 1) / x) := by field_simp
  rw [hsum, inv_mul_le_iff₀ hh]
  have q1 : (x + 1) / x ≤ halfStep * y := by rw [div_le_iff₀ hx]; linarith
  have q2 : y ≤ halfStep * ((x + 1) / x) := by
    rw [← mul_div_assoc, le_div_iff₀ hx]; exact k1
  constructor
  · calc P * ((x + 1) / x) ≤ P * (halfStep * y) := mul_le_mul_of_nonneg_left q1 hP.le
      _ = halfStep * (P * y) := by ring
  · calc P * y ≤ P * (halfStep * ((x + 1) / x)) := mul_le_mul_of_nonneg_left q2 hP.le
      _ = halfStep * (P * ((x + 1) / x)) := by ring

/-- The difference of `step^e` and `step^(e - d)`, `d ≥ 1`, against `step^(e - U)`, `U` the
table entry. -/
theorem sub_same (e : ℤ) (d : ℕ) (hd : 0 < d) :
    halfStep⁻¹ * (step ^ e - step ^ (e - (d : ℤ))) ≤ step ^ (e - (subTable.getD d 0 : ℕ)) ∧
      step ^ (e - (subTable.getD d 0 : ℕ)) ≤ halfStep * (step ^ e - step ^ (e - (d : ℤ))) := by
  obtain ⟨c1, c2⟩ := sub_cert d hd
  generalize subTable.getD d 0 = U at c1 c2 ⊢
  rw [zpow_sub₀ step_pos.ne', zpow_sub₀ step_pos.ne', zpow_natCast, zpow_natCast]
  have hP : 0 < step ^ e := zpow_pos step_pos e
  have hx : 1 < step ^ d := one_lt_pow₀ one_lt_step (by omega)
  have hy : 0 < step ^ U := pow_pos step_pos U
  have hh := halfStep_pos
  have hsq := halfStep_sq
  generalize step ^ e = P at hP ⊢
  have e1 : step ^ (2 * d) = (step ^ d) ^ 2 := by ring
  have e2 : step ^ (2 * U + 1) = step * (step ^ U) ^ 2 := by ring
  have e3 : step ^ (2 * U) = (step ^ U) ^ 2 := by ring
  have e4 : step ^ (2 * d + 1) = step * (step ^ d) ^ 2 := by ring
  rw [e1, e2] at c1
  rw [e3, e4] at c2
  generalize step ^ d = x at hx c1 c2 ⊢
  generalize step ^ U = y at hy c1 c2 ⊢
  rw [← hsq] at c1 c2
  have hx0 : 0 < x := by linarith
  have k1 : x ≤ halfStep * (y * (x - 1)) :=
    le_of_sq_le (mul_nonneg hh.le (mul_nonneg hy.le (by linarith))) (by nlinarith)
  have k2 : y * (x - 1) ≤ halfStep * x :=
    le_of_sq_le (by positivity) (by nlinarith)
  have hdiff : P - P / x = P * ((x - 1) / x) := by field_simp
  rw [hdiff, inv_mul_le_iff₀ hh]
  have q1 : (x - 1) / x ≤ halfStep * (1 / y) := by
    rw [div_le_iff₀ hx0, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hy]; linarith
  have q2 : 1 / y ≤ halfStep * ((x - 1) / x) := by
    rw [div_le_iff₀ hy, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hx0]; linarith
  constructor
  · calc P * ((x - 1) / x) ≤ P * (halfStep * (1 / y)) := mul_le_mul_of_nonneg_left q1 hP.le
      _ = halfStep * (P / y) := by ring
  · calc P / y = P * (1 / y) := by ring
      _ ≤ P * (halfStep * ((x - 1) / x)) := mul_le_mul_of_nonneg_left q2 hP.le
      _ = halfStep * (P * ((x - 1) / x)) := by ring

/-- The sum of two non-zero values, the second `d ≥ 0` steps below the first. -/
theorem add_error_aux (sa sb : Bool) (e : ℤ) (d : ℕ) {c : Val}
    (h : add (.nz sa e) (.nz sb (e - d)) = .ok c) :
    ∃ r, halfStep⁻¹ ≤ r ∧ r ≤ halfStep ∧
      c.toReal = r * ((Val.nz sa e).toReal + (Val.nz sb (e - d)).toReal) := by
  have hd : (e - (e - (d : ℤ))).natAbs = d := by omega
  have hlt : ¬ e < e - (d : ℤ) := by omega
  simp only [add, hd, if_neg hlt] at h
  rw [toReal_nz, toReal_nz]
  have hP : 0 < step ^ e := zpow_pos step_pos e
  have hQ : 0 < step ^ (e - (d : ℤ)) := zpow_pos step_pos _
  by_cases hs : sa = sb
  · subst hs
    rw [if_pos rfl] at h
    obtain ⟨rfl, -, -⟩ := fit_ok h
    obtain ⟨b1, b2⟩ := add_same e d
    have hX : 0 < step ^ e + step ^ (e - (d : ℤ)) := add_pos hP hQ
    refine ⟨step ^ (e + (addTable.getD d 0 : ℕ)) / (step ^ e + step ^ (e - (d : ℤ))), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hX]; exact b1
    · rw [div_le_iff₀ hX]; exact b2
    · rw [toReal_nz, div_mul_eq_mul_div, eq_div_iff hX.ne']; ring
  · rw [if_neg hs] at h
    have hsb : sgn sb = -sgn sa := by cases sa <;> cases sb <;> simp_all [sgn]
    by_cases h0 : d = 0
    · subst h0
      rw [if_pos rfl] at h
      cases Res.ok.inj h
      refine ⟨1, halfStep_inv_lt_one.le, one_lt_halfStep.le, ?_⟩
      simp only [Val.toReal, Nat.cast_zero, sub_zero, hsb]; ring
    · rw [if_neg h0] at h
      obtain ⟨rfl, -, -⟩ := fit_ok h
      obtain ⟨b1, b2⟩ := sub_same e d (by omega)
      have hX : 0 < step ^ e - step ^ (e - (d : ℤ)) := by
        rw [sub_pos, zpow_sub₀ step_pos.ne', zpow_natCast]
        exact div_lt_self hP (one_lt_pow₀ one_lt_step h0)
      refine ⟨step ^ (e - (subTable.getD d 0 : ℕ)) / (step ^ e - step ^ (e - (d : ℤ))), ?_, ?_, ?_⟩
      · rw [le_div_iff₀ hX]; exact b1
      · rw [div_le_iff₀ hX]; exact b2
      · rw [toReal_nz, hsb, div_mul_eq_mul_div, eq_div_iff hX.ne']; ring

/-- The sum is within half a step: a value `c` that the model returns for `a + b` is
`r · (a + b)` over ℝ with `2^(-1/128) ≤ r ≤ 2^(1/128)`. -/
theorem add_error {a b c : Val} (h : add a b = .ok c) :
    ∃ r, halfStep⁻¹ ≤ r ∧ r ≤ halfStep ∧ c.toReal = r * (a.toReal + b.toReal) := by
  cases a with
  | zero =>
    simp only [add] at h; cases Res.ok.inj h
    exact ⟨1, halfStep_inv_lt_one.le, one_lt_halfStep.le, by simp [Val.toReal]⟩
  | nz sa ea =>
    cases b with
    | zero =>
      simp only [add] at h; cases Res.ok.inj h
      exact ⟨1, halfStep_inv_lt_one.le, one_lt_halfStep.le, by simp [Val.toReal]⟩
    | nz sb eb =>
      by_cases hle : eb ≤ ea
      · obtain ⟨d, rfl⟩ : ∃ d : ℕ, eb = ea - d := ⟨(ea - eb).toNat, by omega⟩
        exact add_error_aux sa sb ea d h
      · obtain ⟨d, rfl⟩ : ∃ d : ℕ, ea = eb - d := ⟨(eb - ea).toNat, by omega⟩
        rw [add_comm] at h
        obtain ⟨r, h1, h2, h3⟩ := add_error_aux sb sa eb d h
        exact ⟨r, h1, h2, by rw [h3]; ring⟩

/-- The difference is within half a step. -/
theorem sub_error {a b c : Val} (h : sub a b = .ok c) :
    ∃ r, halfStep⁻¹ ≤ r ∧ r ≤ halfStep ∧ c.toReal = r * (a.toReal - b.toReal) := by
  obtain ⟨r, h1, h2, h3⟩ := add_error (show add a (neg b) = .ok c from h)
  exact ⟨r, h1, h2, by rw [h3, neg_exact]; ring⟩

/-! ## The kernels -/

theorem prod_fold (xs : List Val) : ∀ (a c : Val),
    xs.foldl (fun acc x => Res.bind₂ mul acc (.ok x)) (.ok a) = .ok c →
      c.toReal = a.toReal * (xs.map Val.toReal).prod := by
  induction xs with
  | nil => intro a c h; cases Res.ok.inj h; simp
  | cons x xs ih =>
    intro a c h
    rw [List.foldl_cons] at h
    obtain ⟨a', ha'⟩ := fold_ok mul xs _ c h
    rw [ha'] at h
    have hm : mul a x = .ok a' := ha'
    rw [ih a' c h, mul_exact hm, List.map_cons, List.prod_cons]; ring

/-- A product of a list is exact: a value that the model returns denotes the product of what
the factors denote. No rounding occurs, whatever the length. -/
theorem prod_exact {xs : List Val} {c : Val} (h : prod xs = .ok c) :
    c.toReal = (xs.map Val.toReal).prod := by
  have := prod_fold xs (.nz false 0) c h
  rw [this, toReal_nz]; simp [sgn]

theorem toReal_nonneg {a : Val} (ha : a.NonNeg) : 0 ≤ a.toReal := by
  cases a with
  | zero => simp [Val.toReal]
  | nz s e =>
    simp only [Val.NonNeg] at ha
    subst ha
    rw [toReal_nz, sgn, if_neg (by simp), one_mul]
    exact (zpow_pos step_pos e).le

theorem sum_fold (xs : List Val) : ∀ (a c : Val) (A : ℝ) (k : ℕ), a.NonNeg →
    (∀ x ∈ xs, x.NonNeg) → 0 ≤ A → halfStep⁻¹ ^ k * A ≤ a.toReal → a.toReal ≤ halfStep ^ k * A →
    xs.foldl (fun acc x => Res.bind₂ add acc (.ok x)) (.ok a) = .ok c →
      halfStep⁻¹ ^ (k + xs.length) * (A + (xs.map Val.toReal).sum) ≤ c.toReal ∧
        c.toReal ≤ halfStep ^ (k + xs.length) * (A + (xs.map Val.toReal).sum) := by
  induction xs with
  | nil =>
    intro a c A k _ _ _ h1 h2 h
    cases Res.ok.inj h
    simp only [List.length_nil, Nat.add_zero, List.map_nil, List.sum_nil, add_zero]
    exact ⟨h1, h2⟩
  | cons x xs ih =>
    intro a c A k ha hx hA h1 h2 h
    rw [List.foldl_cons] at h
    obtain ⟨a', ha'⟩ := fold_ok add xs _ c h
    rw [ha'] at h
    have hadd : add a x = .ok a' := ha'
    have hxn : x.NonNeg := hx x (List.mem_cons_self ..)
    obtain ⟨r, r1, r2, r3⟩ := add_error hadd
    have ha0 := toReal_nonneg ha
    have hx0 := toReal_nonneg hxn
    have hi0 : 0 < halfStep⁻¹ := inv_pos.2 halfStep_pos
    have hi1 : halfStep⁻¹ ^ k ≤ 1 := pow_le_one₀ hi0.le halfStep_inv_lt_one.le
    have hi2 : 1 ≤ halfStep ^ k := one_le_pow₀ one_lt_halfStep.le
    have lo : halfStep⁻¹ ^ (k + 1) * (A + x.toReal) ≤ a'.toReal := by
      rw [r3, pow_succ]
      calc halfStep⁻¹ ^ k * halfStep⁻¹ * (A + x.toReal)
          = halfStep⁻¹ * (halfStep⁻¹ ^ k * A + halfStep⁻¹ ^ k * x.toReal) := by ring
        _ ≤ halfStep⁻¹ * (a.toReal + x.toReal) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_of_le_one_left hx0 hi1)) hi0.le
        _ ≤ r * (a.toReal + x.toReal) := mul_le_mul_of_nonneg_right r1 (by linarith)
    have hi : a'.toReal ≤ halfStep ^ (k + 1) * (A + x.toReal) := by
      rw [r3, pow_succ]
      calc r * (a.toReal + x.toReal) ≤ halfStep * (a.toReal + x.toReal) :=
            mul_le_mul_of_nonneg_right r2 (by linarith)
        _ ≤ halfStep * (halfStep ^ k * A + halfStep ^ k * x.toReal) :=
            mul_le_mul_of_nonneg_left (add_le_add h2 (le_mul_of_one_le_left hx0 hi2))
              halfStep_pos.le
        _ = halfStep ^ k * halfStep * (A + x.toReal) := by ring
    have key := ih a' c (A + x.toReal) (k + 1) (add_nonNeg ha hxn hadd)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (by linarith) lo hi h
    have e1 : k + 1 + xs.length = k + (x :: xs).length := by rw [List.length_cons]; omega
    have e2 : A + x.toReal + (xs.map Val.toReal).sum = A + ((x :: xs).map Val.toReal).sum := by
      rw [List.map_cons, List.sum_cons]; ring
    rw [e1, e2] at key
    exact key

/-- A sum of `n` non-negative values from the left is within `n - 1` half steps: a value `c`
that the model returns satisfies `2^(-(n-1)/128) · S ≤ c ≤ 2^((n-1)/128) · S` over ℝ, with `S`
the exact sum of what the terms denote. (The bound is not shown to be reached.) -/
theorem sum_error {xs : List Val} {c : Val} (hx : ∀ x ∈ xs, x.NonNeg) (h : sum xs = .ok c) :
    halfStep⁻¹ ^ (xs.length - 1) * (xs.map Val.toReal).sum ≤ c.toReal ∧
      c.toReal ≤ halfStep ^ (xs.length - 1) * (xs.map Val.toReal).sum := by
  cases xs with
  | nil => cases Res.ok.inj h; simp [Val.toReal]
  | cons x xs =>
    have hxn : x.NonNeg := hx x (List.mem_cons_self ..)
    have h' : xs.foldl (fun acc x => Res.bind₂ add acc (.ok x)) (.ok x) = .ok c := by
      have h0 := h
      rw [sum, List.foldl_cons] at h0
      have e0 : Res.bind₂ add (.ok .zero) (.ok x) = .ok x := by cases x <;> rfl
      rw [e0] at h0
      exact h0
    have key := sum_fold xs x c x.toReal 0 hxn (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (toReal_nonneg hxn) (by simp) (by simp) h'
    simpa [Nat.zero_add] using key

/-! ## Conversion from a rational -/

theorem two_zpow_le {z : ℤ} {A B : ℕ}
    (h : (if 0 ≤ z then decide (2 ^ z.toNat * B ≤ A) else decide (B ≤ 2 ^ (-z).toNat * A)) = true) :
    (2 : ℝ) ^ z * (B : ℝ) ≤ (A : ℝ) := by
  by_cases hz : 0 ≤ z
  · rw [if_pos hz, decide_eq_true_eq] at h
    have h' : (2 : ℝ) ^ z.toNat * (B : ℝ) ≤ (A : ℝ) := by exact_mod_cast h
    rwa [← zpow_natCast, Int.toNat_of_nonneg hz] at h'
  · rw [if_neg hz, decide_eq_true_eq] at h
    have h' : (B : ℝ) ≤ (2 : ℝ) ^ (-z).toNat * (A : ℝ) := by exact_mod_cast h
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg] at h'
    have hp : (0 : ℝ) < (2 : ℝ) ^ z := zpow_pos (by norm_num) z
    calc (2 : ℝ) ^ z * (B : ℝ) ≤ (2 : ℝ) ^ z * (((2 : ℝ) ^ z)⁻¹ * (A : ℝ)) :=
          mul_le_mul_of_nonneg_left h' hp.le
      _ = (A : ℝ) := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

theorem le_two_zpow {z : ℤ} {A B : ℕ}
    (h : (if 0 ≤ z then decide (A ≤ 2 ^ z.toNat * B) else decide (2 ^ (-z).toNat * A ≤ B)) = true) :
    (A : ℝ) ≤ (2 : ℝ) ^ z * (B : ℝ) := by
  by_cases hz : 0 ≤ z
  · rw [if_pos hz, decide_eq_true_eq] at h
    have h' : (A : ℝ) ≤ (2 : ℝ) ^ z.toNat * (B : ℝ) := by exact_mod_cast h
    rwa [← zpow_natCast, Int.toNat_of_nonneg hz] at h'
  · rw [if_neg hz, decide_eq_true_eq] at h
    have h' : (2 : ℝ) ^ (-z).toNat * (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg] at h'
    have hp : (0 : ℝ) < (2 : ℝ) ^ z := zpow_pos (by norm_num) z
    calc (A : ℝ) = (2 : ℝ) ^ z * (((2 : ℝ) ^ z)⁻¹ * (A : ℝ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
      _ ≤ (2 : ℝ) ^ z * (B : ℝ) := mul_le_mul_of_nonneg_left h' hp.le

/-- An exponent that passes `nearestExp p q` is within half a step of `p / q`:
`2^(-1/128) · 2^(e/64) ≤ p / q ≤ 2^(1/128) · 2^(e/64)`. -/
theorem nearestExp_real {p q : ℕ} {e : ℤ} (hp : 0 < p) (hq : 0 < q)
    (h : nearestExp p q e = true) :
    halfStep⁻¹ * step ^ e ≤ (p : ℝ) / q ∧ (p : ℝ) / q ≤ halfStep * step ^ e := by
  simp only [nearestExp, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have l := two_zpow_le h1
  have u := le_two_zpow h2
  push_cast at l u
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h128 : halfStep ^ 128 = 2 := by
    rw [halfStep, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  have h4 : step ^ 128 = (2 : ℝ) ^ (2 : ℤ) := by
    rw [show (128 : ℕ) = 64 * 2 from rfl, pow_mul, step_pow]; norm_num
  have s128 : (step ^ e) ^ 128 = (2 : ℝ) ^ (2 * e) := by
    rw [← zpow_natCast (step ^ e) 128, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h4,
      ← zpow_mul]
  have hq128 : (0 : ℝ) < (q : ℝ) ^ 128 := by
    generalize (128 : ℕ) = n
    exact pow_pos hq' n
  have n1 : 0 ≤ halfStep⁻¹ * step ^ e :=
    (mul_pos (inv_pos.2 halfStep_pos) (zpow_pos step_pos e)).le
  have n2 : 0 ≤ halfStep * step ^ e := (mul_pos halfStep_pos (zpow_pos step_pos e)).le
  have n3 : 0 ≤ (p : ℝ) / q := (div_pos hp' hq').le
  have lo : (halfStep⁻¹ * step ^ e) ^ 128 ≤ ((p : ℝ) / q) ^ 128 := by
    rw [mul_pow, inv_pow, h128, s128, div_pow, le_div_iff₀ hq128]
    have : (2 : ℝ)⁻¹ * 2 ^ (2 * e) = 2 ^ (2 * e - 1) := by
      rw [zpow_sub₀ (by norm_num), zpow_one]; ring
    rw [this]; exact l
  have hi : ((p : ℝ) / q) ^ 128 ≤ (halfStep * step ^ e) ^ 128 := by
    rw [mul_pow, h128, s128, div_pow, div_le_iff₀ hq128]
    have : (2 : ℝ) * 2 ^ (2 * e) = 2 ^ (2 * e + 1) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    rw [this]; exact u
  exact ⟨(pow_le_pow_iff_left₀ n1 n3 (by norm_num)).1 lo,
    (pow_le_pow_iff_left₀ n3 n2 (by norm_num)).1 hi⟩

/-- A value that `encode p q` returns is within half a step of `p / q`. -/
theorem encode_error {p q : ℕ} {c : Val} (h : encode p q = some (.ok c)) :
    halfStep⁻¹ * c.toReal ≤ (p : ℝ) / q ∧ (p : ℝ) / q ≤ halfStep * c.toReal := by
  obtain ⟨hp, hq, e, he, hr⟩ := encode_spec h
  obtain ⟨rfl, -, -⟩ := fit_ok hr.symm
  rw [toReal_nz, sgn, if_neg (by simp), one_mul]
  exact nearestExp_real hp hq he

end LogDomain
