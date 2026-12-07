import ExpF32.Atan2Bound
import F32Transcendentals.Hue

/-!
# The error bound of the hue kernel

`F32Transcendentals.Hue.cosProgram` and `sinProgram` (in `experiments/f32-transcendentals`)
compute `cos h` and `sin h` of the guarded angle `h = (10^-12 < a·a + b·b) ? atan2(b, a) : 0`.
This file composes the bounds of `atan2` (`ExpF32.Atan2Bound.atan2_value`), `cos` and `sin`
(`ExpF32.SinCosBound.cos_f32_error`, `sin_f32_error`) and `|cos s - cos t| ≤ |s - t|`:

**`hue_cos_error`**, **`hue_sin_error`**: for finite `a`, `b`, where the computed guard holds,
the program returns a finite `z` with `|z - cos θ| ≤ 18·u + 2^-149` (`sin θ` for the second),
absolute, `θ = Atan2Bound.theta b a`; where it does not, `z` is `1` (`0`) exactly. `18` is the
integer above `4.2 + π·4.1`.

The bounds of `cos` and `sin` assume `|h| ≤ π`. The angle is at most `fl(π)` in magnitude
(`atan2_value`), and `±fl(π)` are the only finite values in `(π, fl(π)]` in magnitude
(`flpi_bits`); at those two inputs the programs are evaluated by the kernel (`vals`) and
compared with `cos (±π)`, `sin (±π)` and `π` to 20 digits.
-/

set_option exponentiation.threshold 512

namespace ExpF32.HueBound

open Evidentc Evidentc.Binary32 Binary32Real F32Transcendentals ExpF32.Atan2Bound

set_option maxRecDepth 100000 in
/-- The literals of the guard and of a grey colour, and the programs at `0` and `±fl(π)`. -/
theorem vals : rne.ofDecimal 1 12 = 0x2B8CBCCC ∧ rne.ofDecimal 0 1 = 0x00000000 ∧
    SinCos.cosValue rne 0x00000000 = 0x3F800000 ∧ SinCos.sinValue rne 0x00000000 = 0x00000000 ∧
    SinCos.cosValue rne 0x40490FDB = 0xBF800000 ∧ SinCos.sinValue rne 0x40490FDB = 0xB3BBBD2E ∧
    SinCos.cosValue rne 0xC0490FDB = 0xBF800000 ∧ SinCos.sinValue rne 0xC0490FDB = 0x33BBBD2E := by
  decide +kernel

theorem negv : neg 0x3F800000 = 0xBF800000 ∧ neg 0x33BBBD2E = 0xB3BBBD2E ∧
    neg 0x40490FDB = 0xC0490FDB := by decide

/-- The guard fails when `a` and `b` are both zero. -/
theorem guard_ne {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true)
    (hg : lt 0x2B8CBCCC (add (mul a a) (mul b b)) = true) : ¬(toReal b = 0 ∧ toReal a = 0) := by
  rintro ⟨hb0, ha0⟩
  have thr : (0 : ℝ) < overflowThreshold := by unfold overflowThreshold; norm_num
  have z : ∀ c : BitVec 32, isFinite c = true → toReal c = 0 →
      isFinite (mul c c) = true ∧ toReal (mul c c) = 0 := fun c hc h0 => by
    obtain ⟨f, r⟩ := mul_err c c hc hc (by rw [h0]; simpa using thr)
    refine ⟨f, SinCosBound.toReal_eq_zero _ ?_⟩
    have := r.abs_sub_le
    rw [h0, mul_zero, sub_zero, abs_zero, mul_zero, zero_add] at this
    linarith [show (1 : ℝ) / 2 ^ 150 < 1 / 2 ^ 149 by norm_num]
  obtain ⟨f1, z1⟩ := z a ha ha0
  obtain ⟨f2, z2⟩ := z b hb hb0
  obtain ⟨f3, r3⟩ := SinCosBound.add_rel _ _ f1 f2 (by rw [z1, z2, add_zero, abs_zero]; exact thr)
  rw [z1, z2, add_zero, abs_zero, mul_zero, abs_nonpos_iff, sub_zero] at r3
  rw [lt_real (by decide) f3, r3] at hg
  have hu : units (0x2B8CBCCC : BitVec 32) ≠ 0 := by decide
  have : (0 : ℝ) < toReal 0x2B8CBCCC := by
    rw [toReal_of_signBit _ (by decide)]
    exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hu) (by positivity)
  simp only [decide_eq_true_eq] at hg
  linarith

/-- A finite value in `(π, fl(π)]` is `fl(π)`. -/
theorem flpi_bits {h : BitVec 32} (hh : isFinite h = true) (h1 : Real.pi < toReal h)
    (h2 : toReal h ≤ 13176795 / 2 ^ 22) : h = 0x40490FDB := by
  obtain ⟨p1, p2⟩ := SinCosBound.pi_bounds
  norm_num at p1 p2
  obtain ⟨S, T, hS1, hS, hT, rfl⟩ := eq_nb_ge hh 127 (by norm_num; linarith)
  rw [LogBound.toReal_nb S T hS hT] at h1 h2
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hS2 : S ≤ 127 := by
    by_contra hc
    have e1 : (2 : ℝ) ^ 128 ≤ 2 ^ S := pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (2 : ℝ) ^ 23 * 2 ^ 128 ≤ (2 ^ 23 + T) * 2 ^ S :=
      mul_le_mul (by linarith) e1 (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)] at h2
    norm_num at e2 h2; linarith
  obtain rfl : S = 127 := by omega
  have hT1 : (T : ℝ) ≤ 4788187 := by
    rw [div_le_iff₀ (by positivity)] at h2; norm_num at h2; linarith
  have hT2 : (4788186 : ℝ) < T := by
    rw [lt_div_iff₀ (by positivity)] at h1; norm_num at h1; nlinarith
  obtain rfl : T = 4788187 := by
    have : T ≤ 4788187 := by exact_mod_cast hT1
    have : 4788186 < T := by exact_mod_cast hT2
    omega
  decide

/-- **The guarded angle**: finite, within `4.1·u·|θ| + 2^-149` of `θ`, `|θ| ≤ π`, and either
`|h| ≤ π` or `h = ±fl(π)`. -/
theorem angle {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true)
    (hg : lt 0x2B8CBCCC (add (mul a a) (mul b b)) = true) :
    isFinite (Atan2.value rne b a) = true ∧
      |toReal (Atan2.value rne b a) - theta b a| ≤ 41 / 10 * u * |theta b a| + 1 / 2 ^ 149 ∧
      |theta b a| ≤ Real.pi ∧ (|toReal (Atan2.value rne b a)| ≤ Real.pi ∨
        Atan2.value rne b a = 0x40490FDB ∨ Atan2.value rne b a = 0xC0490FDB) := by
  obtain ⟨fh, eh, hh⟩ := atan2_value b a hb ha (guard_ne ha hb hg)
  refine ⟨fh, eh, ?_, ?_⟩
  · unfold theta
    split_ifs
    · rw [abs_neg, abs_of_pos Real.pi_pos]
    · exact abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  · by_cases hπ : |toReal (Atan2.value rne b a)| ≤ Real.pi
    · exact Or.inl hπ
    right
    rw [abs_le] at hh
    rcases lt_abs.1 (not_le.1 hπ) with h1 | h1
    · exact Or.inl (flpi_bits fh h1 hh.2)
    · right
      have e := flpi_bits (h := neg (Atan2.value rne b a)) (by rw [isFinite_neg]; exact fh)
        (by rw [toReal_neg]; exact h1) (by rw [toReal_neg]; linarith)
      rw [← negv.2.2, ← e]
      simp [neg, BitVec.xor_assoc]

/-- `|cos s - cos t| ≤ |s - t|` (`SinCosBound.sin_lip`). -/
theorem cos_lip (s t : ℝ) : |Real.cos s - Real.cos t| ≤ |s - t| := by
  rw [← Real.sin_add_pi_div_two, ← Real.sin_add_pi_div_two]
  have := SinCosBound.sin_lip (s + Real.pi / 2) (t + Real.pi / 2)
  rwa [add_sub_add_right_eq_sub] at this

/-- The composition over the reals: `z` within `c` of `f P`, `P` within `d` of the angle `H`,
`c + d ≤ 4.2·u`, and `H` within `4.1·u·|θ| + 2^-149` of `θ`. -/
theorem compose {f : ℝ → ℝ} (hf : ∀ s t, |f s - f t| ≤ |s - t|) {z P H θ c : ℝ}
    (hz : |z - f P| ≤ c) (hcP : c + |P - H| ≤ 42 / 10 * u)
    (hH : |H - θ| ≤ 41 / 10 * u * |θ| + 1 / 2 ^ 149) (hθ : |θ| ≤ Real.pi) :
    |z - f θ| ≤ 18 * u + 1 / 2 ^ 149 := by
  have h1 := abs_sub_le z (f P) (f θ)
  have h2 := abs_sub_le P H θ
  have h3 := hf P θ
  have h4 := mul_le_mul_of_nonneg_left hθ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 41 / 10) u_pos.le)
  obtain ⟨-, p2⟩ := SinCosBound.pi_bounds
  have h5 := mul_le_mul_of_nonneg_left p2.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 41 / 10) u_pos.le)
  have := u_pos
  norm_num at h5
  linarith

/-- `fl(π)` is within `1.468·u` of `π`. -/
theorem flpi_near : |13176795 / 2 ^ 22 - Real.pi| ≤ 1468 / 1000 * u := by
  obtain ⟨p1, p2⟩ := SinCosBound.pi_bounds
  rw [u_val, abs_le]; norm_num at p1 p2 ⊢; constructor <;> linarith

theorem hVal_eq (a b : BitVec 32) : Hue.hVal rne a b =
    if lt 0x2B8CBCCC (add (mul a a) (mul b b)) then Atan2.value rne b a else 0x00000000 := by
  unfold Hue.hVal
  rw [LogBound.rne_lt, LogBound.rne_add, LogBound.rne_mul, vals.1, vals.2.1]

/-- **The error bound of `hue_cos_f32`**: for finite `a`, `b`, where the computed guard holds,
a finite `z` within `18·u + 2^-149` of `cos θ`, `θ = theta b a`; where it does not, `1`. -/
theorem hue_cos_error (a b : BitVec 32) (ha : isFinite a = true) (hb : isFinite b = true) :
    ∃ z, Hue.cosProgram.eval [.inr a, .inr b] = some z ∧
      (lt (rne.ofDecimal 1 12) (add (mul a a) (mul b b)) = true →
        isFinite z = true ∧ |toReal z - Real.cos (theta b a)| ≤ 18 * u + 1 / 2 ^ 149) ∧
      (lt (rne.ofDecimal 1 12) (add (mul a a) (mul b b)) = false → z = 0x3F800000) := by
  refine ⟨_, Hue.cos_eval a b, ?_, ?_⟩
  · rw [vals.1]
    intro hg
    rw [hVal_eq, if_pos hg]
    obtain ⟨fh, eh, hθ, hc⟩ := angle ha hb hg
    rcases hc with hπ | e | e
    · obtain ⟨z, hz, fz, ez⟩ := SinCosBound.cos_f32_error _ fh hπ
      rw [SinCos.cosProgram_eval, Option.some.injEq] at hz
      rw [hz]
      refine ⟨fz, compose cos_lip (P := toReal (Atan2.value rne b a)) ez ?_ eh hθ⟩
      · have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (toReal (Atan2.value rne b a)))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 42 / 10) u_pos.le)
        rw [sub_self, abs_zero]; linarith
    · rw [e, vals.2.2.2.2.1, ← negv.1]
      refine ⟨by decide, compose cos_lip (P := Real.pi) (c := 0) ?_ ?_ (e ▸ eh) hθ⟩
      · rw [toReal_neg, LogBound.one_v.2, Real.cos_pi, sub_self, abs_zero]
      · rw [kv.2.2.2.1, abs_sub_comm]
        have := flpi_near; have := u_pos; linarith
    · rw [e, vals.2.2.2.2.2.2.1, ← negv.1]
      refine ⟨by decide, compose cos_lip (P := -Real.pi) (c := 0) ?_ ?_ (e ▸ eh) hθ⟩
      · rw [toReal_neg, LogBound.one_v.2, Real.cos_neg, Real.cos_pi, sub_self, abs_zero]
      · rw [← negv.2.2, toReal_neg, kv.2.2.2.1, show -Real.pi - -(13176795 / 2 ^ 22) =
          13176795 / 2 ^ 22 - Real.pi by ring]
        have := flpi_near; have := u_pos; linarith
  · rw [vals.1]
    intro hg
    rw [hVal_eq, if_neg (by rw [hg]; decide)]
    exact vals.2.2.1

/-- **The error bound of `hue_sin_f32`**: for finite `a`, `b`, where the computed guard holds,
a finite `z` within `18·u + 2^-149` of `sin θ`; where it does not, `0`. -/
theorem hue_sin_error (a b : BitVec 32) (ha : isFinite a = true) (hb : isFinite b = true) :
    ∃ z, Hue.sinProgram.eval [.inr a, .inr b] = some z ∧
      (lt (rne.ofDecimal 1 12) (add (mul a a) (mul b b)) = true →
        isFinite z = true ∧ |toReal z - Real.sin (theta b a)| ≤ 18 * u + 1 / 2 ^ 149) ∧
      (lt (rne.ofDecimal 1 12) (add (mul a a) (mul b b)) = false → z = 0x00000000) := by
  have hs : |toReal (0x33BBBD2E : BitVec 32)| ≤ 1468 / 1000 * u := by
    rw [kv.2.2.2.2.2.2.2, u_val, abs_le]; norm_num
  refine ⟨_, Hue.sin_eval a b, ?_, ?_⟩
  · rw [vals.1]
    intro hg
    rw [hVal_eq, if_pos hg]
    obtain ⟨fh, eh, hθ, hc⟩ := angle ha hb hg
    rcases hc with hπ | e | e
    · obtain ⟨z, hz, fz, ez⟩ := SinCosBound.sin_f32_error _ fh hπ
      rw [SinCos.sinProgram_eval, Option.some.injEq] at hz
      rw [hz]
      refine ⟨fz, compose SinCosBound.sin_lip (P := toReal (Atan2.value rne b a)) ez ?_ eh hθ⟩
      have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (toReal (Atan2.value rne b a)))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 42 / 10) u_pos.le)
      rw [sub_self, abs_zero]; linarith
    · rw [e, vals.2.2.2.2.2.1, ← negv.2.1]
      refine ⟨by decide, compose SinCosBound.sin_lip (P := Real.pi) (c := 1468 / 1000 * u) ?_ ?_ (e ▸ eh) hθ⟩
      · rw [toReal_neg, Real.sin_pi, sub_zero, abs_neg]; exact hs
      · rw [kv.2.2.2.1, abs_sub_comm]
        have := flpi_near; have := u_pos; linarith
    · rw [e, vals.2.2.2.2.2.2.2]
      refine ⟨by decide, compose SinCosBound.sin_lip (P := -Real.pi) (c := 1468 / 1000 * u) ?_ ?_ (e ▸ eh) hθ⟩
      · rw [Real.sin_neg, Real.sin_pi, neg_zero, sub_zero]; exact hs
      · rw [← negv.2.2, toReal_neg, kv.2.2.2.1, show -Real.pi - -(13176795 / 2 ^ 22) =
          13176795 / 2 ^ 22 - Real.pi by ring]
        have := flpi_near; have := u_pos; linarith
  · rw [vals.1]
    intro hg
    rw [hVal_eq, if_neg (by rw [hg]; decide)]
    exact vals.2.2.2.1

end ExpF32.HueBound
