import ExpF32.LogBound
import ExpF32.SinCosBound
import F32Transcendentals.Rings

/-!
# The error bound of the shading kernel `rings_f32(x) = sin(ln x)`

`F32Transcendentals.Rings.program` computes `sin(ln x)` as the program of `log` followed by that
of `sin` on its result (see `F32Transcendentals/Rings.lean` in
`experiments/f32-transcendentals`, which depends on Lean core and evidentc only). This file
composes the bounds of the two parts, against mathlib's `Real.sin` and `Real.log`:

**`rings_f32_error`**: for every finite `x` with `1/16 ≤ x ≤ 16`, the program returns (in the
IR's semantics, `Binary32.rne`) a finite `z` with `|z - sin(ln x)| ≤ 4.2·u + 5.5·u·|ln x|`,
`u = 2^-24`; **`rings_f32_error_20u`**: hence `|z - sin(ln x)| ≤ 20·u` on that range.

* On the range, `|ln x| ≤ 4·ln 2 < 2.7726`, and `x` is a positive normal number, so
  `ExpF32.LogBound.log_f32_error` gives a finite `L` with `|L - ln x| ≤ 5.5·u·|ln x|`; then
  `|L| < 2.7727 ≤ π`, the domain of `ExpF32.SinCosBound.sin_f32_error`.
* That gives a finite `z` with `|z - sin L| ≤ 4.2·u·|sin L| ≤ 4.2·u`, and
  `|sin L - sin(ln x)| ≤ |L - ln x|` (`ExpF32.SinCosBound.sin_lip`).

The bound is absolute: near `x = 1` the result is near `0`, and no bound relative to
`|sin(ln x)|` is proven here. It is a bound, not the largest error; the largest errors that the
tests of `experiments/f32-transcendentals` observe are smaller.
-/

namespace ExpF32.RingsBound

open Evidentc Evidentc.Binary32 Binary32Real F32Transcendentals

/-- `|ln x| ≤ 2.7726` for `1/16 ≤ x ≤ 16`. -/
theorem abs_log_le (y : ℝ) (hlo : 1 / 16 ≤ y) (hhi : y ≤ 16) : |Real.log y| ≤ 27726 / 10000 := by
  have h0 : 0 < y := by linarith
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hup : Real.log y ≤ Real.log 16 := Real.log_le_log h0 hhi
  have hdn : Real.log (1 / 16) ≤ Real.log y := Real.log_le_log (by norm_num) hlo
  rw [one_div, Real.log_inv, h16] at hdn
  rw [h16] at hup
  have := Real.log_two_lt_d9
  rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith

/-- **The error bound of `rings_f32`**: for every finite `x` with `1/16 ≤ x ≤ 16`,
`F32Transcendentals.Rings.program` returns a finite `z` with
`|z - sin(ln x)| ≤ 4.2·u + 5.5·u·|ln x|`. -/
theorem rings_f32_error (x : BitVec 32) (hx : isFinite x = true) (hlo : 1 / 16 ≤ toReal x)
    (hhi : toReal x ≤ 16) :
    ∃ z, Rings.program.eval [.inr x] = some z ∧ isFinite z = true ∧
      |toReal z - Real.sin (Real.log (toReal x))| ≤
        42 / 10 * u + 11 / 2 * u * |Real.log (toReal x)| := by
  have hu := u_val
  obtain ⟨L, hL, hLf, hLe⟩ := LogBound.log_f32_error x hx (le_trans (by norm_num) hlo)
  rw [Log.program_eval] at hL
  have hℓ := abs_log_le (toReal x) hlo hhi
  generalize Real.log (toReal x) = ℓ at hLe hℓ ⊢
  have hLπ : |toReal L| ≤ Real.pi := by
    have h1 : 11 / 2 * u * |ℓ| ≤ 11 / 2 * u * (27726 / 10000) :=
      mul_le_mul_of_nonneg_left hℓ (by rw [hu]; norm_num)
    have h2 := abs_sub_abs_le_abs_sub (toReal L) ℓ
    have := Real.pi_gt_three
    rw [hu] at h1 hLe; linarith
  obtain ⟨z, hz, hzf, hze⟩ := SinCosBound.sin_f32_error L hLf hLπ
  rw [SinCos.sinProgram_eval] at hz
  refine ⟨z, ?_, hzf, ?_⟩
  · rw [Rings.program_eval, Option.some.inj hL, hz]
  · have hs1 : 42 / 10 * u * |Real.sin (toReal L)| ≤ 42 / 10 * u :=
      mul_le_of_le_one_right (by rw [hu]; norm_num) (Real.abs_sin_le_one _)
    have hlip := SinCosBound.sin_lip (toReal L) ℓ
    have htri := abs_sub_le (toReal z) (Real.sin (toReal L)) (Real.sin ℓ)
    linarith

/-- On `1/16 ≤ x ≤ 16`, the bound of `rings_f32_error` is at most `20·u`
(`4.2 + 5.5·2.7726 < 19.5`). -/
theorem rings_f32_error_20u (x : BitVec 32) (hx : isFinite x = true) (hlo : 1 / 16 ≤ toReal x)
    (hhi : toReal x ≤ 16) :
    ∃ z, Rings.program.eval [.inr x] = some z ∧ isFinite z = true ∧
      |toReal z - Real.sin (Real.log (toReal x))| ≤ 20 * u := by
  obtain ⟨z, hz, hzf, hze⟩ := rings_f32_error x hx hlo hhi
  refine ⟨z, hz, hzf, le_trans hze ?_⟩
  have h1 : 11 / 2 * u * |Real.log (toReal x)| ≤ 11 / 2 * u * (27726 / 10000) :=
    mul_le_mul_of_nonneg_left (abs_log_le _ hlo hhi) (by rw [u_val]; norm_num)
  rw [u_val] at h1 ⊢; linarith

end ExpF32.RingsBound
