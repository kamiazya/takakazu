import Binary32Real.Basic
import Binary32Real.Sqrt
import VectorLength.Kernel

/-!
# The f32 error bound of the vector length

For finite `f32` inputs with `2^-62 ≤ |x|, |y| ≤ 2^62`, the IR program `VectorLength.program`
returns a finite value within `(2u + u²) · √(x² + y²)` of the length `√(x² + y²)` over ℝ,
`u = 2^-24` (`length_f32_error`). The proof composes the standard model of the shared
library's binary32 (`Binary32Real.mul_rel`, `Binary32Real.add_rel`, `Binary32Real.sqrt_rel`):
the two products and the sum each round once with a relative error of at most `u`, and since
both addends are positive, the sum is `(x² + y²) · (1 + θ) · (1 + δ)` with `|θ|, |δ| ≤ u`; the
square root halves that relative error, and rounds once more. The range keeps the products
and the sum in `[2^-126, 2^127)`, where the standard model holds.

The bound is about the IR's semantics, binary32 with round-to-nearest-even. That the
compiled Rust computes it is the assumed claim that Rust's `f32` operations and `f32::sqrt`
are IEEE 754 operations with round-to-nearest-even; WGSL allows other results (see the
generator's claims).

This file depends on mathlib (through `Binary32Real`); the generator does not import it.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace VectorLength

open Evidentc Evidentc.Binary32 Binary32Real

/-- `|r| ≤ 2^62` and `2^-62 ≤ |r|`: `r²` is in `[2^-124, 2^124]`. -/
theorem sq_bounds {r : ℝ} (hl : 1 / 2 ^ 62 ≤ |r|) (hh : |r| ≤ 2 ^ 62) :
    1 / 2 ^ 124 ≤ r * r ∧ r * r ≤ 2 ^ 124 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 62 := by positivity
  have e : r * r = |r| * |r| := (abs_mul_abs_self r).symm
  rw [e]
  constructor
  · calc (1 : ℝ) / 2 ^ 124 = (1 / 2 ^ 62) * (1 / 2 ^ 62) := by norm_num
      _ ≤ |r| * |r| := mul_le_mul hl hl h0 (abs_nonneg r)
  · calc |r| * |r| ≤ 2 ^ 62 * 2 ^ 62 := mul_le_mul hh hh (abs_nonneg r) (by positivity)
      _ = 2 ^ 124 := by norm_num

/-- A product `r · r · (1 + δ)` with `|δ| ≤ u` of an `r²` in `[2^-124, 2^124]` lies in
`[2^-125, 2^125]`. -/
theorem prod_bounds {p q δ : ℝ} (hq1 : 1 / 2 ^ 124 ≤ q) (hq2 : q ≤ 2 ^ 124) (hd : |δ| ≤ u)
    (hp : p = q * (1 + δ)) : 1 / 2 ^ 125 ≤ p ∧ p ≤ 2 ^ 125 := by
  have hu := u_lt
  have hd' := abs_le.mp hd
  have h1 : (1 : ℝ) / 2 ≤ 1 + δ := by linarith
  have h2 : 1 + δ ≤ 2 := by linarith
  rw [hp]
  constructor
  · calc (1 : ℝ) / 2 ^ 125 = (1 / 2 ^ 124) * (1 / 2) := by norm_num
      _ ≤ q * (1 + δ) := mul_le_mul hq1 h1 (by norm_num) (by linarith)
  · calc q * (1 + δ) ≤ 2 ^ 124 * 2 := mul_le_mul hq2 h2 (by linarith) (by positivity)
      _ = 2 ^ 125 := by norm_num

/-- **The f32 error bound of the vector length**: for finite `x`, `y` with
`2^-62 ≤ |x|, |y| ≤ 2^62`, the program returns a finite `z` with
`|z − √(x² + y²)| ≤ (2u + u²) · √(x² + y²)`. -/
theorem length_f32_error (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (hxl : 1 / 2 ^ 62 ≤ |toReal x|) (hxh : |toReal x| ≤ 2 ^ 62)
    (hyl : 1 / 2 ^ 62 ≤ |toReal y|) (hyh : |toReal y| ≤ 2 ^ 62) :
    ∃ z, program.eval [.inr x, .inr y] = some z ∧ isFinite z = true ∧
      |toReal z - Real.sqrt (toReal x * toReal x + toReal y * toReal y)| ≤
        (2 * u + u ^ 2) * Real.sqrt (toReal x * toReal x + toReal y * toReal y) := by
  have hu0 := u_pos
  have hu1 := u_lt
  obtain ⟨hx1, hx2⟩ := sq_bounds hxl hxh
  obtain ⟨hy1, hy2⟩ := sq_bounds hyl hyh
  have hrx : InRange (toReal x * toReal x) := by
    unfold InRange
    rw [abs_of_pos (by linarith [show (0 : ℝ) < 1 / 2 ^ 124 by positivity])]
    constructor <;> [linarith; linarith [show (2 : ℝ) ^ 124 < 2 ^ 127 by norm_num]]
  have hry : InRange (toReal y * toReal y) := by
    unfold InRange
    rw [abs_of_pos (by linarith [show (0 : ℝ) < 1 / 2 ^ 124 by positivity])]
    constructor <;> [linarith; linarith [show (2 : ℝ) ^ 124 < 2 ^ 127 by norm_num]]
  obtain ⟨hfa, -, δ1, hd1, ha⟩ := mul_rel x x hx hx hrx
  obtain ⟨hfb, -, δ2, hd2, hb⟩ := mul_rel y y hy hy hry
  set a := mul x x
  set b := mul y y
  obtain ⟨ha1, ha2⟩ := prod_bounds hx1 hx2 hd1 ha
  obtain ⟨hb1, hb2⟩ := prod_bounds hy1 hy2 hd2 hb
  have hrs : InRange (toReal a + toReal b) := by
    unfold InRange
    rw [abs_of_pos (by linarith [show (0 : ℝ) < 1 / 2 ^ 125 by positivity])]
    constructor
    · linarith [show (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 ^ 125 by norm_num]
    · linarith [show (2 : ℝ) ^ 125 + 2 ^ 125 < 2 ^ 127 by norm_num]
  obtain ⟨hfs, -, δ3, hd3, hs⟩ := add_rel a b hfa hfb hrs
  set s := add a b
  have hspos : 0 < toReal s := by
    rw [hs]
    have := abs_le.mp hd3
    have : (0 : ℝ) < toReal a + toReal b := by
      linarith [show (0 : ℝ) < 1 / 2 ^ 125 by positivity]
    exact mul_pos this (by linarith)
  obtain ⟨hfz, -, -, δ4, hd4, hz⟩ := sqrt_rel s hfs hspos
  refine ⟨sqrt s, program_eval x y, hfz, ?_⟩
  -- Over ℝ: `S = x² + y²`, and `S (1 - u)² ≤ s ≤ S (1 + u)²`.
  set X := toReal x * toReal x
  set Y := toReal y * toReal y
  set S := X + Y with hS
  have hX0 : 0 ≤ X := mul_self_nonneg _
  have hY0 : 0 ≤ Y := mul_self_nonneg _
  have hS0 : 0 < S := by rw [hS]; linarith [show (0 : ℝ) < 1 / 2 ^ 124 by positivity]
  obtain ⟨d1l, d1h⟩ := abs_le.mp hd1
  obtain ⟨d2l, d2h⟩ := abs_le.mp hd2
  obtain ⟨d3l, d3h⟩ := abs_le.mp hd3
  obtain ⟨d4l, d4h⟩ := abs_le.mp hd4
  have e1 : X * (1 - u) ≤ X * (1 + δ1) := mul_le_mul_of_nonneg_left (by linarith) hX0
  have e2 : Y * (1 - u) ≤ Y * (1 + δ2) := mul_le_mul_of_nonneg_left (by linarith) hY0
  have e3 : X * (1 + δ1) ≤ X * (1 + u) := mul_le_mul_of_nonneg_left (by linarith) hX0
  have e4 : Y * (1 + δ2) ≤ Y * (1 + u) := mul_le_mul_of_nonneg_left (by linarith) hY0
  have hab_lo : S * (1 - u) ≤ toReal a + toReal b := by
    rw [ha, hb, hS]; linarith [show (X + Y) * (1 - u) = X * (1 - u) + Y * (1 - u) by ring]
  have hab_hi : toReal a + toReal b ≤ S * (1 + u) := by
    rw [ha, hb, hS]; linarith [show (X + Y) * (1 + u) = X * (1 + u) + Y * (1 + u) by ring]
  have hs_lo : S * (1 - u) ^ 2 ≤ toReal s := by
    rw [hs]
    have : 0 ≤ 1 + δ3 := by linarith
    have h1 : S * (1 - u) * (1 - u) ≤ (toReal a + toReal b) * (1 - u) :=
      mul_le_mul_of_nonneg_right hab_lo (by linarith)
    have h2 : (toReal a + toReal b) * (1 - u) ≤ (toReal a + toReal b) * (1 + δ3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [mul_pos hS0 (show 0 < 1 - u by linarith)])
    linarith [show S * (1 - u) ^ 2 = S * (1 - u) * (1 - u) by ring]
  have hs_hi : toReal s ≤ S * (1 + u) ^ 2 := by
    rw [hs]
    have h0 : 0 ≤ toReal a + toReal b := by linarith [mul_pos hS0 (show 0 < 1 - u by linarith)]
    have h1 : (toReal a + toReal b) * (1 + δ3) ≤ (toReal a + toReal b) * (1 + u) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have h2 : (toReal a + toReal b) * (1 + u) ≤ S * (1 + u) * (1 + u) :=
      mul_le_mul_of_nonneg_right hab_hi (by linarith)
    linarith [show S * (1 + u) ^ 2 = S * (1 + u) * (1 + u) by ring]
  -- The square root: `√S (1 - u) ≤ √s ≤ √S (1 + u)`.
  have hsqS := Real.sqrt_pos.mpr hS0
  have hr_lo : Real.sqrt S * (1 - u) ≤ Real.sqrt (toReal s) := by
    have : Real.sqrt (S * (1 - u) ^ 2) = Real.sqrt S * (1 - u) := by
      rw [Real.sqrt_mul hS0.le, Real.sqrt_sq (by linarith)]
    rw [← this]; exact Real.sqrt_le_sqrt hs_lo
  have hr_hi : Real.sqrt (toReal s) ≤ Real.sqrt S * (1 + u) := by
    have : Real.sqrt (S * (1 + u) ^ 2) = Real.sqrt S * (1 + u) := by
      rw [Real.sqrt_mul hS0.le, Real.sqrt_sq (by linarith)]
    rw [← this]; exact Real.sqrt_le_sqrt hs_hi
  have hz_lo : Real.sqrt S * (1 - u) ^ 2 ≤ toReal (sqrt s) := by
    rw [hz]
    have h1 : Real.sqrt S * (1 - u) * (1 - u) ≤ Real.sqrt (toReal s) * (1 - u) :=
      mul_le_mul_of_nonneg_right hr_lo (by linarith)
    have h2 : Real.sqrt (toReal s) * (1 - u) ≤ Real.sqrt (toReal s) * (1 + δ4) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    linarith [show Real.sqrt S * (1 - u) ^ 2 = Real.sqrt S * (1 - u) * (1 - u) by ring]
  have hz_hi : toReal (sqrt s) ≤ Real.sqrt S * (1 + u) ^ 2 := by
    rw [hz]
    have h1 : Real.sqrt (toReal s) * (1 + δ4) ≤ Real.sqrt (toReal s) * (1 + u) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (toReal s) * (1 + u) ≤ Real.sqrt S * (1 + u) * (1 + u) :=
      mul_le_mul_of_nonneg_right hr_hi (by linarith)
    linarith [show Real.sqrt S * (1 + u) ^ 2 = Real.sqrt S * (1 + u) * (1 + u) by ring]
  have hq : 0 ≤ u ^ 2 * Real.sqrt S := by positivity
  rw [abs_le]
  constructor
  · linarith [show Real.sqrt S * (1 - u) ^ 2 =
      Real.sqrt S - (2 * u + u ^ 2) * Real.sqrt S + 2 * (u ^ 2 * Real.sqrt S) by ring]
  · linarith [show Real.sqrt S * (1 + u) ^ 2 = Real.sqrt S + (2 * u + u ^ 2) * Real.sqrt S by ring]

end VectorLength
