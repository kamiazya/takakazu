import FloatFloat.Proof.Round

/-!
# The error of the product

`mulWith_error`: for normalized pairs `x = (xh, xl)`, `y = (yh, yl)` with
`2^-100 ≤ |xh · yh| ≤ 2^120`, and an error term `e = prodErr xh yh` that makes TwoProd exact
(`xh · yh = fl(xh · yh) + e`, finite `e`), `FloatFloat.mulWith rne prodErr` returns a
normalized pair within `2^-44 · |x · y|` of the exact product (`2^-44 = 16u²`).

`mulFma_error` discharges the hypothesis on `e` for the fused multiply-add of
`experiments/two-sum` (`TwoSum.twoProd_exact`): `|xh · yh| ≥ 2^-100` implies its exponent
condition (`exponent_condition`). For Dekker's TwoProd (`FloatFloat.mulDekker`, which the
generated code computes), `mulDekker_error_of_exact` states the bound on the inputs where
Dekker's error term is exact, and `mulDekker_error` discharges that premise with
`TwoSum.dekker_exact` of `experiments/two-sum` when also `|xh|, |yh| ≤ 2^115`, so that the
splits by `4097` do not overflow.

The proof (`mul_core`) follows Joldes, Muller and Popescu (2017, Algorithm 10) with a looser
constant: `z − x·y = ε1 + ε2 + δ3 + δ4 − xl·yl`, where `ε1`, `ε2` are the rounding errors of
the cross products `xh·yl` and `xl·yh` (relative error `u` plus at most `2^-150` each, which
covers a subnormal cross product: `Binary32Real.Rounded.abs_sub_le`), `δ3`, `δ4` those of the
two sums, and `xl·yl` is the dropped term. With `|xl| ≤ u/(1−u)·|xh|` each is a multiple of
`u²·|xh·yh|`, about `8u²` in total, and the absolute terms are at most `2^-149`, below
`u²/2 · |xh·yh|` when `|xh·yh| ≥ 2^-100`. The lower bound keeps `xh·yh` normal, so that `ch`
has relative error `u`; the upper bound keeps every result finite.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace FloatFloat

open Evidentc Evidentc.Binary32 Binary32Real

/-- `|lo| ≤ u/(1 − u)·|hi|` for a normalized pair, over ℝ. -/
theorem lo_le {h l : ℝ} (hn : |l| ≤ 1 / 16777216 * |h + l|) : |l| ≤ 1 / 16777215 * |h| := by
  have := abs_add_le h l
  linarith [abs_nonneg l]

/-- The algebraic core of the error bound of the product, over ℝ. -/
theorem mul_core {xh xl yh yl ch cl1 tl1 tl2 cl2 cl3 zh zl : ℝ}
    (hx : |xl| ≤ 1 / 16777215 * |xh|) (hy : |yl| ≤ 1 / 16777215 * |yh|)
    (hP : 1 / 2 ^ 100 ≤ |xh * yh|)
    (h1 : ch + cl1 = xh * yh) (h1' : |ch - xh * yh| ≤ 1 / 16777216 * |xh * yh|)
    (h2 : |tl1 - xh * yl| ≤ 1 / 16777216 * |xh * yl| + 1 / 2 ^ 150)
    (h3 : |tl2 - xl * yh| ≤ 1 / 16777216 * |xl * yh| + 1 / 2 ^ 150)
    (h4 : |cl2 - (tl1 + tl2)| ≤ 1 / 16777216 * |tl1 + tl2|)
    (h5 : |cl3 - (cl1 + cl2)| ≤ 1 / 16777216 * |cl1 + cl2|)
    (hz : zh + zl = ch + cl3) :
    |zh + zl - (xh + xl) * (yh + yl)| ≤ 1 / 2 ^ 44 * |(xh + xl) * (yh + yl)| := by
  -- The products, against `|xh · yh|`.
  have m1 : |xh * yl| ≤ 1 / 16777215 * |xh * yh| := by
    rw [abs_mul, abs_mul]
    calc |xh| * |yl| ≤ |xh| * (1 / 16777215 * |yh|) := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
      _ = 1 / 16777215 * (|xh| * |yh|) := by ring
  have m2 : |xl * yh| ≤ 1 / 16777215 * |xh * yh| := by
    rw [abs_mul, abs_mul]
    calc |xl| * |yh| ≤ (1 / 16777215 * |xh|) * |yh| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = 1 / 16777215 * (|xh| * |yh|) := by ring
  have m3 : |xl * yl| ≤ 1 / 16777215 * (1 / 16777215) * |xh * yh| := by
    rw [abs_mul, abs_mul]
    calc |xl| * |yl| ≤ (1 / 16777215 * |xh|) * (1 / 16777215 * |yh|) :=
          mul_le_mul hx hy (abs_nonneg _) (by positivity)
      _ = 1 / 16777215 * (1 / 16777215) * (|xh| * |yh|) := by ring
  -- `z − x·y = ε1 + ε2 + δ3 + δ4 − xl·yl`.
  have e : zh + zl - (xh + xl) * (yh + yl) =
      (tl1 - xh * yl) + (tl2 - xl * yh) + (cl2 - (tl1 + tl2)) + (cl3 - (cl1 + cl2)) - xl * yl := by
    linear_combination hz + h1
  have ep : (xh + xl) * (yh + yl) = xh * yh + (xh * yl + (xl * yh + xl * yl)) := by ring
  rw [e, ep]
  have a1 := abs_sub ((tl1 - xh * yl) + (tl2 - xl * yh) + (cl2 - (tl1 + tl2)) + (cl3 - (cl1 + cl2))) (xl * yl)
  have a2 := abs_add_le ((tl1 - xh * yl) + (tl2 - xl * yh) + (cl2 - (tl1 + tl2))) (cl3 - (cl1 + cl2))
  have a3 := abs_add_le ((tl1 - xh * yl) + (tl2 - xl * yh)) (cl2 - (tl1 + tl2))
  have a4 := abs_add_le (tl1 - xh * yl) (tl2 - xl * yh)
  have a5 := abs_add_le tl1 tl2
  have a6 := abs_add_le cl1 cl2
  have b1 : |tl1| ≤ |xh * yl| + |tl1 - xh * yl| := by
    have := abs_add_le (xh * yl) (tl1 - xh * yl); rwa [add_sub_cancel] at this
  have b2 : |tl2| ≤ |xl * yh| + |tl2 - xl * yh| := by
    have := abs_add_le (xl * yh) (tl2 - xl * yh); rwa [add_sub_cancel] at this
  have b3 : |cl2| ≤ |tl1 + tl2| + |cl2 - (tl1 + tl2)| := by
    have := abs_add_le (tl1 + tl2) (cl2 - (tl1 + tl2)); rwa [add_sub_cancel] at this
  have b4 : |cl1| ≤ 1 / 16777216 * |xh * yh| := by
    rw [show cl1 = -(ch - xh * yh) by linarith, abs_neg]; exact h1'
  have c1 := abs_add_le (xh * yh) (xh * yl + (xl * yh + xl * yl))
  have c2 := abs_add_le (xh * yl) (xl * yh + xl * yl)
  have c3 := abs_add_le (xl * yh) (xl * yl)
  have c4 : |xh * yh| ≤ |xh * yh + (xh * yl + (xl * yh + xl * yl))| + |xh * yl + (xl * yh + xl * yl)| := by
    have := abs_add_le (xh * yh + (xh * yl + (xl * yh + xl * yl))) (-(xh * yl + (xl * yh + xl * yl)))
    rwa [add_neg_cancel_right, abs_neg] at this
  linarith [abs_nonneg (xh * yh)]

/-- `|xh · yh| ≥ 2^-100` gives the exponent condition of `TwoSum.twoProd_exact`. -/
theorem exponent_condition {a b : BitVec 32} (h : 1 / 2 ^ 100 ≤ |toReal a * toReal b|) :
    149 ≤ TwoSum.ulpExp (units a) + TwoSum.ulpExp (units b) := by
  rw [abs_mul, abs_toReal, abs_toReal] at h
  have h' : (2 : ℝ) ^ 198 ≤ ((units a * units b : ℕ) : ℝ) := by
    push_cast
    have e : (units a : ℝ) / 2 ^ 149 * ((units b : ℝ) / 2 ^ 149) = (units a : ℝ) * units b / 2 ^ 298 := by
      ring
    rw [e, le_div_iff₀ (by positivity)] at h
    calc (2 : ℝ) ^ 198 = 1 / 2 ^ 100 * 2 ^ 298 := by norm_num
      _ ≤ _ := h
  have hN : 2 ^ 198 ≤ units a * units b := by exact_mod_cast h'
  have la := TwoSum.lt_pow_ulpExp (units a)
  have lb := TwoSum.lt_pow_ulpExp (units b)
  have hlt : units a * units b < 2 ^ (TwoSum.ulpExp (units a) + TwoSum.ulpExp (units b) + 48) := by
    calc units a * units b < 2 ^ (TwoSum.ulpExp (units a) + 24) * 2 ^ (TwoSum.ulpExp (units b) + 24) :=
          Nat.mul_lt_mul'' la lb
      _ = _ := by rw [← Nat.pow_add]; congr 1; omega
  have := Nat.lt_of_le_of_lt hN hlt
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
  omega

/-- **The float-float product** with any error term that makes TwoProd exact: for normalized
pairs with `2^-100 ≤ |xh · yh| ≤ 2^120`, the result is a normalized pair within `2^-44`
relative of the exact product. -/
theorem mulWith_error (prodErr : BitVec 32 → BitVec 32 → BitVec 32) {xh xl yh yl : BitVec 32}
    (hx : Normalized xh xl = true) (hy : Normalized yh yl = true)
    (hlo : 1 / 2 ^ 100 ≤ |toReal xh * toReal yh|) (hhi : |toReal xh * toReal yh| ≤ 2 ^ 120)
    (he : isFinite (prodErr xh yh) = true ∧
      toReal (Binary32.mul xh yh) + toReal (prodErr xh yh) = toReal xh * toReal yh) :
    Normalized (mulWith rne prodErr xh xl yh yl).1 (mulWith rne prodErr xh xl yh yl).2 = true ∧
      |(toReal (mulWith rne prodErr xh xl yh yl).1 + toReal (mulWith rne prodErr xh xl yh yl).2) -
          (toReal xh + toReal xl) * (toReal yh + toReal yl)| ≤
        1 / 2 ^ 44 * |(toReal xh + toReal xl) * (toReal yh + toReal yl)| := by
  obtain ⟨fxh, fxl, nx⟩ := normalized_lo hx
  obtain ⟨fyh, fyl, ny⟩ := normalized_lo hy
  have hu := u_eq
  rw [hu] at nx ny
  have bx := lo_le nx
  have byy := lo_le ny
  have hT := threshold_gt
  have hpos : (0 : ℝ) ≤ 1 / 16777215 := by norm_num
  -- `ch = xh · yh`, normal: relative error `u`.
  obtain ⟨fch, chR⟩ := mul_err xh yh fxh fyh (by linarith)
  obtain ⟨δ, hδ, hch⟩ := chR.rel (by
    calc (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 ^ 100 := by norm_num
      _ ≤ _ := hlo)
  have e1 : |toReal (Binary32.mul xh yh) - toReal xh * toReal yh| ≤ 1 / 16777216 * |toReal xh * toReal yh| := by
    rw [hch, show toReal xh * toReal yh * (1 + δ) - toReal xh * toReal yh = toReal xh * toReal yh * δ by ring,
      abs_mul, mul_comm]
    rw [← hu]; exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
  have hcl1 : toReal (Binary32.mul xh yh) + toReal (prodErr xh yh) = toReal xh * toReal yh := he.2
  -- The cross products.
  have bA : |toReal xh * toReal yl| ≤ 1 / 16777215 * |toReal xh * toReal yh| := by
    rw [abs_mul, abs_mul]
    calc |toReal xh| * |toReal yl| ≤ |toReal xh| * (1 / 16777215 * |toReal yh|) :=
          mul_le_mul_of_nonneg_left byy (abs_nonneg _)
      _ = 1 / 16777215 * (|toReal xh| * |toReal yh|) := by ring
  have bB : |toReal xl * toReal yh| ≤ 1 / 16777215 * |toReal xh * toReal yh| := by
    rw [abs_mul, abs_mul]
    calc |toReal xl| * |toReal yh| ≤ (1 / 16777215 * |toReal xh|) * |toReal yh| :=
          mul_le_mul_of_nonneg_right bx (abs_nonneg _)
      _ = 1 / 16777215 * (|toReal xh| * |toReal yh|) := by ring
  obtain ⟨ft1, t1R⟩ := mul_err xh yl fxh fyl (by linarith)
  obtain ⟨ft2, t2R⟩ := mul_err xl yh fxl fyh (by linarith)
  have e2 := t1R.abs_sub_le
  have e3 := t2R.abs_sub_le
  rw [hu] at e2 e3
  have bt1 : |toReal (Binary32.mul xh yl)| ≤ 2 ^ 97 + 1 := by
    have := abs_sub_abs_le_abs_sub (toReal (Binary32.mul xh yl)) (toReal xh * toReal yl); linarith
  have bt2 : |toReal (Binary32.mul xl yh)| ≤ 2 ^ 97 + 1 := by
    have := abs_sub_abs_le_abs_sub (toReal (Binary32.mul xl yh)) (toReal xl * toReal yh); linarith
  -- The two sums.
  obtain ⟨fc2, c2R⟩ := add_round ft1 ft2 (by
    linarith [abs_add_le (toReal (Binary32.mul xh yl)) (toReal (Binary32.mul xl yh))])
  have e4 := c2R.err
  rw [hu] at e4
  have bc2 : |toReal (Binary32.add (Binary32.mul xh yl) (Binary32.mul xl yh))| ≤ 2 ^ 99 := by
    have := abs_sub_abs_le_abs_sub (toReal (Binary32.add (Binary32.mul xh yl) (Binary32.mul xl yh)))
      (toReal (Binary32.mul xh yl) + toReal (Binary32.mul xl yh))
    linarith [abs_add_le (toReal (Binary32.mul xh yl)) (toReal (Binary32.mul xl yh))]
  have bcl1 : |toReal (prodErr xh yh)| ≤ 2 ^ 97 := by
    rw [show toReal (prodErr xh yh) = -(toReal (Binary32.mul xh yh) - toReal xh * toReal yh) by linarith,
      abs_neg]
    linarith
  obtain ⟨fc3, c3R⟩ := add_round he.1 fc2 (by
    linarith [abs_add_le (toReal (prodErr xh yh)) (toReal (Binary32.add (Binary32.mul xh yl) (Binary32.mul xl yh)))])
  have e5 := c3R.err
  rw [hu] at e5
  have bc3 : |toReal (Binary32.add (prodErr xh yh) (Binary32.add (Binary32.mul xh yl) (Binary32.mul xl yh)))| ≤
      2 ^ 101 := by
    have := abs_sub_abs_le_abs_sub
      (toReal (Binary32.add (prodErr xh yh) (Binary32.add (Binary32.mul xh yl) (Binary32.mul xl yh))))
      (toReal (prodErr xh yh) + toReal (Binary32.add (Binary32.mul xh yl) (Binary32.mul xl yh)))
    linarith [abs_add_le (toReal (prodErr xh yh)) (toReal (Binary32.add (Binary32.mul xh yl) (Binary32.mul xl yh)))]
  have bch : |toReal (Binary32.mul xh yh)| ≤ 2 ^ 121 := by
    have := abs_sub_abs_le_abs_sub (toReal (Binary32.mul xh yh)) (toReal xh * toReal yh); linarith
  -- The last TwoSum.
  obtain ⟨-, -, zs, -, zn⟩ := twoSum_round fch fc3 (by linarith)
  refine ⟨zn, ?_⟩
  exact mul_core bx byy hlo hcl1 e1 e2 e3 e4 e5 zs

/-- **The float-float product with a fused multiply-add** (`TwoSum.fma`, defined in
`experiments/two-sum`): for normalized pairs with `2^-100 ≤ |xh · yh| ≤ 2^120`, a normalized
pair within `2^-44` relative of the exact product. -/
theorem mulFma_error {xh xl yh yl : BitVec 32}
    (hx : Normalized xh xl = true) (hy : Normalized yh yl = true)
    (hlo : 1 / 2 ^ 100 ≤ |toReal xh * toReal yh|) (hhi : |toReal xh * toReal yh| ≤ 2 ^ 120) :
    Normalized (mulFma xh xl yh yl).1 (mulFma xh xl yh yl).2 = true ∧
      |(toReal (mulFma xh xl yh yl).1 + toReal (mulFma xh xl yh yl).2) -
          (toReal xh + toReal xl) * (toReal yh + toReal yl)| ≤
        1 / 2 ^ 44 * |(toReal xh + toReal xl) * (toReal yh + toReal yl)| := by
  obtain ⟨fxh, -, -⟩ := normalized_lo hx
  obtain ⟨fyh, -, -⟩ := normalized_lo hy
  have hT := threshold_gt
  have fp := (mul_err xh yh fxh fyh (by linarith)).1
  obtain ⟨fe, hrel⟩ := TwoSum.twoProd_exact fxh fyh (exponent_condition hlo) fp
  refine mulWith_error TwoSum.twoProdErr hx hy hlo hhi ⟨fe, ?_⟩
  rw [toReal_def, toReal_def, toReal_def, toReal_def, ← add_div,
    div_mul_div_comm, show ((2 : ℝ) ^ 149 * 2 ^ 149) = 2 ^ 149 * 2 ^ 149 from rfl]
  have : ((signedUnits xh : ℝ) * signedUnits yh) =
      ((signedUnits (Binary32.mul xh yh) : ℝ) + signedUnits (TwoSum.twoProdErr xh yh)) * 2 ^ 149 := by
    exact_mod_cast hrel
  rw [this]
  field_simp

/-- The product with Dekker's TwoProd, which the generated code computes, on the inputs where
Dekker's error term is exact (`mulDekker_error` proves that premise on a range). -/
theorem mulDekker_error_of_exact {xh xl yh yl : BitVec 32}
    (hx : Normalized xh xl = true) (hy : Normalized yh yl = true)
    (hlo : 1 / 2 ^ 100 ≤ |toReal xh * toReal yh|) (hhi : |toReal xh * toReal yh| ≤ 2 ^ 120)
    (he : isFinite (TwoSum.dekkerErr rne xh yh) = true ∧
      toReal (Binary32.mul xh yh) + toReal (TwoSum.dekkerErr rne xh yh) = toReal xh * toReal yh) :
    Normalized (mulDekker rne xh xl yh yl).1 (mulDekker rne xh xl yh yl).2 = true ∧
      |(toReal (mulDekker rne xh xl yh yl).1 + toReal (mulDekker rne xh xl yh yl).2) -
          (toReal xh + toReal xl) * (toReal yh + toReal yl)| ≤
        1 / 2 ^ 44 * |(toReal xh + toReal xl) * (toReal yh + toReal yl)| :=
  mulWith_error (TwoSum.dekkerErr rne) hx hy hlo hhi he

/-- **The float-float product that the generated code computes** (Dekker's TwoProd with
Veltkamp's splitting): for normalized pairs with `2^-100 ≤ |xh · yh| ≤ 2^120` and
`|xh|, |yh| ≤ 2^115`, a normalized pair within `2^-44` relative of the exact product. The
premise of `mulDekker_error_of_exact` is `TwoSum.dekker_exact`: `|xh| ≤ 2^115` gives
`4097 · |xh| ≤ MAX`, the lower bound its exponent condition (`exponent_condition`) and the
upper bound `|xh · yh| ≤ 2^127`. -/
theorem mulDekker_error {xh xl yh yl : BitVec 32}
    (hx : Normalized xh xl = true) (hy : Normalized yh yl = true)
    (hlo : 1 / 2 ^ 100 ≤ |toReal xh * toReal yh|) (hhi : |toReal xh * toReal yh| ≤ 2 ^ 120)
    (hxh : |toReal xh| ≤ 2 ^ 115) (hyh : |toReal yh| ≤ 2 ^ 115) :
    Normalized (mulDekker rne xh xl yh yl).1 (mulDekker rne xh xl yh yl).2 = true ∧
      |(toReal (mulDekker rne xh xl yh yl).1 + toReal (mulDekker rne xh xl yh yl).2) -
          (toReal xh + toReal xl) * (toReal yh + toReal yl)| ≤
        1 / 2 ^ 44 * |(toReal xh + toReal xl) * (toReal yh + toReal yl)| := by
  obtain ⟨fxh, -, -⟩ := normalized_lo hx
  obtain ⟨fyh, -, -⟩ := normalized_lo hy
  have hm : maxUnits = (2 ^ 24 - 1) * 2 ^ 253 := rfl
  have split {a : BitVec 32} (h : |toReal a| ≤ 2 ^ 115) : 4097 * units a ≤ maxUnits := by
    rw [abs_toReal, div_le_iff₀ (by positivity)] at h
    have h' : (units a : ℝ) ≤ 2 ^ 264 := by
      calc (units a : ℝ) ≤ 2 ^ 115 * 2 ^ 149 := h
        _ = 2 ^ 264 := by norm_num
    have : units a ≤ 2 ^ 264 := by exact_mod_cast h'
    omega
  have hp : units xh * units yh ≤ 2 ^ 276 * 2 ^ 149 := by
    rw [abs_mul, abs_toReal, abs_toReal] at hhi
    have e : (units xh : ℝ) / 2 ^ 149 * ((units yh : ℝ) / 2 ^ 149) =
        (units xh : ℝ) * units yh / 2 ^ 298 := by ring
    rw [e, div_le_iff₀ (by positivity)] at hhi
    have h' : ((units xh * units yh : ℕ) : ℝ) ≤ 2 ^ 418 := by
      push_cast
      calc (units xh : ℝ) * units yh ≤ 2 ^ 120 * 2 ^ 298 := hhi
        _ = 2 ^ 418 := by norm_num
    have : units xh * units yh ≤ 2 ^ 418 := by exact_mod_cast h'
    exact Nat.le_trans this (by norm_num)
  obtain ⟨-, fe, hrel⟩ := TwoSum.dekker_exact fxh fyh (split hxh) (split hyh) (exponent_condition hlo) hp
  refine mulDekker_error_of_exact hx hy hlo hhi ⟨fe, ?_⟩
  rw [toReal_def, toReal_def, toReal_def, toReal_def, ← add_div,
    div_mul_div_comm, show ((2 : ℝ) ^ 149 * 2 ^ 149) = 2 ^ 149 * 2 ^ 149 from rfl]
  have : ((signedUnits xh : ℝ) * signedUnits yh) =
      ((signedUnits (Binary32.mul xh yh) : ℝ) + signedUnits (TwoSum.dekkerErr rne xh yh)) * 2 ^ 149 := by
    exact_mod_cast hrel
  rw [this]
  field_simp

end FloatFloat
