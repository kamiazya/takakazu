import FloatFloat.Proof.Round

/-!
# The error of the accurate addition

`add_error`: for normalized pairs `x = (xh, xl)` and `y = (yh, yl)` with
`|xh| + |yh| ≤ 2^125`, `FloatFloat.add` in the model (`Evidentc.Binary32.rne`) returns a
normalized pair `z` whose value is within `2^-45 · |x + y|` of the exact sum `x + y`
(`2^-45 = 8u²` with `u = 2^-24`), subnormal parts included.

The proof is the error analysis of Joldes, Muller and Popescu (2017, Theorem 3.3 for
Algorithm 6) with a looser constant. With `S = xh + yh`, `T = xl + yl`, the two TwoSums are
exact (`twoSum_round`), so `z = x + y + δ1 + δ2` exactly, where `δ1` is the rounding error of
`c = sl + th` and `δ2` that of `w = tl + vl` (`add_core`). Each is at most `u` times its exact
sum (`RoundedSum.err`). Either `xh + yh` is not exact, and then `|xh| + |yh| < 3·|S|`
(`rn_exact_or`), so the low parts and every error are small against `|S|`, and `|S|` is close
to `|x + y|`; or it is exact, `sl = 0` and `δ1 = 0`, and then either `sh + c` is exact, so
`vl = 0`, `δ2 = 0` and the result is exact, or `|sh| + |c| < 3·|sh + c|`, which bounds `δ2`
against `|sh + c|`, close to `|x + y|`. The literature bound `3u² + 13u³` is tighter; it is
not proven here.

`2^125` keeps every intermediate result below `2^126` in magnitude, so that every rounding is
finite (`twoSum_round`). No hypothesis excludes small values: sums of binary32 values below
`2^-125` are exact on the grid.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace FloatFloat

open Evidentc Evidentc.Binary32 Binary32Real

/-- The algebraic core of the error bound, over ℝ. -/
theorem add_core {xh xl yh yl sh sl th tl c vh vl w zh zl : ℝ}
    (hx : |xl| ≤ u * |xh + xl|) (hy : |yl| ≤ u * |yh + yl|)
    (hs : sh + sl = xh + yh) (hS : RoundedSum xh yh sh)
    (ht : th + tl = xl + yl) (hT : RoundedSum xl yl th)
    (hc : RoundedSum sl th c)
    (hv : vh + vl = sh + c) (hV : RoundedSum sh c vh)
    (hw : RoundedSum tl vl w)
    (hz : zh + zl = vh + w) :
    |zh + zl - ((xh + xl) + (yh + yl))| ≤ 1 / 2 ^ 45 * |(xh + xl) + (yh + yl)| := by
  have hu := u_eq
  have eS := hS.err
  have eT := hT.err
  have ec := hc.err
  have eV := hV.err
  have ew := hw.err
  rw [hu] at hx hy eS eT ec eV ew
  -- `z − (x + y) = δ1 + δ2`.
  have hd : zh + zl - ((xh + xl) + (yh + yl)) = (c - (sl + th)) + (w - (tl + vl)) := by linarith
  rw [hd]
  have i0 := abs_add_le (c - (sl + th)) (w - (tl + vl))
  have i1 := abs_add_le xh xl
  have i2 := abs_add_le yh yl
  have i3 := abs_add_le xl yl
  have i4 := abs_add_le sl th
  have i5 := abs_add_le tl vl
  have esl : |sl| ≤ 1 / 16777216 * |xh + yh| := by
    rw [show sl = -(sh - (xh + yh)) by linarith, abs_neg]; exact eS
  have etl : |tl| ≤ 1 / 16777216 * |xl + yl| := by
    rw [show tl = -(th - (xl + yl)) by linarith, abs_neg]; exact eT
  have evl : |vl| ≤ 1 / 16777216 * |sh + c| := by
    rw [show vl = -(vh - (sh + c)) by linarith, abs_neg]; exact eV
  have eth : |th| ≤ |xl + yl| + |tl| := by
    rw [show th = (xl + yl) + -tl by linarith]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  rcases hS.exact_or with hSx | hSx
  · -- `xh + yh` is exact: `sl = 0`, `c = th`.
    have hsl : sl = 0 := by linarith
    have hcth : c = th := hc.zero_left hsl
    rcases hV.exact_or with hVx | hVx
    · -- `sh + c` is exact too: `vl = 0`, `w = tl`, and the sum is exact.
      have hvl : vl = 0 := by linarith
      have hwt : w = tl := hw.zero_right hvl
      rw [hcth, hsl, hwt, hvl]
      norm_num
    · -- `|sh| + |c| < 3·|sh + c|`.
      rw [hcth] at hVx evl
      have hs' : (xh + xl) + (yh + yl) = (sh + th) + tl := by linarith
      have i6 := abs_add_le (sh + th) tl
      have i7 : |sh + th| ≤ |(xh + xl) + (yh + yl)| + |tl| := by
        rw [show sh + th = ((xh + xl) + (yh + yl)) + -tl by linarith]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      rw [hcth, hsl]
      simp only [add_zero, zero_add, sub_self, abs_zero]
      have i10 : |xl + yl| ≤ |th| + |tl| := by rw [← ht]; exact abs_add_le th tl
      linarith [abs_nonneg sh, abs_nonneg th, abs_nonneg tl, abs_nonneg vl, abs_nonneg (xl + yl)]
  · -- `|xh| + |yh| < 3·|xh + yh|`.
    have i8 : |sh + c| ≤ |xh + yh| + |th| + |c - (sl + th)| := by
      rw [show sh + c = (xh + yh) + th + (c - (sl + th)) by linarith]
      exact (abs_add_le _ _).trans (by linarith [abs_add_le (xh + yh) th])
    have i9 : |xh + yh| ≤ |(xh + xl) + (yh + yl)| + |xl + yl| := by
      rw [show xh + yh = ((xh + xl) + (yh + yl)) + -(xl + yl) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith [abs_nonneg xh, abs_nonneg yh, abs_nonneg xl, abs_nonneg yl, abs_nonneg (xh + yh),
      abs_nonneg tl, abs_nonneg vl, abs_nonneg th, abs_nonneg sl]

/-- **The accurate float-float addition**: for normalized pairs with `|xh| + |yh| ≤ 2^125`, the
result is a normalized pair within `2^-45` relative of the exact sum. -/
theorem add_error {xh xl yh yl : BitVec 32} (hx : Normalized xh xl = true)
    (hy : Normalized yh yl = true) (hr : |toReal xh| + |toReal yh| ≤ 2 ^ 125) :
    Normalized (add rne xh xl yh yl).1 (add rne xh xl yh yl).2 = true ∧
      |(toReal (add rne xh xl yh yl).1 + toReal (add rne xh xl yh yl).2) -
          ((toReal xh + toReal xl) + (toReal yh + toReal yl))| ≤
        1 / 2 ^ 45 * |(toReal xh + toReal xl) + (toReal yh + toReal yl)| := by
  obtain ⟨fxh, fxl, nx⟩ := normalized_lo hx
  obtain ⟨fyh, fyl, ny⟩ := normalized_lo hy
  have hu := u_eq
  rw [hu] at nx ny
  have hT := threshold_gt
  -- The low parts are at most `2u` times the high parts.
  have bxl : |toReal xl| ≤ 1 / 8388608 * |toReal xh| := by
    have := abs_add_le (toReal xh) (toReal xl); linarith [abs_nonneg (toReal xl)]
  have byl : |toReal yl| ≤ 1 / 8388608 * |toReal yh| := by
    have := abs_add_le (toReal yh) (toReal yl); linarith [abs_nonneg (toReal yl)]
  -- TwoSum of the high parts.
  obtain ⟨fsh, fsl, ss, sR, -⟩ := twoSum_round fxh fyh (by linarith)
  set sh := (twoSum rne xh yh).1 with hsh
  set sl := (twoSum rne xh yh).2 with hsl
  -- TwoSum of the low parts.
  obtain ⟨fth, ftl, ts, tR, -⟩ := twoSum_round fxl fyl (by linarith [abs_nonneg (toReal xh)])
  set th := (twoSum rne xl yl).1 with hth
  set tl := (twoSum rne xl yl).2 with htl
  -- Bounds of the intermediate values, for finiteness.
  have esh := sR.err
  have eth := tR.err
  rw [hu] at esh eth
  have bS := abs_add_le (toReal xh) (toReal yh)
  have bT := abs_add_le (toReal xl) (toReal yl)
  have bsh : |toReal sh| ≤ 2 ^ 125 + 2 ^ 101 := by
    have := abs_sub_abs_le_abs_sub (toReal sh) (toReal xh + toReal yh); linarith
  have bsl : |toReal sl| ≤ 2 ^ 102 := by
    rw [show toReal sl = -(toReal sh - (toReal xh + toReal yh)) by linarith, abs_neg]; linarith
  have bth : |toReal th| ≤ 2 ^ 103 := by
    have := abs_sub_abs_le_abs_sub (toReal th) (toReal xl + toReal yl); linarith
  -- `c = sl + th`.
  obtain ⟨fc, cR⟩ := add_round fsl fth (by linarith [abs_add_le (toReal sl) (toReal th)])
  set c := Binary32.add sl th with hc
  have ec := cR.err
  rw [hu] at ec
  have bc : |toReal c| ≤ 2 ^ 104 := by
    have := abs_sub_abs_le_abs_sub (toReal c) (toReal sl + toReal th)
    linarith [abs_add_le (toReal sl) (toReal th)]
  -- TwoSum of `sh` and `c`.
  obtain ⟨fvh, fvl, vs, vR, -⟩ := twoSum_round fsh fc (by linarith)
  set vh := (twoSum rne sh c).1 with hvh
  set vl := (twoSum rne sh c).2 with hvl
  have ev := vR.err
  rw [hu] at ev
  have bvh : |toReal vh| ≤ 2 ^ 125 + 2 ^ 105 := by
    have := abs_sub_abs_le_abs_sub (toReal vh) (toReal sh + toReal c)
    linarith [abs_add_le (toReal sh) (toReal c)]
  have bvl : |toReal vl| ≤ 2 ^ 102 := by
    rw [show toReal vl = -(toReal vh - (toReal sh + toReal c)) by linarith, abs_neg]
    linarith [abs_add_le (toReal sh) (toReal c)]
  have btl : |toReal tl| ≤ 2 ^ 103 := by
    rw [show toReal tl = -(toReal th - (toReal xl + toReal yl)) by linarith, abs_neg]; linarith
  -- `w = tl + vl`.
  obtain ⟨fw, wR⟩ := add_round ftl fvl (by linarith [abs_add_le (toReal tl) (toReal vl)])
  set w := Binary32.add tl vl with hw
  have ew := wR.err
  rw [hu] at ew
  have bw : |toReal w| ≤ 2 ^ 105 := by
    have := abs_sub_abs_le_abs_sub (toReal w) (toReal tl + toReal vl)
    linarith [abs_add_le (toReal tl) (toReal vl)]
  -- TwoSum of `vh` and `w`: the result.
  obtain ⟨-, -, zs, -, zn⟩ := twoSum_round fvh fw (by linarith)
  have e : add rne xh xl yh yl = twoSum rne vh w := rfl
  rw [e]
  refine ⟨zn, ?_⟩
  exact add_core (by rw [hu]; exact nx) (by rw [hu]; exact ny) ss sR ts tR cR vs vR wR zs

end FloatFloat
