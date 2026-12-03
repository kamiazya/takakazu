import FixedPoint.Kernel

/-!
# Negative controls, decided by the kernel

The derived plan of the instance (`sg_derive`: `f = 13`, inputs and output of width 17, a
32-bit accumulator) is sufficient. These controls show, on concrete inputs and by evaluation in
the kernel (`decide +kernel`), that the choices it makes matter:

* one fractional bit fewer (`f = 12`, the plan `planAt 12`) misses the tolerance: on a concrete
  input vector its result is more than `3/2000` from the exact value, for both roundings
  (`frac_fewer_misses`), and `errorOk 12` is false;
* one integer bit fewer in the input format (width 16) cannot hold the encoded input `4`, and
  the run fails with the `checked` policy (`input_fewer_overflows`);
* one integer bit fewer in the output format (width 16) cannot hold the result of the input
  `(-4, 4, 4, 4, -4)` (`output_fewer_overflows`);
* more fractional bits (`f = 15`) overflow the 32-bit accumulator on that input, which the
  check `accOk` excludes (`acc_overflows_at_15`).

What is not shown: that `f = 13` is the least number of fractional bits that meets the
tolerance on every input in the range. The error bound of `errorOk` is not attained, and the
controls at `f = 12` are single inputs.
-/

namespace FixedPoint

/-- The input `a / d`, encoded with the plan, run, and compared with the tolerance: `true` if the
run fails or its result is more than `tol / tden` from the exact value. -/
def misses (P : Problem) (pl : Plan) (as : List Int) (d : Nat) : Bool :=
  match pl.run P.mode (as.map (pl.encode · d)) with
  | none => true
  | some y => decide (P.tol * 2 ^ pl.frac * d * P.cden <
      P.tden * (y * d * P.cden - (2 ^ pl.frac : Nat) * dotInt P.coeffs as).natAbs)

/-- The derived plan meets the tolerance on these inputs (as `derive_sound` proves for all). -/
theorem frac13_meets :
    misses (sg .nearestEven) sgPlan [65536, -65530, -65530, -65530, 65530] 16384 = false ∧
      misses (sg .floor) sgPlan [-65536, 65533, 65533, 65533, -65536] 16384 = false := by
  decide +kernel

/-- One fractional bit fewer misses the tolerance: with `f = 12`, the inputs
`(4, -65530/16384, -65530/16384, -65530/16384, 65530/16384)` give an error of about
`1.583 · 10^-3` with nearest-even, and `(-4, 65533/16384, 65533/16384, 65533/16384, -4)`
about `1.585 · 10^-3` with floor, more than `3/2000`. The run itself does not fail. -/
theorem frac_fewer_misses :
    (sg .nearestEven).errorOk 12 = false ∧ (sg .floor).errorOk 12 = false ∧
      ((sg .nearestEven).planAt 12).run .nearestEven
          ([65536, -65530, -65530, -65530, 65530].map (((sg .nearestEven).planAt 12).encode · 16384)) ≠
        none ∧
      misses (sg .nearestEven) ((sg .nearestEven).planAt 12) [65536, -65530, -65530, -65530, 65530]
        16384 = true ∧
      ((sg .floor).planAt 12).run .floor
          ([-65536, 65533, 65533, 65533, -65536].map (((sg .floor).planAt 12).encode · 16384)) ≠ none ∧
      misses (sg .floor) ((sg .floor).planAt 12) [-65536, 65533, 65533, 65533, -65536] 16384 = true := by
  decide +kernel

/-- One integer bit fewer in the input format: `4` is encoded as `32768`, which the signed
16-bit format with 13 fractional bits (`Q2.13`) does not hold; the derived width 17 does. -/
theorem input_fewer_overflows :
    sgPlan.encode 4 1 = 32768 ∧
      (⟨true, 16, 13⟩ : Format).fit .checked 32768 = none ∧
      sgPlan.input.fit .checked 32768 = some 32768 ∧
      ({ sgPlan with input := ⟨true, 16, 13⟩ } : Plan).run .nearestEven
        ([4, 4, 4, 4, 4].map (sgPlan.encode · 1)) = none := by
  decide +kernel

/-- One integer bit fewer in the output format: the input `(-4, 4, 4, 4, -4)` gives the result
`44004 · 2^-13` (about `5.37`), which the signed 16-bit format does not hold. -/
theorem output_fewer_overflows :
    sgPlan.run .nearestEven ([-4, 4, 4, 4, -4].map (sgPlan.encode · 1)) = some 44004 ∧
      ({ sgPlan with output := ⟨true, 16, 13⟩ } : Plan).run .nearestEven
        ([-4, 4, 4, 4, -4].map (sgPlan.encode · 1)) = none := by
  decide +kernel

/-- More fractional bits overflow the 32-bit accumulator: with `f = 15` the sum of products of
`(-4, 4, 4, 4, -4)` is `5767692288 > 2^31 - 1`; `accOk 15` is false and the checked run
fails. -/
theorem acc_overflows_at_15 :
    (sg .nearestEven).accOk 15 = false ∧
      dotInt ((sg .nearestEven).qcoeffs 15) ([-4, 4, 4, 4, -4].map (((sg .nearestEven).planAt 15).encode · 1)) =
        5767692288 ∧
      ((sg .nearestEven).planAt 15).run .nearestEven
        ([-4, 4, 4, 4, -4].map (((sg .nearestEven).planAt 15).encode · 1)) = none := by
  decide +kernel

/-- Ties of the result's rounding: nearest-even rounds `1.5` and `2.5` units (sums `12288` and
`20480` with 13 fractional bits) to `2` and `-1.5`, `-2.5` to `-2`; floor rounds `-1.5` to `-2`
and trunc to `-1`. -/
theorem ties_even :
    divRound .nearestEven 12288 (2 ^ 13) = 2 ∧ divRound .nearestEven 20480 (2 ^ 13) = 2 ∧
      divRound .nearestEven (-12288) (2 ^ 13) = -2 ∧ divRound .nearestEven (-20480) (2 ^ 13) = -2 ∧
      divRound .floor (-12288) (2 ^ 13) = -2 ∧ divRound .trunc (-12288) (2 ^ 13) = -1 := by
  decide

end FixedPoint
