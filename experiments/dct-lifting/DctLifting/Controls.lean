import DctLifting.Word

/-!
# Negative controls of the lifting transform

Every statement is about concrete inputs and is decided by the kernel.

The signal is `x = (3, 1, 4, 1, 5, 9, 2, 6)`, with the 5/3 coefficients
`s = (2, 3, 6, 5)`, `d = (-2, -3, 6, 4)` (`example_coefficients`).

* An inverse whose update step rounds differently from the forward transform does not
  reconstruct: toward zero instead of toward −∞ (`mismatched_rounding_trunc`), or without the
  offset `+ 2` (`mismatched_rounding_offset`).
* An inverse with another boundary extension than the forward transform fails at the ends of
  the signal and only there: with zeros beyond the ends, the first and the last sample are wrong
  (`wrong_boundary_zero`; on a ramp of twelve samples only the last, `wrong_boundary_ramp`);
  with the periodic extension the first two and the last (`wrong_boundary_periodic`).
  What matters for reconstruction is that both directions use the same extension: with zeros in
  both, the transform is again exactly reversible (`zero_extension_consistent`, an instance of
  `liftInv_liftFwd`). The symmetric extension is the one that the model and the kernel state.
* On words, outside the range of the no-overflow theorem (`wfwd53_ofInt`, magnitude at most
  `2^29 - 1`), the coefficients are not those of the integer model: at magnitude `2^29` the sum
  of the update step wraps (`overflow_at_2_pow_29`). Reconstruction on words still holds there
  (`winv53_wfwd53`).
-/

namespace DctLifting

/-- `⌊(a + b + 2) / 4⌋` rounded toward zero instead of toward −∞. -/
def quarterTrunc (a b : Int) : Int := (a + b + 2).tdiv 4

/-- The update without its rounding offset. -/
def quarterNoOffset (a b : Int) : Int := (a + b) / 4

/-- Zeros beyond the ends. -/
def zeroExt (l : List Int) (i : Int) : Int := if 0 ≤ i ∧ i < l.length then l.getD i.toNat 0 else 0

/-- The periodic extension. -/
def perExt (l : List Int) (i : Int) : Int := l.getD (i % l.length).toNat 0

/-- The 5/3 synthesis with the update `U` and the extension `E`. -/
def synthesisWith (U : Int → Int → Int) (E : List Int → Int → Int) (c : List Int × List Int) :
    List Int :=
  merge (liftInv (· + ·) (· - ·) half U E c.1 c.2).1 (liftInv (· + ·) (· - ·) half U E c.1 c.2).2

theorem synthesisWith_model (c : List Int × List Int) :
    synthesisWith quarter (sym 0) c = synthesis53 c := rfl

theorem example_coefficients :
    analysis53 [3, 1, 4, 1, 5, 9, 2, 6] = ([2, 3, 6, 5], [-2, -3, 6, 4]) := by decide +kernel

theorem mismatched_rounding_trunc :
    synthesisWith quarterTrunc (sym 0) (analysis53 [3, 1, 4, 1, 5, 9, 2, 6]) =
      [2, 0, 3, 1, 5, 9, 2, 6] := by decide +kernel

theorem mismatched_rounding_offset :
    synthesisWith quarterNoOffset (sym 0) (analysis53 [3, 1, 4, 1, 5, 9, 2, 6]) =
      [3, 2, 5, 2, 6, 10, 3, 7] := by decide +kernel

theorem wrong_boundary_zero :
    synthesisWith quarter zeroExt (analysis53 [3, 1, 4, 1, 5, 9, 2, 6]) =
      [2, 1, 4, 1, 5, 9, 2, 5] := by decide +kernel

theorem wrong_boundary_periodic :
    synthesisWith quarter perExt (analysis53 [3, 1, 4, 1, 5, 9, 2, 6]) =
      [1, 0, 4, 1, 5, 9, 2, 5] := by decide +kernel

theorem wrong_boundary_ramp :
    synthesisWith quarter zeroExt (analysis53 [10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120]) =
      [10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 65] := by decide +kernel

/-- The same extension in both directions reconstructs, whatever it is: here zeros. -/
theorem zero_extension_consistent (s d : List Int) :
    liftInv (· + ·) (· - ·) half quarter zeroExt
        (liftFwd (· + ·) (· - ·) half quarter zeroExt s d).1
        (liftFwd (· + ·) (· - ·) half quarter zeroExt s d).2 = (s, d) :=
  liftInv_liftFwd _ _ _ _ _ (fun a b => by omega) (fun a b => by omega) s d

/-- At magnitude `2^29` the transform on words differs from the integer model: for
`x = (-2^29, 2^29, -2^29, 2^29)` the low-pass coefficients are `(0, 0)`, and the words hold
`(-2^30, -2^30)`. -/
theorem overflow_at_2_pow_29 :
    (fwd53 [-536870912, -536870912] [536870912, 536870912]).1 = [0, 0] ∧
      (wfwd53 ([-536870912, -536870912].map (BitVec.ofInt 32))
        ([536870912, 536870912].map (BitVec.ofInt 32))).1.map BitVec.toInt =
        [-1073741824, -1073741824] := by decide +kernel

end DctLifting
