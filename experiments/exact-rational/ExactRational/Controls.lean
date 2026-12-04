import ExactRational.Rational

/-!
# Concrete instances and negative controls

Evaluated by the kernel (`decide +kernel`) on the limb operations themselves: instances that
show the hypotheses of the theorems are satisfiable and the bounds are reached, and controls
that give the value that each operation returns where a hypothesis is dropped.
-/

namespace ExactRational.Controls

open Limbs

/-- `1/2`, `1/3` and `-1/2` as data. -/
def half : Q := ⟨⟨false, [1]⟩, [2]⟩
def third : Q := ⟨⟨false, [1]⟩, [3]⟩
def negHalf : Q := ⟨⟨true, [1]⟩, [2]⟩
def zero : Q := ⟨⟨false, []⟩, [1]⟩

/-- `1/2 + 1/3 = 5/6`, `1/2 · 1/3 = 1/6` and `(1/2) / (1/3) = 3/2`. -/
theorem half_third :
    (Q.add half third).toFrac = ⟨5, 6⟩ ∧ (Q.mul half third).toFrac = ⟨1, 6⟩ ∧
      (Q.div half third).map Q.toFrac = some ⟨3, 2⟩ := by decide +kernel

/-- Unreduced operands are accepted: `2/4 + 3/9 = 5/6`. -/
theorem unreduced_operands :
    (Q.add ⟨⟨false, [2]⟩, [4]⟩ ⟨⟨false, [3]⟩, [9]⟩).toFrac = ⟨5, 6⟩ := by decide +kernel

/-- `1/2 + (-1/2)` is the canonical zero, not a negative zero. -/
theorem sum_to_zero : Q.add half negHalf = zero ∧ Q.add negHalf half = zero := by decide +kernel

/-- Division by a rational with numerator zero fails, also by a non-canonical or negative
zero; the sign of a negative divisor moves to the numerator: `(1/2) / (-1/2) = -1/1`. -/
theorem div_zero :
    Q.div half zero = none ∧ Q.div half ⟨⟨true, [0, 0]⟩, [7]⟩ = none ∧
      (Q.div half negHalf).map Q.toFrac = some ⟨-1, 1⟩ := by decide +kernel

/-- A carry through every limb: `(2^96 - 1) + 1 = 2^96`, four limbs from three. -/
theorem carry_chain :
    add [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF] [1] = [0, 0, 0, 1] := by decide +kernel

/-- The largest product of two limbs pairs: `(2^64 - 1)^2 = 2^128 - 2^65 + 1`, four limbs. -/
theorem mul_max :
    mul [0xFFFFFFFF, 0xFFFFFFFF] [0xFFFFFFFF, 0xFFFFFFFF] = [1, 0, 0xFFFFFFFE, 0xFFFFFFFF] := by
  decide +kernel

/-- The bounds on the limbs of a sum and of a product are reached. -/
theorem length_bounds_reached :
    (add [0xFFFFFFFF] [1]).length = 1 + 1 ∧
      (mul [0xFFFFFFFF, 0xFFFFFFFF] [0xFFFFFFFF, 0xFFFFFFFF]).length = 2 + 2 := by
  decide +kernel

/-- Denominators grow as their product where the operands share no factor: the sum of
`1/(2^64 - 1)` and `1/(2^64 - 2)` has a denominator of `2 + 2 = 4` limbs, the bound of
`Q.add_den_length_le`. Its numerator has 3 limbs, one below the bound
`max (1 + 2) (1 + 2) + 1 = 4` of `Q.add_num_length_le`; `add_num_bound_reached` reaches that
bound. -/
theorem growth_reached :
    (Q.add ⟨⟨false, [1]⟩, [0xFFFFFFFF, 0xFFFFFFFF]⟩ ⟨⟨false, [1]⟩, [0xFFFFFFFE, 0xFFFFFFFF]⟩) =
      ⟨⟨false, [0xFFFFFFFD, 0xFFFFFFFF, 1]⟩, [2, 0, 0xFFFFFFFD, 0xFFFFFFFF]⟩ := by
  decide +kernel

/-- The bound of `Q.add_num_length_le` on the numerator of a sum is reached: the sum of
`(2^32 - 1)/(2^32 - 2)` and `(2^32 - 1)/(2^32 - 3)`, numerators and denominators of one limb,
has a numerator of `max (1 + 1) (1 + 1) + 1 = 3` limbs; its denominator has `1 + 1 = 2`
limbs, the bound of `Q.add_den_length_le`. -/
theorem add_num_bound_reached :
    (Q.add ⟨⟨false, [0xFFFFFFFF]⟩, [0xFFFFFFFE]⟩ ⟨⟨false, [0xFFFFFFFF]⟩, [0xFFFFFFFD]⟩) =
      ⟨⟨false, [5, 0xFFFFFFF9, 1]⟩, [6, 0xFFFFFFFB]⟩ := by
  decide +kernel

/-- Control: without the condition `b ≤ a`, the limb subtraction wraps (`0 - 1` gives
`2^32 - 1`), so `toNat_sub` needs its hypothesis. -/
theorem sub_wraps : toNat (sub [0] [1]) = 2 ^ 32 - 1 := by decide +kernel

/-- `1/0` as data: no operation rejects it. -/
def oneOverZero : Q := ⟨⟨false, [1]⟩, []⟩

/-- Control: a denominator `0` is not rejected and not repaired. `reduce`, `Q.add` and `Q.mul`
return a fraction with the denominator `0`, which is not normal, so `toFrac_reduce` and the
theorems of `Q.add` and `Q.mul` need their positive denominators; `Q.div` by `1/0` returns
`0/1`, and `Q.div` of `1/0` returns `1/0`. -/
theorem zero_den_not_rejected :
    (reduce ⟨false, [1]⟩ []).toFrac = ⟨1, 0⟩ ∧ (Q.add half oneOverZero).toFrac = ⟨1, 0⟩ ∧
      (Q.mul half oneOverZero).toFrac = ⟨1, 0⟩ ∧
      (Q.div half oneOverZero).map Q.toFrac = some ⟨0, 1⟩ ∧
      (Q.div oneOverZero half).map Q.toFrac = some ⟨1, 0⟩ := by
  decide +kernel

/-- Control: the limb division does not reject a divisor `0`, and does not follow `Nat`
(`5 / 0 = 0`): the quotient is all ones (`2^32 - 1` for a dividend of one limb) and the
remainder is the dividend, so `toNat_divMod` needs its non-zero divisor. -/
theorem limb_div_by_zero :
    div [5] [] = [0xFFFFFFFF] ∧ (divMod [5] []).2 = [5] ∧
      toNat [5] / toNat ([] : List Limb) = 0 := by
  decide +kernel

/-- Control: in the model, a quotient by a fraction with the numerator `0` has the denominator
`0`, so it is not a fraction of a rational number (`Frac.div_den_pos`). -/
theorem model_div_zero : Frac.div ⟨1, 2⟩ ⟨0, 1⟩ = ⟨0, 0⟩ := by decide +kernel

/-- Control: dropping the second carry of a limb sum gives a wrong sum. With a carry into the
limb and a limb sum of `2^32 - 1`, the carry out comes only from adding the carry in:
`(2^32 - 1) + (2^32 · (2^32 - 1) + 1)`. -/
theorem second_carry_needed :
    add [0xFFFFFFFF, 0] [1, 0xFFFFFFFF] = [0, 0, 1] ∧
      Evidentc.Ir.U64.carry (0 : Limb) 0xFFFFFFFF = 0 := by decide +kernel

end ExactRational.Controls
