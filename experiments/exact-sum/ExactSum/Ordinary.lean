import ExactSum.Policy

/-!
# Ordinary summation depends on the order

The ordinary sum adds the inputs one at a time in binary32, rounding after each addition
(`ordinarySum`, with `Evidentc.Binary32.add`, round-to-nearest-even). Its result depends on
the order of the inputs, and so on how a parallel reduction groups them. Three lists and a
permutation of each show it (`ties_order_dependent`, `cancellation_order_dependent`,
`overflow_order_dependent`), decided by the kernel; on each pair `reproSum` is the same by
`reproSum_perm`, and its value is given.

This module depends on Lean core and the shared evidentc library only.
-/

namespace ExactSum

open Evidentc Evidentc.Binary32

/-- The sequential sum, left to right, rounding after each addition; `+0` for no input. -/
def ordinarySum : List (BitVec 32) → BitVec 32
  | [] => 0
  | x :: xs => xs.foldl Binary32.add x

/-- `2^24`, `1` and `-1`, `2^100`, the largest finite value, and `2^24 + 2`. -/
def two24 : BitVec 32 := 0x4B800000
def one : BitVec 32 := 0x3F800000
def two100 : BitVec 32 := 0x71800000
def negTwo100 : BitVec 32 := 0xF1800000
def maxF : BitVec 32 := 0x7F7FFFFF
def negMaxF : BitVec 32 := 0xFF7FFFFF

/-- Ties: `2^24 + 1 + 1` is `2^24` left to right (each `+ 1` is a tie, rounded to even), and
`2^24 + 2` with the ones added first; the exact sum is `2^24 + 2` (`0x4B800001`). -/
theorem ties_order_dependent :
    ordinarySum [two24, one, one] = 0x4B800000 ∧ ordinarySum [one, one, two24] = 0x4B800001 ∧
      reproSum [two24, one, one] = 0x4B800001 ∧ reproSum [one, one, two24] = 0x4B800001 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [← reproSum_perm (by decide : [two24, one, one].Perm [one, one, two24])]
  decide +kernel

/-- Cancellation: `2^100 + 1 - 2^100` is `0` left to right and `1` with the large values
added first; the exact sum is `1`. -/
theorem cancellation_order_dependent :
    ordinarySum [two100, one, negTwo100] = 0 ∧ ordinarySum [two100, negTwo100, one] = one ∧
      reproSum [two100, one, negTwo100] = one ∧ reproSum [two100, negTwo100, one] = one := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [← reproSum_perm (by decide : [two100, one, negTwo100].Perm [two100, negTwo100, one])]
  decide +kernel

/-- Overflow: `max + max - max` is `+∞` left to right and `max` in the other order; the exact
sum is `max`. -/
theorem overflow_order_dependent :
    ordinarySum [maxF, maxF, negMaxF] = inf false ∧ ordinarySum [maxF, negMaxF, maxF] = maxF ∧
      reproSum [maxF, maxF, negMaxF] = maxF ∧ reproSum [maxF, negMaxF, maxF] = maxF := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [← reproSum_perm (by decide : [maxF, maxF, negMaxF].Perm [maxF, negMaxF, maxF])]
  decide +kernel

end ExactSum
