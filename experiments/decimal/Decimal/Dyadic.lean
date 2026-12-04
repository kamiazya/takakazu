import Evidentc.Target.Binary32

/-!
# One tenth is not a dyadic rational

A binary fixed-point or floating-point value is a dyadic rational `m / 2^k`. `not_dyadic`
proves that `a / 10` is none of them when `5` does not divide `a`: `10 · m ≠ a · 2^k` for every
integer `m` and every `k`. In particular `1/10`, `2/10` and `3/10` (`tenth_not_dyadic`) have no
exact binary representation of any width, while a decimal value of scale 1 holds them as the
integers `1`, `2` and `3`.

For binary32, `Evidentc.Binary32.units x` is the magnitude of a finite `x` in units of
`2^-149`, so `binary32_no_tenth` states that no binary32 value has the magnitude `a / 10`, and
`binary32_tenth` gives the values that the model of binary32 in the evidentc library (round to
nearest, ties to even) computes for the literals `0.1`, `0.2` and `0.3`.
-/

namespace Decimal

/-- A power of two is not a multiple of five. -/
theorem two_pow_mod_five (k : Nat) : 2 ^ k % 5 ≠ 0 := by
  have h : 2 ^ k % 5 = 1 ∨ 2 ^ k % 5 = 2 ∨ 2 ^ k % 5 = 3 ∨ 2 ^ k % 5 = 4 := by
    induction k with
    | zero => exact Or.inl rfl
    | succ n ih => rw [Nat.pow_succ]; omega
  omega

/-- `a / 10` is not a dyadic rational when `5` does not divide `a`: no integer `m` and no `k`
give `m / 2^k = a / 10`, written `10 · m ≠ a · 2^k`. -/
theorem not_dyadic {a : Nat} (ha : a % 5 ≠ 0) (m : Int) (k : Nat) :
    10 * m ≠ (a : Int) * 2 ^ k := by
  have h2 := two_pow_mod_five k
  have hN : a * 2 ^ k % 5 ≠ 0 := by
    rw [Nat.mul_mod]
    have hx : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    have hy : 2 ^ k % 5 = 1 ∨ 2 ^ k % 5 = 2 ∨ 2 ^ k % 5 = 3 ∨ 2 ^ k % 5 = 4 := by omega
    rcases hx with h | h | h | h <;> rcases hy with h' | h' | h' | h' <;> rw [h, h'] <;> decide
  have hc : (a : Int) * 2 ^ k = ((a * 2 ^ k : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_pow]; rfl
  rw [hc]
  omega

/-- `1/10`, `2/10` and `3/10` are not dyadic rationals. -/
theorem tenth_not_dyadic (m : Int) (k : Nat) :
    10 * m ≠ 2 ^ k ∧ 10 * m ≠ 2 * 2 ^ k ∧ 10 * m ≠ 3 * 2 ^ k := by
  have h1 := not_dyadic (a := 1) (by decide) m k
  have h2 := not_dyadic (a := 2) (by decide) m k
  have h3 := not_dyadic (a := 3) (by decide) m k
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

open Evidentc in
/-- No binary32 value has the magnitude `a / 10` when `5` does not divide `a`: the magnitude of
a finite `x` is `Binary32.units x` units of `2^-149`. -/
theorem binary32_no_tenth {a : Nat} (ha : a % 5 ≠ 0) (x : BitVec 32) :
    10 * (Binary32.units x : Int) ≠ (a : Int) * 2 ^ 149 :=
  not_dyadic ha _ 149

end Decimal

namespace Decimal

open Evidentc in
/-- What the binary32 model of the evidentc library (round to nearest, ties to even) gives for
tenths. The literal `0.1` is the word `0x3DCCCCCD`, whose value is above `1/10`. The rounded
sum `0.1 + 0.2` happens to be the word of the literal `0.3` (the two rounding errors cancel in
this format), but `0.3 + 0.4` is not the word of the literal `0.7`, and neither is
`0.1 + 0.6`. -/
theorem binary32_tenth :
    Binary32.ofDecimal 1 1 = 0x3DCCCCCD ∧
      2 ^ 149 < 10 * Binary32.units (Binary32.ofDecimal 1 1) ∧
      Binary32.add (Binary32.ofDecimal 1 1) (Binary32.ofDecimal 2 1) = Binary32.ofDecimal 3 1 ∧
      Binary32.add (Binary32.ofDecimal 3 1) (Binary32.ofDecimal 4 1) ≠ Binary32.ofDecimal 7 1 ∧
      Binary32.add (Binary32.ofDecimal 1 1) (Binary32.ofDecimal 6 1) ≠ Binary32.ofDecimal 7 1 := by
  decide +kernel

end Decimal
