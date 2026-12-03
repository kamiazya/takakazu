import Evidentc.Target.Binary32

/-!
# Rounding an integer number of units with a round bit and a sticky bit

`Evidentc.Binary32.roundMag p q` rounds the rational `p / q` (in units of `2^-149`) to the
magnitude bits of the nearest binary32 value, ties to even, comparing the remainder with half
the spacing. An accumulator holds an integer (`q = 1`), and code rounds it from its bits:
with `s` the number of low bits that do not fit in the 24-bit significand, the significand is
`p >> s`, the round bit is bit `s - 1`, and the sticky bit says whether any lower bit is set.
`roundBits` is that formulation, and `roundBits_eq` proves that it is `roundMag p 1`.

This module depends on Lean core and the shared evidentc library only.
-/

namespace ExactSum

open Evidentc Evidentc.Binary32

/-- The magnitude bits of the binary32 value nearest to `p` units of `2^-149` (ties to even),
or `infMag` on overflow, computed from the round bit and the sticky bit. -/
def roundBits (p : Nat) : Nat :=
  let s := log2 p - 23
  let m₀ := p / 2 ^ s
  let roundBit := s ≠ 0 ∧ p / 2 ^ (s - 1) % 2 = 1
  let sticky := p % 2 ^ (s - 1) ≠ 0
  let m := if roundBit ∧ (sticky ∨ m₀ % 2 = 1) then m₀ + 1 else m₀
  min (s * 2 ^ 23 + m) infMag

/-- The round-bit and sticky-bit test is the comparison of the remainder with half the
spacing, for a spacing `h * 2`. -/
theorem roundUp_iff (p h m₀ : Nat) (hh : 0 < h) :
    (h * 2 < 2 * (p % (h * 2)) ∨ (2 * (p % (h * 2)) = h * 2 ∧ m₀ % 2 = 1)) ↔
      (p / h % 2 = 1 ∧ (p % h ≠ 0 ∨ m₀ % 2 = 1)) := by
  rw [Nat.mod_mul]
  have hr : p % h < h := Nat.mod_lt _ hh
  rcases (by omega : p / h % 2 = 0 ∨ p / h % 2 = 1) with hb | hb
  · rw [hb]; simp; omega
  · rw [hb]; simp; omega

/-- `roundBits` is the round-to-nearest-even of the shared library on integers. -/
theorem roundBits_eq (p : Nat) : roundBits p = roundMag p 1 := by
  unfold roundBits roundMag
  simp only [Nat.div_one, Nat.one_mul]
  generalize log2 p - 23 = s
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp [Nat.mod_one]
  · have hpow : 2 ^ s = 2 ^ (s - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    have key := roundUp_iff p (2 ^ (s - 1)) (p / 2 ^ s) (Nat.pow_pos (by decide))
    rw [← hpow] at key
    have hs0 : s ≠ 0 := by omega
    have hc : (s ≠ 0 ∧ p / 2 ^ (s - 1) % 2 = 1) ∧ (p % 2 ^ (s - 1) ≠ 0 ∨ p / 2 ^ s % 2 = 1) ↔
        (2 ^ s < 2 * (p % 2 ^ s) ∨ (2 * (p % 2 ^ s) = 2 ^ s ∧ p / 2 ^ s % 2 = 1)) := by
      rw [hpow] at key ⊢
      rw [key]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hs0, h1⟩, h2⟩
    simp only [hc]

end ExactSum
