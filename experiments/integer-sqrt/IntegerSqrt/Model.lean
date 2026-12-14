import Evidentc.Target.Binary32

/-!
# The integer square root, and its digit recurrence

The model is `isqrt n = ⌊√n⌋` on the natural numbers: the `r` with `r² ≤ n < (r + 1)²`
(`isqrt_spec`), which is unique (`isqrt_unique`). It is `Evidentc.Binary32.natSqrt`, the integer
square root that the shared library already defines for its binary32 square root, with its
specification `Evidentc.Binary32.natSqrt_spec`; nothing is defined again here.

Searched before defining (Lean v4.19.0): `Init` and `Std` have no integer square root (a search
for `sqrt` finds the opaque `Float.sqrt` and `Float32.sqrt`); Batteries has `Nat.sqrt` (Newton's
method by well-founded recursion) and mathlib proves its lemmas, as the documentation of
`Evidentc.Binary32.natSqrt` records, which this package cannot use (Lean core and evidentc
only; no copy of mathlib was consulted for this experiment); evidentc has
`Evidentc.Binary32.natSqrt`, used here; no other experiment defines one.

`isqrtBits n k r` is the digit recurrence (one result bit per step, from bit `k - 1` down to bit
`0`): the candidate `t = r + 2^j` replaces `r` when `t² ≤ n`. From `r² ≤ n < (r + 2^k)²` it ends
at the square root (`isqrtBits_spec`), so `k` steps from `0` compute `isqrt n` for every
`n < 4^k` (`isqrtBits_eq`), and 16 steps for every `n < 2^32` (`isqrtBits_u32`). The largest
square that the recurrence forms is `t²` for a candidate `t ≤ 2^k - 1`; `(r + 1)²` is never
computed, it only occurs in the specification, over the natural numbers.
-/

namespace IntegerSqrt

/-- `⌊√n⌋`, the integer square root: `Evidentc.Binary32.natSqrt`. -/
def isqrt (n : Nat) : Nat := Evidentc.Binary32.natSqrt n

/-- `isqrt n` is the `r` with `r² ≤ n < (r + 1)²`. -/
theorem isqrt_spec (n : Nat) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) :=
  Evidentc.Binary32.natSqrt_spec n

/-- A square at most `n` has a root at most `isqrt n`. -/
theorem le_isqrt {n r : Nat} (h : r * r ≤ n) : r ≤ isqrt n := by
  apply Nat.le_of_not_lt
  intro hc
  have hc' : isqrt n + 1 ≤ r := hc
  have h1 := Nat.mul_le_mul hc' hc'
  have h2 := (isqrt_spec n).2
  omega

/-- A square above `n` has a root above `isqrt n`. -/
theorem isqrt_lt {n r : Nat} (h : n < r * r) : isqrt n < r := by
  apply Nat.lt_of_not_le
  intro hc
  have h1 := Nat.mul_le_mul hc hc
  have h2 := (isqrt_spec n).1
  omega

/-- The specification determines the value. -/
theorem isqrt_unique {n r : Nat} (h1 : r * r ≤ n) (h2 : n < (r + 1) * (r + 1)) : r = isqrt n := by
  have a := le_isqrt h1
  have b := isqrt_lt h2
  omega

/-- `isqrt` is monotone. -/
theorem isqrt_mono {m n : Nat} (h : m ≤ n) : isqrt m ≤ isqrt n :=
  le_isqrt (Nat.le_trans (isqrt_spec m).1 h)

/-- The digit recurrence: `k` steps, for the bits `k - 1` down to `0`, from the partial root
`r`. -/
def isqrtBits (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => isqrtBits n k (if (r + 2 ^ k) * (r + 2 ^ k) ≤ n then r + 2 ^ k else r)

/-- From a partial root `r` with `r² ≤ n < (r + 2^k)²`, `k` steps end at the square root. -/
theorem isqrtBits_spec (n : Nat) : ∀ (k r : Nat), r * r ≤ n → n < (r + 2 ^ k) * (r + 2 ^ k) →
    isqrtBits n k r * isqrtBits n k r ≤ n ∧ n < (isqrtBits n k r + 1) * (isqrtBits n k r + 1)
  | 0, r, h1, h2 => ⟨h1, by simpa [isqrtBits] using h2⟩
  | k + 1, r, h1, h2 => by
    rw [isqrtBits]
    split
    · next h =>
      have e : r + 2 ^ k + 2 ^ k = r + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      exact isqrtBits_spec n k _ h (by rw [e]; exact h2)
    · next h => exact isqrtBits_spec n k r h1 (Nat.lt_of_not_le h)

/-- `k` steps from `0` compute the square root of every `n < 4^k`. -/
theorem isqrtBits_eq (n k : Nat) (h : n < 2 ^ k * 2 ^ k) : isqrtBits n k 0 = isqrt n :=
  have s := isqrtBits_spec n k 0 (by simp) (by simpa using h)
  isqrt_unique s.1 s.2

/-- 16 steps compute the square root of every `u32`. -/
theorem isqrtBits_u32 (n : Nat) (h : n < 2 ^ 32) : isqrtBits n 16 0 = isqrt n :=
  isqrtBits_eq n 16 h

/-- The square root of a `u32` is below `2^16`. -/
theorem isqrt_u32_lt (n : Nat) (h : n < 2 ^ 32) : isqrt n < 65536 :=
  isqrt_lt (Nat.lt_of_lt_of_le h (by decide))

end IntegerSqrt
