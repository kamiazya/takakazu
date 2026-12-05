import BatchFailures.Lowering

/-!
# Falsification controls of the lowered batch

The controls of PREREGISTRATION.md, addendum B.4. Each is a variant of `program`; its words are
`result` (`run_variant`, for every `N` and array), and each theorem shows, on a batch of two
elements with the bound `10` decided by the kernel, that the property it targets fails. The
driver of `check.sh` runs the same variants, lowered to Rust, on the vectors and must report
the verdict `fail` for each.
-/

namespace BatchFailures.Layout.Controls

open Evidentc Evidentc.Outcomes BatchFailures BatchFailures.Layout

/-- A batch whose only failure is its last element: `1 + 3` succeeds, `2 + 9` exceeds `10`. -/
def lastFails : List (BitVec 32) := [1, 2, 3, 9, 0, 0, 0, 0, 0, 0]

/-- A batch with no failure. -/
def noneFails : List (BitVec 32) := [1, 2, 3, 4, 0, 0, 0, 0, 0, 0]

/-- A batch with different failures at its two elements: `0xFFFFFFFF + 1` wraps (`overflow`),
`2 + 9` exceeds `10` (`limit`). -/
def bothFail : List (BitVec 32) := [0xFFFFFFFF, 2, 1, 9, 0, 0, 0, 0, 0, 0]

/-! ## Lost failure: the aggregation loop skips the last element -/

/-- The variant `lost` reports neither the identity nor the index of the failure: its mask and
sentinel words differ from those of the reference. -/
theorem lost_misses :
    (program 2 10 lost).run lastFails = some (result 2 10 lastFails lost) ∧
      cell (result 2 10 lastFails lost) 8 = 0 ∧
      cell (expected 2 10 lastFails) 8 = 2 ∧
      decode 2 (cell (result 2 10 lastFails lost) 9).toNat = none ∧
      minFailingIndex (reference (elem 10) (pairs 2 lastFails)) = some 1 :=
  ⟨run_variant 2 10 lastFails lost (by decide) rfl, by decide, by decide, by decide, by decide⟩

/-! ## Reordered non-commutative aggregation -/

/-- Keeping the first failure visited: in input order it is the identity at the minimum
failing index (`overflow`, status `1`), in reverse order it is `limit` (status `2`). -/
theorem firstVisited_order_dependent :
    (program 2 10 firstForward).run bothFail = some (result 2 10 bothFail firstForward) ∧
      (program 2 10 firstReverse).run bothFail = some (result 2 10 bothFail firstReverse) ∧
      cell (result 2 10 bothFail firstForward) 8 = 1 ∧
      cell (result 2 10 bothFail firstReverse) 8 = 2 ∧
      minFailingIndex (reference (elem 10) (pairs 2 bothFail)) = some 0 ∧
      cell (expected 2 10 bothFail) 4 = 1 :=
  ⟨run_variant 2 10 bothFail firstForward (by decide) rfl,
    run_variant 2 10 bothFail firstReverse (by decide) rfl,
    by decide, by decide, by decide, by decide⟩

/-! ## Sentinel collision: the sentinel `N - 1` is an index -/

/-- With the sentinel `N - 1`, a batch with no failure and a batch whose only failure is its
last element leave the same sentinel word, though their minimum failing indices differ; so the
word does not realize `minFailingIndex`. -/
theorem sentinel_collides :
    (program 2 10 sentinelInRange).run noneFails = some (result 2 10 noneFails sentinelInRange) ∧
      (program 2 10 sentinelInRange).run lastFails = some (result 2 10 lastFails sentinelInRange) ∧
      cell (result 2 10 noneFails sentinelInRange) 9 = cell (result 2 10 lastFails sentinelInRange) 9 ∧
      minFailingIndex (reference (elem 10) (pairs 2 noneFails)) = none ∧
      minFailingIndex (reference (elem 10) (pairs 2 lastFails)) = some 1 :=
  ⟨run_variant 2 10 noneFails sentinelInRange (by decide) rfl,
    run_variant 2 10 lastFails sentinelInRange (by decide) rfl,
    by decide, by decide, by decide⟩

end BatchFailures.Layout.Controls
