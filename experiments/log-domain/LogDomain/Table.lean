import LogDomain.Defs

/-!
# Integer certificates of the tables

`rootL / rootD ≤ 2^(1/64) ≤ rootH / rootD` (`root_enclosure`: the 64th powers enclose `2`),
with `rootD = 2^96` and `rootH = rootL + 1`. Write `lo`, `hi` for the two rationals and `s`
for `2^(1/64)`. For an entry `T = addTable[d]`, the inequalities
`s^(2T - 1) ≤ (1 + s^(-d))^2 ≤ s^(2T + 1)` (read in logarithms, not stated in Lean: `T` is an
integer nearest to `64 · log2(1 + 2^(-d/64))`) follow from

* `hi^(2T + 2d) ≤ lo · (lo^d + 1)^2` and
* `(hi^d + 1)^2 ≤ lo^(2T + 1 + 2d)`;

and for an entry `U = subTable[d]` (`d ≥ 1`), the inequalities
`s^(-2U - 1) ≤ (1 - s^(-d))^2 ≤ s^(-2U + 1)` (read in logarithms, not stated in Lean: `U` is an
integer nearest to `-64 · log2(1 - 2^(-d/64))`) follow from

* `hi^(2d) ≤ lo^(2U + 1) · (lo^d - 1)^2` and
* `hi^(2U) · (hi^d - 1)^2 ≤ lo^(2d + 1)`.

`addOk` and `subOk` are these four inequalities with the denominators multiplied out, on
natural numbers; `addTable_ok` and `subTable_ok` evaluate them on every entry in the kernel
(`decide +kernel`: the kernel's arithmetic of natural numbers, on numbers of up to 185584
bits). `LogDomain.Proof` derives the statements over ℝ from them. The certificates reject the
neighbouring integers of the first entries (`table_controls`).

This module depends on Lean core only.
-/

namespace LogDomain

def rootD : Nat := 2 ^ 96
def rootL : Nat := 80090900639232773493759855183
def rootH : Nat := rootL + 1

theorem root_enclosure :
    rootL ^ 64 ≤ 2 * rootD ^ 64 ∧ 2 * rootD ^ 64 ≤ rootH ^ 64 ∧ rootD ≤ rootL := by
  decide +kernel

def addOk (d T : Nat) : Bool :=
  decide (rootH ^ (2 * T + 2 * d) * rootD ^ (1 + 2 * d) ≤
      rootL * (rootL ^ d + rootD ^ d) ^ 2 * rootD ^ (2 * T + 2 * d)) &&
    decide ((rootH ^ d + rootD ^ d) ^ 2 * rootD ^ (2 * T + 1 + 2 * d) ≤
      rootL ^ (2 * T + 1 + 2 * d) * rootD ^ (2 * d))

def subOk (d U : Nat) : Bool :=
  decide (rootH ^ (2 * d) * rootD ^ (2 * U + 1) ≤ rootL ^ (2 * U + 1) * (rootL ^ d - rootD ^ d) ^ 2) &&
    decide (rootH ^ (2 * U) * (rootH ^ d - rootD ^ d) ^ 2 * rootD ^ (2 * d + 1) ≤
      rootL ^ (2 * d + 1) * rootD ^ (2 * U) * rootD ^ (2 * d))

/-- `ok (i + j) l[j]` for every index `j` of `l`. -/
def allOk (ok : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | i, t :: ts => ok i t && allOk ok (i + 1) ts

theorem allOk_get (ok : Nat → Nat → Bool) (l : List Nat) :
    ∀ i, allOk ok i l = true → ∀ j, j < l.length → ok (i + j) (l.getD j 0) = true := by
  induction l with
  | nil => intro i _ j hj; simp at hj
  | cons t ts ih =>
    intro i h j hj
    simp only [allOk, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := ih (i + 1) h.2 j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem table_lengths : addTable.length = tableLen ∧ subTable.length = tableLen := by
  decide +kernel

/-- No entry of `addTable` is above `64`, and none of `subTable` above `418`. -/
theorem table_bounds :
    addTable.all (· ≤ 64) = true ∧ subTable.all (· ≤ 418) = true := by decide +kernel

/-- Both tables end with `0`. -/
theorem table_last : addTable.getD 483 0 = 0 ∧ subTable.getD 483 0 = 0 := by decide +kernel

theorem addTable_ok : allOk addOk 0 addTable = true := by decide +kernel

theorem subTable_ok : allOk subOk 1 subTable.tail = true := by decide +kernel

/-- Every entry of `addTable` passes `addOk`. -/
theorem addOk_entry (d : Nat) (h : d < tableLen) : addOk d (addTable.getD d 0) = true := by
  have := allOk_get addOk addTable 0 addTable_ok d (by rw [table_lengths.1]; exact h)
  simpa using this

/-- Every entry of `subTable` from index `1` passes `subOk`. -/
theorem subOk_entry (d : Nat) (h0 : 0 < d) (h : d < tableLen) : subOk d (subTable.getD d 0) = true := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  have hl : subTable.tail.length = tableLen - 1 := by rw [List.length_tail, table_lengths.2]
  have := allOk_get subOk subTable.tail 1 subTable_ok j (by rw [hl]; simp only [tableLen] at h ⊢; omega)
  have e : subTable.tail.getD j 0 = subTable.getD (j + 1) 0 := by
    cases hs : subTable with
    | nil => simp
    | cons a as => simp
  rw [e, Nat.add_comm] at this
  exact this

/-- Negative controls of the certificates: the entries `addTable[0] = 64` and
`subTable[1] = 418` pass, and each of them changed by one fails. -/
theorem table_controls :
    addOk 0 64 = true ∧ addOk 0 63 = false ∧ addOk 0 65 = false ∧
      subOk 1 418 = true ∧ subOk 1 417 = false ∧ subOk 1 419 = false := by
  decide +kernel

end LogDomain
