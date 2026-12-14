import TwoSum.Bridge

/-!
# FastTwoSum and TwoSum on the binary32 model

Two error-free transformations of a sum, over every binary32 interface `ops`
(`Evidentc.Binary32Ops`), and their correctness over `Evidentc.Binary32.rne` (IEEE 754
binary32 with round-to-nearest-even, on bit patterns, subnormals included):

* `fastTwoSumErr ops a b`, Dekker's FastTwoSum (1971), three operations:
  `s = a + b`, `z = s − a`, `e = b − z`. `fastTwoSum_exact`: for finite `a`, `b` with
  `|b| ≤ |a|` and a finite `s`, the result `e` is finite and `a + b = s + e` exactly.
* `twoSumErr ops a b`, the branch-free TwoSum of Møller (1965) and Knuth (TAOCP vol. 2,
  § 4.2.2), six operations: `s = a + b`, `a' = s − b`, `b' = s − a'`, `δa = a − a'`,
  `δb = b − b'`, `e = δa + δb`. `twoSum_exact`: for finite `a`, `b` with finite `s` and
  `a'`, the result `e` is finite and `a + b = s + e` exactly; no order of `a` and `b` is
  needed.

`a + b = s + e` is an equation between the exact values: the signed numbers of units of
`2^-149` (`Evidentc.Binary32.signedUnits`), so between rationals. It says nothing about the
sign of a zero `e`. `s` is `Binary32.add a b`, the rounded sum.

The hypotheses are what the proofs use, and the controls in `TwoSum.Controls` show that each
one is needed: finite operands; a finite `s` (an overflowing sum has no exact error);
`|b| ≤ |a|` for FastTwoSum; for TwoSum, a finite `a'` (assumed, not derived from a finite `s`;
see the README); round-to-nearest-even with gradual underflow (the rounding of the model). The
proofs are on the integer grid of `TwoSum.Round`: the error of a rounded sum lies on the grid
(`TwoSum.err_rep`), FastTwoSum's `s − a` is exact (`TwoSum.fast_rep`), and a sum no larger
than either operand is exact (`TwoSum.small_rep`).

This module depends on Lean core and evidentc only.
-/

namespace TwoSum

open Evidentc Evidentc.Binary32

section Generic

variable {F : Type} (ops : Binary32Ops F)

/-- Dekker's FastTwoSum, the error term: `b − ((a + b) − a)`. -/
def fastTwoSumErr (a b : F) : F :=
  let s := ops.add a b
  let z := ops.sub s a
  ops.sub b z

/-- Knuth's TwoSum, the error term: `(a − a') + (b − b')` with `s = a + b`, `a' = s − b`,
`b' = s − a'`. -/
def twoSumErr (a b : F) : F :=
  let s := ops.add a b
  let a' := ops.sub s b
  let b' := ops.sub s a'
  ops.add (ops.sub a a') (ops.sub b b')

end Generic

theorem natAbs_signedUnits (x : BitVec 32) : (signedUnits x).natAbs = units x := by
  unfold signedUnits; split <;> simp

/-- `sub_exact`, with the exact difference named. -/
theorem sub_exact' {x y : BitVec 32} (v : Int) (hx : isFinite x = true) (hy : isFinite y = true)
    (he : signedUnits x - signedUnits y = v) (hr : RepI v) (hb : v.natAbs ≤ maxUnits) :
    isFinite (sub x y) = true ∧ signedUnits (sub x y) = v := by
  subst he; exact sub_exact hx hy hr hb

/-- `add_exact`, with the exact sum named. -/
theorem add_exact' {x y : BitVec 32} (v : Int) (hx : isFinite x = true) (hy : isFinite y = true)
    (he : signedUnits x + signedUnits y = v) (hr : RepI v) (hb : v.natAbs ≤ maxUnits) :
    isFinite (add x y) = true ∧ signedUnits (add x y) = v := by
  subst he; exact add_exact hx hy hr hb

/-- **FastTwoSum is error-free** under its precondition: for finite `a`, `b` with
`|b| ≤ |a|` and a finite rounded sum `s = a + b`, the error term `e` is finite, it is the
exact rounding error `a + b − s`, so `a + b = s + e` exactly, and `|e| ≤ |b|`. -/
theorem fastTwoSum_exact {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true)
    (hba : units b ≤ units a) (hs : isFinite (add a b) = true) :
    isFinite (fastTwoSumErr rne a b) = true ∧
      signedUnits a + signedUnits b = signedUnits (add a b) + signedUnits (fastTwoSumErr rne a b) ∧
      units (fastTwoSumErr rne a b) ≤ units b := by
  have hA := finite_rep ha
  have hB := finite_rep hb
  have hS := add_rn ha hb hs
  have hba' : (signedUnits b).natAbs ≤ (signedUnits a).natAbs := by
    rw [natAbs_signedUnits, natAbs_signedUnits]; exact hba
  obtain ⟨hz1, hz2⟩ := fast_rep hA.1 hB.1 hba'
  obtain ⟨he1, -, he2⟩ := err_rep hA.1 hB.1
  obtain ⟨fz, vz⟩ := sub_exact' (x := add a b) (y := a)
    (rn (signedUnits a + signedUnits b) - signedUnits a) hs ha (by rw [hS]) hz1 (by omega)
  obtain ⟨fe, ve⟩ := sub_exact' (x := b) (y := sub (add a b) a)
    (signedUnits a + signedUnits b - rn (signedUnits a + signedUnits b)) hb fz
    (by rw [vz]; omega) he1 (by omega)
  refine ⟨fe, ?_, ?_⟩
  · show _ = _ + signedUnits (sub b (sub (add a b) a))
    rw [ve, hS]; omega
  · show units (sub b (sub (add a b) a)) ≤ _
    rw [← natAbs_signedUnits, ← natAbs_signedUnits, ve]; exact he2

/-- **TwoSum is error-free** without an order of the operands: for finite `a`, `b` with a
finite rounded sum `s = a + b` and a finite `a' = s − b`, the error term `e` is finite, it is
the exact rounding error, so `a + b = s + e` exactly, and `|e| ≤ min(|a|, |b|)`. -/
theorem twoSum_exact {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true)
    (hs : isFinite (add a b) = true) (ha' : isFinite (sub (add a b) b) = true) :
    isFinite (twoSumErr rne a b) = true ∧
      signedUnits a + signedUnits b = signedUnits (add a b) + signedUnits (twoSumErr rne a b) ∧
      units (twoSumErr rne a b) ≤ units a ∧ units (twoSumErr rne a b) ≤ units b := by
  show isFinite (add (sub a (sub (add a b) b)) (sub b (sub (add a b) (sub (add a b) b)))) = true ∧
    _ = _ + signedUnits (add (sub a (sub (add a b) b)) (sub b (sub (add a b) (sub (add a b) b)))) ∧
    units (add (sub a (sub (add a b) b)) (sub b (sub (add a b) (sub (add a b) b)))) ≤ _ ∧
    units (add (sub a (sub (add a b) b)) (sub b (sub (add a b) (sub (add a b) b)))) ≤ _
  simp only [← natAbs_signedUnits]
  generalize hAdef : signedUnits a = A at *
  generalize hBdef : signedUnits b = B at *
  have hA := finite_rep ha
  have hB := finite_rep hb
  rw [hAdef] at hA
  rw [hBdef] at hB
  have hS := add_rn ha hb hs
  rw [hAdef, hBdef] at hS
  obtain ⟨he1, he2, he3⟩ := err_rep hA.1 hB.1
  by_cases hAB : A.natAbs < B.natAbs
  · -- `|a| < |b|`: `a' = s − b` is exact (FastTwoSum's step on `b + a`), so `b' = b`,
    -- `δb = 0` and `δa` is the rounding error.
    obtain ⟨hz1, hz2⟩ := fast_rep hB.1 hA.1 (Nat.le_of_lt hAB)
    rw [Int.add_comm B A] at hz1 hz2
    obtain ⟨f1, v1⟩ := sub_exact' (x := add a b) (y := b) (rn (A + B) - B) hs hb
      (by rw [hS, hBdef]) hz1 (by omega)
    obtain ⟨f2, v2⟩ := sub_exact' (x := add a b) (y := sub (add a b) b) B hs f1
      (by rw [hS, v1]; omega) hB.1 hB.2
    obtain ⟨f3, v3⟩ := sub_exact' (x := a) (y := sub (add a b) b) (A + B - rn (A + B)) ha f1
      (by rw [hAdef, v1]; omega) he1 (by omega)
    obtain ⟨f4, v4⟩ := sub_exact' (x := b) (y := sub (add a b) (sub (add a b) b)) 0 hb f2
      (by rw [hBdef, v2]; omega) repI_zero (by simp)
    obtain ⟨f5, v5⟩ := add_exact' (A + B - rn (A + B)) f3 f4 (by rw [v3, v4]; omega) he1
      (by omega)
    refine ⟨f5, ?_, ?_, ?_⟩ <;> rw [v5] <;> omega
  · have hBA : B.natAbs ≤ A.natAbs := by omega
    by_cases hsmall : (A + B).natAbs ≤ B.natAbs
    · -- The sum is no larger than `b`: it is exact (Sterbenz), and `e = 0`.
      have hSr : RepI (A + B) := small_rep hA.1 hB.1 (by omega) hsmall
      rw [rn_of_rep hSr] at hS
      obtain ⟨f1, v1⟩ := sub_exact' (x := add a b) (y := b) A hs hb
        (by rw [hS, hBdef]; omega) hA.1 hA.2
      obtain ⟨f2, v2⟩ := sub_exact' (x := add a b) (y := sub (add a b) b) B hs f1
        (by rw [hS, v1]; omega) hB.1 hB.2
      obtain ⟨f3, v3⟩ := sub_exact' (x := a) (y := sub (add a b) b) 0 ha f1
        (by rw [hAdef, v1]; omega) repI_zero (by simp)
      obtain ⟨f4, v4⟩ := sub_exact' (x := b) (y := sub (add a b) (sub (add a b) b)) 0 hb f2
        (by rw [hBdef, v2]; omega) repI_zero (by simp)
      obtain ⟨f5, v5⟩ := add_exact' 0 f3 f4 (by rw [v3, v4]; omega) repI_zero (by simp)
      refine ⟨f5, ?_, ?_, ?_⟩ <;> rw [v5] <;> omega
    · -- `|b| ≤ |a|` and `|b| < |s|`.
      generalize hsdef : rn (A + B) = s at *
      have hsr := finite_rep hs
      rw [hS] at hsr
      -- `|b| ≤ |s|`: the grid value of `b`'s magnitude with the sign of the sum is no closer.
      have hbs : B.natAbs ≤ s.natAbs := by
        have hr : RepI (if A + B < 0 then -(B.natAbs : Int) else (B.natAbs : Int)) := by
          unfold RepI; split <;> simpa using (show Rep B.natAbs from hB.1)
        have := rn_near (A + B) _ hr
        rw [hsdef] at this
        split at this <;> omega
      -- `a' = rn (s − b)`; FastTwoSum's step on `s + (−b)` makes `b' = s − a'` exact.
      have v1 := sub_rn hs hb ha'
      rw [hS, hBdef] at v1
      obtain ⟨hz1, hz2⟩ := fast_rep hsr.1 (repI_neg.2 hB.1) (by rw [Int.natAbs_neg]; exact hbs)
      rw [← Int.sub_eq_add_neg] at hz1 hz2
      obtain ⟨f2, v2⟩ := sub_exact' (x := add a b) (y := sub (add a b) b) (s - rn (s - B)) hs ha'
        (by rw [hS, v1]) (by rw [show s - rn (s - B) = -(rn (s - B) - s) by omega]; exact repI_neg.2 hz1)
        (by omega)
      -- `δb = b − b'` is the rounding error of `s − b`.
      obtain ⟨hr1, -, hr3⟩ := err_rep hsr.1 (repI_neg.2 hB.1)
      rw [← Int.sub_eq_add_neg] at hr1 hr3
      rw [Int.natAbs_neg] at hr3
      obtain ⟨f4, v4⟩ := sub_exact' (x := b) (y := sub (add a b) (sub (add a b) b))
        (-(s - B - rn (s - B))) hb f2 (by rw [hBdef, v2]; omega) (repI_neg.2 hr1)
        (by rw [Int.natAbs_neg]; omega)
      -- `δa = a − a'` is exact: `a' = rn (a + (−err))`, FastTwoSum's step on `a + (−err)`.
      obtain ⟨hy1, hy2⟩ := fast_rep hA.1 (repI_neg.2 he1) (by rw [Int.natAbs_neg]; exact he2)
      rw [show A + -(A + B - s) = s - B by omega] at hy1 hy2
      obtain ⟨f3, v3⟩ := sub_exact' (x := a) (y := sub (add a b) b) (-(rn (s - B) - A)) ha ha'
        (by rw [hAdef, v1]; omega) (repI_neg.2 hy1) (by rw [Int.natAbs_neg]; omega)
      obtain ⟨f5, v5⟩ := add_exact' (A + B - s) f3 f4 (by rw [v3, v4]; omega) he1 (by omega)
      refine ⟨f5, ?_, ?_, ?_⟩ <;> rw [v5] <;> omega

end TwoSum
