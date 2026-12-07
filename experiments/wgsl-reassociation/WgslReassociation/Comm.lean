import WgslReassociation.Exposure

/-!
# H3: `Binary32.rne` is commutative

`+` and `*` of `Evidentc.Binary32.rne` are commutative on all 32-bit patterns
(`rne_comm`), NaN results included: a NaN operand gives the one NaN `Binary32.nan` in both
orders, and two infinities of the same sign are the same pattern. So H2 holds for `rne`
without the premise (`rne_admits_iff`, `rne_fnAdmits_iff`).
-/

namespace WgslReassociation

open Evidentc Evidentc.Wgsl Evidentc.Binary32

theorem inf_eq {x y : BitVec 32} (hx : isInf x = true) (hy : isInf y = true)
    (hs : signBit x = signBit y) : x = y := by
  simp [isInf, expField, fracField] at hx hy
  simp only [signBit, decide_eq_decide] at hs
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := y.isLt
  omega

theorem addWith_comm (rnd : Rounding) (x y : BitVec 32) : addWith rnd x y = addWith rnd y x := by
  unfold addWith
  by_cases hnx : isNaN x <;> by_cases hny : isNaN y <;> simp [hnx, hny]
  by_cases hix : isInf x <;> by_cases hiy : isInf y <;> simp [hix, hiy]
  · by_cases hs : signBit x = signBit y
    · simp [hs, inf_eq hix hiy hs]
    · have hs' : signBit y ≠ signBit x := Ne.symm hs
      simp [hs, hs']
  · rw [Int.add_comm, Bool.and_comm]

theorem mulWith_comm (rnd : Rounding) (x y : BitVec 32) : mulWith rnd x y = mulWith rnd y x := by
  unfold mulWith
  rw [Bool.or_comm (isNaN x), Bool.or_comm (isInf x), Bool.or_comm (isZero x), bne_comm,
    Nat.mul_comm]

/-- H3: `+` and `*` of `Binary32.rne` are commutative. -/
theorem rne_comm : Comm Binary32.rne :=
  ⟨fun x y => addWith_comm ofRat x y, fun x y => mulWith_comm ofRat x y⟩

/-- H2 for `rne`, without the premise. -/
theorem rne_admits_iff {env : Env} {fenv : List (String × BitVec 32)} (e : Expr)
    (hx : exposed e = false) {v : BitVec 32} :
    Admits Binary32.rne env fenv e v ↔ e.evalF32 Binary32.rne env fenv = some v :=
  admits_iff_evalF32 rne_comm e hx

/-- H2 for functions and `rne`, without the premise. -/
theorem rne_fnAdmits_iff (f : F32FnDef) (hx : fnExposed f = false)
    (args : List (BitVec 32 ⊕ BitVec 32)) {v : BitVec 32} :
    FnAdmits Binary32.rne f args v ↔ f.evalF32 Binary32.rne args = some v :=
  fnAdmits_iff_evalF32 rne_comm f hx args

end WgslReassociation
