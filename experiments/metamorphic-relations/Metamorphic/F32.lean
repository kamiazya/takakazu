import Metamorphic.Relation
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import TwoSum.Bridge
import RefinedValues.F32

/-!
# Binary32: a real-number identity that fails, and the relations that hold instead

Over the real numbers `(x + y) - y = x` and `x + y = y + x`. This module does not assume that
either carries over to binary32. It proves, about the model of binary32 of the evidentc library
(`Evidentc.Binary32`: bit patterns, round to nearest even, gradual underflow, one NaN):

* the first identity is refuted: with `x = 1` and `y = 2^24` the result is `0`
  (`roundTrip_identity_refuted`);
* the second holds bit for bit on every pair of bit patterns, NaNs and infinities included
  (`add_comm`). The model has a single NaN, `0x7FC00000`; IEEE 754 does not fix the sign or
  payload of a NaN result, so the relation tested on a target (`addComm`) accepts two NaNs of
  any payload and requires equal bits otherwise;
* in place of the first identity, a relation with an explicit tolerance, derived from the error
  bound of rounding to nearest (at most half a spacing, `TwoSum.two_mul_err`) applied to the two
  roundings: for finite `x` and `y` with a finite sum `s` and a finite difference `d = s - y`,
  `2 |d - x| ≤ ulp(x + y) + ulp(d)`, where `x + y` is the exact sum and `ulp` the spacing of
  binary32 values at a magnitude (`add_sub_tolerance`). The tolerance is computed from the
  inputs and the observed output, not from a reference output. On operands with a biased
  exponent in `[117, 137)` (magnitudes in `[2^-10, 2^10)`) neither operation overflows, so the
  relation holds with a finite result on every such pair (`addSubTol_holds`), and of the
  emitted Rust and WGSL ASTs evaluated over the model (`f32_targets_hold`). `within_boundary`
  fixes values at the bound: a result that meets it with equality, and the next one, rejected.

The kernels are two programs of the shared IR written here, `f32_add` (`a + b`) and `f32_sub`
(`a - b`); their semantics is the IR's (`f32Add_evalWith`, `f32Sub_evalWith`), not a model of
this experiment. The second and third relations are round trips of "add `y`, then subtract `y`":
the follow-up input reads the source output.

Reused: `TwoSum.add_rn`, `TwoSum.sub_rn` and `TwoSum.two_mul_err` (`experiments/two-sum`) and
`RefinedValues.finite_add` (`experiments/refined-values`). No error bound of an existing
experiment states the bound of `add_sub_tolerance`; it is derived here from those.
-/

namespace Metamorphic

open Evidentc Evidentc.Ir Evidentc.Binary32 TwoSum

/-! ## The kernels -/

/-- `a + b`. -/
def f32Add : F32Program where
  params := [("a", .f32), ("b", .f32)]
  body := []
  decls := []
  result := .add (.var "a") (.var "b")

/-- `a - b`. -/
def f32Sub : F32Program where
  params := [("a", .f32), ("b", .f32)]
  body := []
  decls := []
  result := .sub (.var "a") (.var "b")

theorem f32Add_checked : f32Add.checked = true := by decide

theorem f32Sub_checked : f32Sub.checked = true := by decide

theorem f32Add_evalWith {F : Type} (ops : Binary32Ops F) (a b : F) :
    f32Add.evalWith ops [.inr a, .inr b] = some (ops.add a b) := rfl

theorem f32Sub_evalWith {F : Type} (ops : Binary32Ops F) (a b : F) :
    f32Sub.evalWith ops [.inr a, .inr b] = some (ops.sub a b) := rfl

def addName : String := "f32_add"
def subName : String := "f32_sub"

def addRust : Rust.F32FnDef := f32Add.toRust addName
def subRust : Rust.F32FnDef := f32Sub.toRust subName
def addWgsl : Wgsl.F32FnDef := f32Add.toWgsl addName
def subWgsl : Wgsl.F32FnDef := f32Sub.toWgsl subName

theorem add_toRust? : f32Add.toRust? addName = .ok addRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos f32Add_checked]; rfl

theorem sub_toRust? : f32Sub.toRust? subName = .ok subRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos f32Sub_checked]; rfl

theorem add_toWgsl? : f32Add.toWgsl? addName = .ok addWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos f32Add_checked]; rfl

theorem sub_toWgsl? : f32Sub.toWgsl? subName = .ok subWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos f32Sub_checked]; rfl

/-- The Rust and WGSL ASTs of the two functions return `ops.add a b` and `ops.sub a b` over
every binary32 interface. -/
theorem f32_targets {F : Type} (ops : Binary32Ops F) (a b : F) :
    addRust.evalF32 ops [.inr a, .inr b] = some (ops.add a b) ∧
      subRust.evalF32 ops [.inr a, .inr b] = some (ops.sub a b) ∧
      addWgsl.evalF32 ops [.inr a, .inr b] = some (ops.add a b) ∧
      subWgsl.evalF32 ops [.inr a, .inr b] = some (ops.sub a b) :=
  ⟨by rw [Ir.F32Program.toRust?_eval ops addName f32Add addRust add_toRust?, f32Add_evalWith],
    by rw [Ir.F32Program.toRust?_eval ops subName f32Sub subRust sub_toRust?, f32Sub_evalWith],
    by rw [Ir.F32Program.toWgsl?_eval ops addName f32Add addWgsl add_toWgsl?, f32Add_evalWith],
    by rw [Ir.F32Program.toWgsl?_eval ops subName f32Sub subWgsl sub_toWgsl?, f32Sub_evalWith]⟩

/-- The two kernels in the IR's semantics (`Evidentc.Binary32.rne`). -/
def addFn : BitVec 32 → BitVec 32 → Option (BitVec 32) := fun a b => f32Add.eval [.inr a, .inr b]
def subFn : BitVec 32 → BitVec 32 → Option (BitVec 32) := fun a b => f32Sub.eval [.inr a, .inr b]

theorem addFn_eq (a b : BitVec 32) : addFn a b = some (add a b) := rfl

theorem subFn_eq (a b : BitVec 32) : subFn a b = some (sub a b) := rfl

/-! ## Symmetry of the sum -/

/-- The bits of an infinity are fixed by its sign. -/
theorem toNat_of_isInf {x : BitVec 32} (h : isInf x = true) :
    x.toNat = if signBit x then 0xFF800000 else 0x7F800000 := by
  have hx := x.isLt
  simp only [isInf, expField, fracField, Bool.and_eq_true, beq_iff_eq] at h
  unfold signBit
  split <;> rename_i hs <;> simp only [decide_eq_true_eq] at hs <;> omega

/-- **The sum of the model is symmetric bit for bit**, on every pair of bit patterns. -/
theorem add_comm (x y : BitVec 32) : add x y = add y x := by
  unfold add addWith
  rw [Bool.or_comm (isNaN x) (isNaN y)]
  split
  · rfl
  · cases hx : isInf x <;> cases hy : isInf y
    · simp only [Bool.false_eq_true, if_false]
      rw [Int.add_comm, Bool.and_comm]
    · simp
    · simp
    · simp only [if_true, Bool.true_and]
      by_cases hs : signBit x = signBit y
      · have ex := toNat_of_isInf hx
        have ey := toNat_of_isInf hy
        rw [hs] at ex
        have : x = y := BitVec.eq_of_toNat_eq (by rw [ex, ey])
        subst this
        rfl
      · have h1 : (signBit x != signBit y) = true := by simpa using hs
        have h2 : (signBit y != signBit x) = true := by simpa using fun h => hs h.symm
        rw [h1, h2]
        rfl

/-- Two outputs of a binary32 kernel agree: both are values, and they have equal bits or are
both NaNs (of any sign and payload). -/
def sameF32 : Option (BitVec 32) → Option (BitVec 32) → Bool
  | some u, some v => u == v || (isNaN u && isNaN v)
  | _, _ => false

/-- Symmetry of a binary32 kernel of two arguments: the test case `(x, y)`, the follow-up input
`(y, x)`, and outputs that agree by `sameF32`. No precondition. -/
def addComm : Spec (BitVec 32 × BitVec 32) (BitVec 32 × BitVec 32) (Option (BitVec 32))
    (BitVec 32 × BitVec 32) (Option (BitVec 32)) where
  pre _ := true
  source i := i
  followUp i _ := (i.2, i.1)
  rel _ := sameF32

theorem addComm_holds : addComm.Holds (fun i => addFn i.1 i.2) (fun i => addFn i.1 i.2) := by
  intro i _
  simp only [Spec.check, addComm, addFn_eq, sameF32, add_comm i.2 i.1, beq_self_eq_true,
    Bool.true_or]

/-! ## The round trip `(x + y) - y` -/

/-- The round trip of adding and subtracting `y`: the test case `(x, y)`, the source input
`(x, y)` of the sum, the follow-up input `(s, y)` of the difference with `s` the source output
(a missing output is replaced by a NaN, which no relation below accepts), and the relation `rel`
between `x`, `y` and the follow-up output `d`. -/
def addSub (pre : BitVec 32 × BitVec 32 → Bool) (rel : BitVec 32 → BitVec 32 → BitVec 32 → Bool) :
    Spec (BitVec 32 × BitVec 32) (BitVec 32 × BitVec 32) (Option (BitVec 32))
      (BitVec 32 × BitVec 32) (Option (BitVec 32)) where
  pre := pre
  source i := i
  followUp i s := (s.getD nan, i.2)
  rel i s d := s.isSome && match d with
    | some d => rel i.1 i.2 d
    | none => false

/-- Both operands are finite. -/
def bothFinite : BitVec 32 × BitVec 32 → Bool := fun i => isFinite i.1 && isFinite i.2

/-- The relation of the real numbers: the result is `x`, bit for bit. -/
def exact (x _y d : BitVec 32) : Bool := d == x

/-- **The identity of the real numbers is refuted in binary32.** With `x = 1` (`0x3F800000`)
and `y = 2^24` (`0x4B800000`), both finite, the sum `1 + 2^24` rounds to `2^24` and the
difference is `+0`, not `1`. -/
theorem roundTrip_identity_refuted :
    bothFinite (0x3F800000, 0x4B800000) = true ∧
      addFn 0x3F800000 0x4B800000 = some 0x4B800000 ∧
      subFn 0x4B800000 0x4B800000 = some 0x00000000 ∧
      (addSub bothFinite exact).check (fun i => addFn i.1 i.2) (fun i => subFn i.1 i.2)
        (0x3F800000, 0x4B800000) = false := by
  simp only [Spec.check, addSub, addFn_eq, subFn_eq]
  decide +kernel

theorem not_holds_identity :
    ¬ (addSub bothFinite exact).Holds (fun i => addFn i.1 i.2) (fun i => subFn i.1 i.2) := by
  intro h
  have := h (0x3F800000, 0x4B800000) roundTrip_identity_refuted.1
  rw [roundTrip_identity_refuted.2.2.2] at this
  cases this

/-! ## The tolerance -/

/-- Rounding to nearest does not lower the exponent of the spacing. -/
theorem ulpExp_le_rnNat (n : Nat) : ulpExp n ≤ ulpExp (rnNat n) := by
  by_cases h : 0 < ulpExp n
  · apply le_ulpExp_of_le
    have hq := (TwoSum.rnQuot_bounds n).2 h
    unfold rnNat
    rw [Nat.pow_add, Nat.mul_comm (2 ^ ulpExp n)]
    exact Nat.mul_le_mul_right _ hq
  · omega

/-- A rounded magnitude is at most `2^24` spacings. -/
theorem rnNat_le (n : Nat) : rnNat n ≤ 2 ^ (ulpExp n + 24) := by
  have hq := (TwoSum.rnQuot_bounds n).1
  unfold rnNat
  rw [Nat.pow_add, Nat.mul_comm (2 ^ ulpExp n)]
  exact Nat.mul_le_mul_right _ hq

/-- **The tolerance of the round trip, from the error bound of two roundings.** For finite `x`
and `y` whose sum `s` and difference `d = s - y` are finite, in units of `2^-149`:
`2 |d - x| ≤ 2^ulpExp|x + y| + 2^ulpExp|d|`, with `x + y` the exact sum. -/
theorem add_sub_tolerance {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true)
    (hs : isFinite (add x y) = true) (hd : isFinite (sub (add x y) y) = true) :
    2 * (signedUnits (sub (add x y) y) - signedUnits x).natAbs ≤
      2 ^ ulpExp (signedUnits x + signedUnits y).natAbs + 2 ^ ulpExp (units (sub (add x y) y)) := by
  have e1 := add_rn hx hy hs
  have e2 := sub_rn hs hy hd
  rw [e1] at e2
  have b1 := two_mul_err (signedUnits x + signedUnits y)
  have b2 := two_mul_err (rn (signedUnits x + signedUnits y) - signedUnits y)
  have hm : 2 ^ E (rn (signedUnits x + signedUnits y) - signedUnits y) ≤
      2 ^ ulpExp (units (sub (add x y) y)) := by
    apply Nat.pow_le_pow_right (by decide)
    rw [← RefinedValues.natAbs_signedUnits, e2, natAbs_rn]
    exact ulpExp_le_rnNat _
  unfold E at b1
  rw [e2]
  omega

/-- The biased exponent is in `[117, 137)`: a magnitude in `[2^-10, 2^10)`. -/
def inRange (x : BitVec 32) : Bool := decide (117 ≤ expField x) && decide (expField x < 137)

theorem isFinite_of_inRange {x : BitVec 32} (h : inRange x = true) : isFinite x = true := by
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isFinite, bne_iff_ne, ne_eq]
  omega

theorem units_lt_of_inRange {x : BitVec 32} (h : inRange x = true) : units x < 2 ^ 159 := by
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
  have hf : fracField x < 2 ^ 23 := Nat.mod_lt _ (by decide)
  unfold units
  rw [if_neg (by omega)]
  calc (2 ^ 23 + fracField x) * 2 ^ (expField x - 1)
      < 2 ^ 24 * 2 ^ (expField x - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    _ ≤ 2 ^ 24 * 2 ^ 135 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2 ^ 159 := by decide

/-- On operands in the range, the sum and the difference of the round trip are finite. -/
theorem finite_of_inRange {x y : BitVec 32} (hx : inRange x = true) (hy : inRange y = true) :
    isFinite (add x y) = true ∧ isFinite (sub (add x y) y) = true := by
  have fx := isFinite_of_inRange hx
  have fy := isFinite_of_inRange hy
  have ux := units_lt_of_inRange hx
  have uy := units_lt_of_inRange hy
  have hs : isFinite (add x y) = true := RefinedValues.finite_add fx fy (by omega)
  refine ⟨hs, ?_⟩
  have hA : (signedUnits x + signedUnits y).natAbs < 2 ^ (136 + 24) := by
    have h1 := RefinedValues.natAbs_signedUnits x
    have h2 := RefinedValues.natAbs_signedUnits y
    have := Int.natAbs_add_le (signedUnits x) (signedUnits y)
    omega
  have us : units (add x y) ≤ 2 ^ 160 := by
    rw [← RefinedValues.natAbs_signedUnits, add_rn fx fy hs, natAbs_rn]
    refine Nat.le_trans (rnNat_le _) (Nat.pow_le_pow_right (by decide) ?_)
    have := ulpExp_le_of_lt hA
    omega
  have un : units (neg y) = units y := by
    rw [← RefinedValues.natAbs_signedUnits, signedUnits_neg, Int.natAbs_neg,
      RefinedValues.natAbs_signedUnits]
  rw [sub_eq]
  exact RefinedValues.finite_add hs (show isFinite (neg y) = true by rw [isFinite_neg]; exact fy)
    (by omega)

/-- Both operands are in the range. -/
def bothInRange : BitVec 32 × BitVec 32 → Bool := fun i => inRange i.1 && inRange i.2

/-- `TwoSum.ulpExp`, with the logarithm of the evidentc library that the kernel can evaluate
(`Evidentc.Binary32.log2`; Lean core's `Nat.log2` is defined by well-founded recursion). -/
def ulpExpC (n : Nat) : Nat := Binary32.log2 n - 23

theorem ulpExpC_eq (n : Nat) : ulpExpC n = ulpExp n := by
  unfold ulpExpC ulpExp; rw [log2_eq]

/-- The relation with the tolerance: the result is finite and
`2 |d - x| ≤ 2^ulpExp|x + y| + 2^ulpExp|d|` in units of `2^-149`. -/
def within (x y d : BitVec 32) : Bool :=
  isFinite d && decide (2 * (signedUnits d - signedUnits x).natAbs ≤
    2 ^ ulpExpC (signedUnits x + signedUnits y).natAbs + 2 ^ ulpExpC (units d))

/-- **The round trip with the tolerance holds on every pair of operands in the range.** -/
theorem addSubTol_holds :
    (addSub bothInRange within).Holds (fun i => addFn i.1 i.2) (fun i => subFn i.1 i.2) := by
  intro i h
  simp only [addSub, bothInRange, Bool.and_eq_true] at h
  obtain ⟨hs, hd⟩ := finite_of_inRange h.1 h.2
  simp only [Spec.check, addSub, addFn_eq, subFn_eq, Option.isSome_some, Option.getD_some,
    Bool.true_and, within, Bool.and_eq_true, decide_eq_true_eq, ulpExpC_eq]
  exact ⟨hd, add_sub_tolerance (isFinite_of_inRange h.1) (isFinite_of_inRange h.2) hs hd⟩

/-- The kernels as the emitted ASTs compute them over the model `Evidentc.Binary32.rne`. -/
def addRustFn : BitVec 32 × BitVec 32 → Option (BitVec 32) :=
  fun i => addRust.evalF32 Binary32.rne [.inr i.1, .inr i.2]
def subRustFn : BitVec 32 × BitVec 32 → Option (BitVec 32) :=
  fun i => subRust.evalF32 Binary32.rne [.inr i.1, .inr i.2]
def addWgslFn : BitVec 32 × BitVec 32 → Option (BitVec 32) :=
  fun i => addWgsl.evalF32 Binary32.rne [.inr i.1, .inr i.2]
def subWgslFn : BitVec 32 × BitVec 32 → Option (BitVec 32) :=
  fun i => subWgsl.evalF32 Binary32.rne [.inr i.1, .inr i.2]

/-- **The binary32 relations hold of the emitted ASTs evaluated over the model**: the Rust and
WGSL ASTs of `f32_add` satisfy the symmetry on every pair of bit patterns, and those of
`f32_add` and `f32_sub` the round trip with the tolerance on every pair in the range. Nothing is
stated about an evaluation over another binary32 interface. -/
theorem f32_targets_hold :
    addComm.Holds addRustFn addRustFn ∧ addComm.Holds addWgslFn addWgslFn ∧
      (addSub bothInRange within).Holds addRustFn subRustFn ∧
      (addSub bothInRange within).Holds addWgslFn subWgslFn := by
  have h1 : addRustFn = fun i => addFn i.1 i.2 :=
    funext fun i => (f32_targets Binary32.rne i.1 i.2).1
  have h2 : subRustFn = fun i => subFn i.1 i.2 :=
    funext fun i => (f32_targets Binary32.rne i.1 i.2).2.1
  have h3 : addWgslFn = fun i => addFn i.1 i.2 :=
    funext fun i => (f32_targets Binary32.rne i.1 i.2).2.2.1
  have h4 : subWgslFn = fun i => subFn i.1 i.2 :=
    funext fun i => (f32_targets Binary32.rne i.1 i.2).2.2.2
  rw [h1, h2, h3, h4]
  exact ⟨addComm_holds, addComm_holds, addSubTol_holds, addSubTol_holds⟩

/-- **The tolerance at its bound, on fixed values.** With `x = 1` (`0x3F800000`) and
`y = 2^-10` (`0x3A800000`): the result `1 + 2^-23` (`0x3F800001`) meets the bound with equality
and is accepted, the next value `1 + 2^-22` (`0x3F800002`) is rejected; below `1`, the result
`1 - 2^-24` (`0x3F7FFFFF`) is accepted and the next value `1 - 2^-23` (`0x3F7FFFFE`) is
rejected. -/
theorem within_boundary :
    2 * (signedUnits 0x3F800001 - signedUnits 0x3F800000).natAbs =
        2 ^ ulpExpC (signedUnits 0x3F800000 + signedUnits 0x3A800000).natAbs +
          2 ^ ulpExpC (units 0x3F800001) ∧
      within 0x3F800000 0x3A800000 0x3F800001 = true ∧
      within 0x3F800000 0x3A800000 0x3F800002 = false ∧
      within 0x3F800000 0x3A800000 0x3F7FFFFF = true ∧
      within 0x3F800000 0x3A800000 0x3F7FFFFE = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- **A result that the relation accepts and that is not a multiple of `2^-33`.** With
`x = 2^-10` (`0x3A800000`) and `y = 768` (`0x44400000`), both in the range, the relation accepts
the result `0x3A7FFFFF`, the value below `2^-10`, whose number of units of `2^-149` is not a
multiple of `2^116`. The model's result on these operands is `x`. -/
theorem within_off_grid :
    bothInRange (0x3A800000, 0x44400000) = true ∧
      sub (add 0x3A800000 0x44400000) 0x44400000 = 0x3A800000 ∧
      within 0x3A800000 0x44400000 0x3A7FFFFF = true ∧
      units 0x3A7FFFFF % 2 ^ 116 ≠ 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A tolerance accepts more than one output.** On `x = 2^-10 (1 + 2^-23)` (`0x3A800001`) and
`y = 1.5 · 2^9` (`0x44400000`), both in the range, the model returns `d = 2^-10`
(`0x3A800000`), which is not `x`, and the relation accepts both `d` and `x` as the result. -/
theorem tolerance_accepts_two_outputs :
    bothInRange (0x3A800001, 0x44400000) = true ∧
      sub (add 0x3A800001 0x44400000) 0x44400000 = 0x3A800000 ∧
      within 0x3A800001 0x44400000 0x3A800000 = true ∧
      within 0x3A800001 0x44400000 0x3A800001 = true := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

end Metamorphic
