/-!
# Overflow policies: what an operation means when its exact result leaves the type

An operation on fixed-width integers has an exact result, in `ℕ` for unsigned operands and in `ℤ`
for signed ones, and a type whose range may not hold it. A policy says what the operation means
then. This module states four policies for the sum of two 32-bit integers, unsigned (`u32`, the
range `[0, 2^32 - 1]`) and signed (`i32`, two's complement, the range `[-2^31, 2^31 - 1]`), as
functions of the exact operands, in `ℕ` and `ℤ`, with no reference to bits or to a target:

* wrapping: the exact sum reduced modulo `2^32` into the range (`Nat` `%` for `u32`, `Int.bmod`
  for `i32`, whose result is in `[-2^31, 2^31)`);
* saturating: the exact sum clamped to the range;
* checked: the exact sum where it is in the range, and `none` elsewhere;
* widening: the exact sum, in a type that holds every sum (`u64`, `i64`).

The four agree with the exact sum wherever it is in the range (`U32.policies_of_lt`,
`I32.policies_of_inRange`) and differ only outside it. That is what lets a proof of a bound
remove a check (see `OverflowPolicy.Lower`).

## The signed/unsigned boundary

A 32-bit word `w` (`BitVec 32`) is read as `u32` by `w.toNat` and as `i32` by `w.toInt` (two's
complement, `BitVec.toInt`). Both targets keep `i32` values in the same 32 bits, so the word is
the representation of both types, and a conversion between them is a policy too
(`U32.toI32*`, `I32.toU32*`):

* wrapping: the same bits, read as the other type. That is the bit cast (`as` between `u32` and
  `i32` in Rust, `bitcast` in WGSL); `BitVec.toInt_eq_toNat_bmod` of Lean core is the statement
  that reading the bits of a `u32` as `i32` is the `u32` value reduced by `Int.bmod`, and the
  reverse reading reduces the `i32` value modulo `2^32` (`I32.toU32Wrapping_toInt`);
* saturating: clamped to the range of the target type;
* checked: `none` where the value is outside the range of the target type, which is `[2^31, 2^32)`
  from `u32` to `i32` and `[-2^31, 0)` from `i32` to `u32`, so both checks accept exactly the
  words whose most significant bit is clear (`U32.toI32Checked_eq`, `I32.toU32Checked_eq`);
* widening: the value in a type that holds both ranges (`i64`).

Lean core defines the overflow predicates of SMT-LIB, `BitVec.uaddOverflow` (`bvuaddo`) and
`BitVec.saddOverflow` (`bvsaddo`), on words; the policies below are on exact values, and
`U32.checkedAdd_toNat` and `I32.checkedAdd_toInt` connect them. No definition of saturating or
checked arithmetic was found in Lean core (searched: `Init/Data/BitVec`, `Init/Data/SInt`,
`Init/Data/UInt` for `sat`, `checked`, `clamp`); this experiment does not depend on mathlib.
-/

namespace OverflowPolicy

/-- The four policies. -/
inductive Policy where
  | wrapping
  | saturating
  | checked
  | widening
  deriving Repr, DecidableEq

namespace U32

/-- The largest `u32`, `2^32 - 1`. -/
def max : Nat := 2 ^ 32 - 1

/-- The sum modulo `2^32`. -/
def wrappingAdd (a b : Nat) : Nat := (a + b) % 2 ^ 32

/-- The sum clamped to `[0, 2^32 - 1]`. -/
def saturatingAdd (a b : Nat) : Nat := Nat.min (a + b) max

/-- The sum if it is below `2^32`, `none` otherwise. -/
def checkedAdd (a b : Nat) : Option Nat := if a + b < 2 ^ 32 then some (a + b) else none

/-- The exact sum, a `u64` (it is below `2^33` for `u32` operands). -/
def wideningAdd (a b : Nat) : Nat := a + b

/-- Where the sum is below `2^32`, every policy gives it. -/
theorem policies_of_lt {a b : Nat} (h : a + b < 2 ^ 32) :
    wrappingAdd a b = a + b ∧ saturatingAdd a b = a + b ∧ checkedAdd a b = some (a + b) ∧
      wideningAdd a b = a + b := by
  refine ⟨Nat.mod_eq_of_lt h, ?_, if_pos h, rfl⟩
  simp only [saturatingAdd, max, Nat.min_def]
  rw [if_pos (by omega)]

/-- `checkedAdd` fails exactly where Lean core's `BitVec.uaddOverflow` holds. -/
theorem checkedAdd_toNat (a b : BitVec 32) :
    checkedAdd a.toNat b.toNat = if a.uaddOverflow b then none else some (a.toNat + b.toNat) := by
  simp only [checkedAdd, BitVec.uaddOverflow, ge_iff_le, decide_eq_true_eq]
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

/-- `u32` to `i32`, saturating: values above `2^31 - 1` become `2^31 - 1`. -/
def toI32Saturating (a : Nat) : Int := Int.ofNat (Nat.min a (2 ^ 31 - 1))

/-- `u32` to `i32`, checked: `none` for values above `2^31 - 1`. -/
def toI32Checked (a : Nat) : Option Int := if a < 2 ^ 31 then some (Int.ofNat a) else none

/-- `u32` to `i32`, wrapping: the same bits read as `i32`. -/
def toI32Wrapping (a : Nat) : Int := Int.bmod a (2 ^ 32)

/-- `u32` to `i64`, widening: the value itself. -/
def toI64 (a : Nat) : Int := Int.ofNat a

end U32

namespace I32

/-- The smallest `i32`, `-2^31`. -/
def min : Int := -2 ^ 31

/-- The largest `i32`, `2^31 - 1`. -/
def max : Int := 2 ^ 31 - 1

/-- `x` is in the range of `i32`. -/
def InRange (x : Int) : Prop := min ≤ x ∧ x ≤ max

instance (x : Int) : Decidable (InRange x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The sum reduced into `[-2^31, 2^31)` modulo `2^32`. -/
def wrappingAdd (a b : Int) : Int := Int.bmod (a + b) (2 ^ 32)

/-- The sum clamped to `[-2^31, 2^31 - 1]`. -/
def saturatingAdd (a b : Int) : Int := Max.max min (Min.min (a + b) max)

/-- The sum if it is in the range of `i32`, `none` otherwise. -/
def checkedAdd (a b : Int) : Option Int := if InRange (a + b) then some (a + b) else none

/-- The exact sum, an `i64` (it is in `[-2^32, 2^32 - 2]` for `i32` operands). -/
def wideningAdd (a b : Int) : Int := a + b

/-- Where the sum is in the range of `i32`, every policy gives it. -/
theorem policies_of_inRange {a b : Int} (h : InRange (a + b)) :
    wrappingAdd a b = a + b ∧ saturatingAdd a b = a + b ∧ checkedAdd a b = some (a + b) ∧
      wideningAdd a b = a + b := by
  simp only [InRange, min, max] at h
  refine ⟨?_, ?_, if_pos (by simp only [InRange, min, max]; omega), rfl⟩
  · simp only [wrappingAdd, Int.bmod_def]
    split <;> omega
  · simp only [saturatingAdd, min, max]
    omega

/-- `checkedAdd` fails exactly where Lean core's `BitVec.saddOverflow` holds. -/
theorem checkedAdd_toInt (a b : BitVec 32) :
    checkedAdd a.toInt b.toInt = if a.saddOverflow b then none else some (a.toInt + b.toInt) := by
  simp only [checkedAdd, BitVec.saddOverflow, Nat.add_one_sub_one,
    ge_iff_le, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h : InRange (a.toInt + b.toInt)
  · have h' := h
    simp only [InRange, min, max] at h'
    rw [ite_eq_left h, ite_eq_right (by omega)]
  · have h' := h
    simp only [InRange, min, max] at h'
    rw [ite_eq_right h, ite_eq_left (by omega)]

/-- `i32` to `u32`, saturating: negative values become `0`. -/
def toU32Saturating (a : Int) : Nat := a.toNat

/-- `i32` to `u32`, checked: `none` for negative values. -/
def toU32Checked (a : Int) : Option Nat := if 0 ≤ a then some a.toNat else none

/-- `i32` to `u32`, wrapping: the same bits read as `u32`, the value modulo `2^32`. -/
def toU32Wrapping (a : Int) : Nat := (a % 2 ^ 32).toNat

/-- `i32` to `i64`, widening: the value itself. -/
def toI64 (a : Int) : Int := a

end I32

/-! ## The boundary on words -/

/-- Reading the bits of a `u32` as `i32` is the wrapping conversion (Lean core:
`BitVec.toInt_eq_toNat_bmod`). -/
theorem U32.toI32Wrapping_toNat (w : BitVec 32) : U32.toI32Wrapping w.toNat = w.toInt :=
  (BitVec.toInt_eq_toNat_bmod w).symm

/-- Reading the bits of an `i32` as `u32` is the wrapping conversion. -/
theorem I32.toU32Wrapping_toInt (w : BitVec 32) : I32.toU32Wrapping w.toInt = w.toNat := by
  have hlt := w.isLt
  rw [I32.toU32Wrapping, BitVec.toInt_eq_toNat_cond]
  split <;> omega

/-- The checked conversion from `u32` to `i32` accepts exactly the words whose top bit is clear,
and keeps their value. -/
theorem U32.toI32Checked_eq (w : BitVec 32) :
    U32.toI32Checked w.toNat = if w.toNat < 2 ^ 31 then some w.toInt else none := by
  rw [U32.toI32Checked, BitVec.toInt_eq_toNat_cond]
  by_cases h : w.toNat < 2 ^ 31
  · rw [if_pos h, if_pos h, if_pos (by omega)]
    rfl
  · rw [if_neg h, if_neg h]

/-- The checked conversion from `i32` to `u32` accepts exactly the words whose top bit is clear
(the same words as `U32.toI32Checked_eq`), and keeps their value. -/
theorem I32.toU32Checked_eq (w : BitVec 32) :
    I32.toU32Checked w.toInt = if w.toNat < 2 ^ 31 then some w.toNat else none := by
  have hlt := w.isLt
  rw [I32.toU32Checked, BitVec.toInt_eq_toNat_cond]
  by_cases h : w.toNat < 2 ^ 31
  · rw [if_pos (show 2 * w.toNat < 2 ^ 32 by omega), if_pos h, if_pos (by omega)]
    simp
  · rw [if_neg (show ¬ 2 * w.toNat < 2 ^ 32 by omega), if_neg h, if_neg (by omega)]

end OverflowPolicy
