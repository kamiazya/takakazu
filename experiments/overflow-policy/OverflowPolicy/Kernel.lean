import OverflowPolicy.Programs
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# What the programs compute, and their Rust and WGSL ASTs

The theorems `*_eval` state the policy value of each program of `OverflowPolicy.Programs` on
every argument, from the theorems of its expressions; the Rust and WGSL ASTs are the outputs of
the checked lowerings of the evidentc library, so that `Ir.Program.toRust?_eval`,
`Ir.ArrayProgram.toWgsl?_eval` and their siblings carry the theorems to them (`rust_eval`,
`wgsl_eval`, `rustArray_eval`, `wgslArray_eval`).
-/

namespace OverflowPolicy

open Evidentc Evidentc.Ir

/-! ## The programs compute the policies, on every argument -/

section
variable (a b : BitVec 32)

theorem u32WrappingAdd_eval :
    u32WrappingAdd.eval [a, b] = some (BitVec.ofNat 32 (U32.wrappingAdd a.toNat b.toNat)) := by
  rw [u32WrappingAdd, prog2_eval]
  exact wrapping_eval _ _ _ a b (eval_a a b) (eval_b a b)

/-- `u32_wrapping_add` on the bits of two `i32` values is their wrapping `i32` sum. -/
theorem u32WrappingAdd_i32 :
    (u32WrappingAdd.eval [a, b]).map BitVec.toInt = some (I32.wrappingAdd a.toInt b.toInt) := by
  rw [u32WrappingAdd, prog2_eval]
  exact i32Wrapping_eval _ _ _ a b (eval_a a b) (eval_b a b)

theorem u32SaturatingAdd_eval :
    u32SaturatingAdd.eval [a, b] = some (BitVec.ofNat 32 (U32.saturatingAdd a.toNat b.toNat)) := by
  rw [u32SaturatingAdd, prog2_eval]
  exact saturating_eval _ _ _ a b (eval_a a b) (eval_b a b)

theorem u32CheckedAdd_eval :
    u32CheckedAdd.eval [a, b] =
      some (checkedWords ((U32.checkedAdd a.toNat b.toNat).map (BitVec.ofNat 32))) := by
  rw [u32CheckedAdd, arr2_eval]
  exact checked_eval _ _ _ a b (eval_a a b) (eval_b a b)

theorem u32WideningAdd_eval : ∃ lo hi, u32WideningAdd.eval [a, b] = some [lo, hi] ∧
    hi.toNat * 2 ^ 32 + lo.toNat = U32.wideningAdd a.toNat b.toNat := by
  rw [u32WideningAdd, arr2_eval]
  exact widening_eval _ _ _ a b (eval_a a b) (eval_b a b)

theorem i32SaturatingAdd_eval :
    (i32SaturatingAdd.eval [a, b]).map BitVec.toInt =
      some (I32.saturatingAdd a.toInt b.toInt) := by
  rw [i32SaturatingAdd, prog2_eval]
  exact i32Saturating_eval _ _ _ a b (eval_a a b) (eval_b a b)

theorem i32CheckedAdd_eval :
    i32CheckedAdd.eval [a, b] =
      some (checkedWords ((I32.checkedAdd a.toInt b.toInt).map (BitVec.ofInt 32))) := by
  rw [i32CheckedAdd, arr2_eval]
  exact i32Checked_eval _ _ _ a b (eval_a a b) (eval_b a b)

theorem i32WideningAdd_eval : ∃ lo hi, i32WideningAdd.eval [a, b] = some [lo, hi] ∧
    hi.toInt * 2 ^ 32 + lo.toNat = I32.wideningAdd a.toInt b.toInt := by
  rw [i32WideningAdd, arr2_eval]
  exact i32Widening_eval _ _ _ a b (eval_a a b) (eval_b a b)

theorem u32ToI32Saturating_eval :
    (u32ToI32Saturating.eval [a]).map BitVec.toInt = some (U32.toI32Saturating a.toNat) := by
  rw [u32ToI32Saturating, prog1_eval]
  exact toI32Saturating_eval _ _ a (eval_x a)

theorem i32ToU32Saturating_eval :
    (i32ToU32Saturating.eval [a]).map BitVec.toNat = some (I32.toU32Saturating a.toInt) := by
  rw [i32ToU32Saturating, prog1_eval]
  exact toU32Saturating_eval _ _ a (eval_x a)

theorem signCastChecked_toI32 :
    signCastChecked.eval [a] =
      some (checkedWords ((U32.toI32Checked a.toNat).map (BitVec.ofInt 32))) := by
  rw [signCastChecked, arr1_eval]
  exact castChecked_toI32 _ _ a (eval_x a)

theorem signCastChecked_toU32 :
    signCastChecked.eval [a] =
      some (checkedWords ((I32.toU32Checked a.toInt).map (BitVec.ofNat 32))) := by
  rw [signCastChecked, arr1_eval]
  exact castChecked_toU32 _ _ a (eval_x a)

theorem eval_byte (e : Expr) (env : Env) (v : BitVec 32) (h : e.eval env = some v) :
    (byte e).eval env = some (v &&& 0xFF) := by
  simp [byte, Expr.eval, h]

theorem toNat_byte (v : BitVec 32) : (v &&& 0xFF).toNat = v.toNat % 256 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod v.toNat 8

theorem byteCheckedAdd_eval :
    byteCheckedAdd.eval [a, b] = some (checkedWords
      ((U32.checkedAdd (a.toNat % 256) (b.toNat % 256)).map (BitVec.ofNat 32))) := by
  rw [byteCheckedAdd, arr2_eval, ← toNat_byte, ← toNat_byte]
  exact checked_eval _ _ _ _ _ (eval_byte _ _ _ (eval_a a b)) (eval_byte _ _ _ (eval_b a b))

/-- The checked sum of two bytes never fails: the check that `fits` removed was redundant. -/
theorem byte_checked_never_fails :
    U32.checkedAdd (a.toNat % 256) (b.toNat % 256) = some (a.toNat % 256 + b.toNat % 256) :=
  (U32.policies_of_lt (by omega)).2.2.1

/-- `clamp255` of the saturating sum of two bytes is their sum saturated at `255`. -/
theorem clamp255_eval (env : Env) (s : Expr) (x y : Nat) (hx : x < 256) (hy : y < 256)
    (h : s.eval env = some (BitVec.ofNat 32 (U32.saturatingAdd x y))) :
    (clamp255 s).eval env = some (BitVec.ofNat 32 (Nat.min (x + y) 255)) := by
  have hs : U32.saturatingAdd x y = x + y := (U32.policies_of_lt (by omega)).2.1
  rw [hs] at h
  simp only [clamp255, Expr.eval, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    CmpOp.apply, BitVec.ult_eq_decide, Option.some.injEq]
  have h256 : (256 : BitVec 32).toNat = 256 := rfl
  simp only [toNat_lit _ (show x + y < 2 ^ 32 by omega), h256, Nat.min_def]
  by_cases hl : x + y < 256
  · simp only [hl, decide_true, if_true]
    rw [if_pos (by omega)]
  · simp only [hl, decide_false, Bool.false_eq_true, if_false]
    rw [if_neg (by omega)]
    rfl

/-- `byte_saturating_add` is the sum of the low bytes saturated at `255`, the `u8` saturating
sum, on every argument. -/
theorem byteSaturatingAdd_eval :
    byteSaturatingAdd.eval [a, b] =
      some (BitVec.ofNat 32 (Nat.min (a.toNat % 256 + b.toNat % 256) 255)) := by
  rw [byteSaturatingAdd, prog2_eval]
  apply clamp255_eval _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [← toNat_byte, ← toNat_byte]
  exact saturating_eval _ _ _ _ _ (eval_byte _ _ _ (eval_a a b)) (eval_byte _ _ _ (eval_b a b))

/-- The same for the function with the comparison kept. -/
theorem byteSaturatingAddFull_eval :
    byteSaturatingAddFull.eval [a, b] =
      some (BitVec.ofNat 32 (Nat.min (a.toNat % 256 + b.toNat % 256) 255)) := by
  rw [byteSaturatingAddFull, prog2_eval]
  apply clamp255_eval _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [← toNat_byte, ← toNat_byte]
  exact saturatingFull_eval _ _ _ _ _ (eval_byte _ _ _ (eval_a a b)) (eval_byte _ _ _ (eval_b a b))

end

/-! ## A checked failure -/

/-- `u32_checked_add(0xFFFFFFFF, 1)` fails: the checked sum is `none`, and the function returns
`[0, 0]`; the wrapping sum is `0`, the saturating sum `0xFFFFFFFF` and the widening sum
`2^32`, `[0, 1]`. -/
theorem u32_checked_fails :
    U32.checkedAdd 0xFFFFFFFF 1 = none ∧ u32CheckedAdd.eval [0xFFFFFFFF, 1] = some [0, 0] ∧
      u32WrappingAdd.eval [0xFFFFFFFF, 1] = some 0 ∧
      u32SaturatingAdd.eval [0xFFFFFFFF, 1] = some 0xFFFFFFFF ∧
      u32WideningAdd.eval [0xFFFFFFFF, 1] = some [0, 1] := by
  decide

/-- `i32_checked_add(i32::MAX, 1)` fails (`0x7FFFFFFF` and `1`): the checked sum is `none`, the
function returns `[0, 0]`, the saturating sum is `i32::MAX`, and the wrapping sum `i32::MIN`. -/
theorem i32_checked_fails :
    I32.checkedAdd (2 ^ 31 - 1) 1 = none ∧ i32CheckedAdd.eval [0x7FFFFFFF, 1] = some [0, 0] ∧
      i32SaturatingAdd.eval [0x7FFFFFFF, 1] = some 0x7FFFFFFF ∧
      u32WrappingAdd.eval [0x7FFFFFFF, 1] = some 0x80000000 ∧
      i32SaturatingAdd.eval [0x80000000, 0xFFFFFFFF] = some 0x80000000 ∧
      i32CheckedAdd.eval [0x80000000, 0xFFFFFFFF] = some [0, 0] := by
  decide

/-- `u32` to `i32` of `0x80000000` and `i32` to `u32` of `-1` (`0xFFFFFFFF`) both fail. -/
theorem cast_checked_fails :
    U32.toI32Checked 0x80000000 = none ∧ I32.toU32Checked (-1) = none ∧
      signCastChecked.eval [0x80000000] = some [0, 0] ∧
      signCastChecked.eval [0xFFFFFFFF] = some [0, 0] ∧
      u32ToI32Saturating.eval [0x80000000] = some 0x7FFFFFFF ∧
      i32ToU32Saturating.eval [0xFFFFFFFF] = some 0 := by
  decide

/-! ## Rust and WGSL -/

/-- Rust and WGSL ASTs of a program, from the checked lowerings. -/
def rustOf (name : String) (p : Program) : Rust.U32FnDef := p.toRust name
def wgslOf (name : String) (p : Program) : Wgsl.U32FnDef := p.toWgsl name
def rustArrayOf (name : String) (p : ArrayProgram) : Rust.ArrayFnDef := p.toRust name
def wgslArrayOf (name : String) (p : ArrayProgram) : Wgsl.ArrayFnDef := p.toWgsl name

/-- For a checked program, the Rust AST returns what the program returns on every list of
arguments (`Ir.Program.toRust?_eval`). The checked lowerings refuse a name that is not
`Target.validName`, so these theorems, for every name, apply them to the name `f`: the value of
a lowered function does not depend on its name, and the two ASTs differ only in it. -/
theorem rust_eval (name : String) (p : Program) (h : p.checked = true) (args : List (BitVec 32)) :
    (rustOf name p).eval args = p.eval args :=
  p.toRust?_eval "f" (p.toRust "f") (by unfold Program.toRust?; rw [if_pos h]; rfl) args

theorem wgsl_eval (name : String) (p : Program) (h : p.checked = true) (args : List (BitVec 32)) :
    (wgslOf name p).eval args = p.eval args :=
  p.toWgsl?_eval "f" (p.toWgsl "f") (by unfold Program.toWgsl?; rw [if_pos h]; rfl) args

theorem wgsl_noConstArith (name : String) (p : Program) (h : p.checked = true) :
    (wgslOf name p).noConstArith = true :=
  p.toWgsl?_noConstArith "f" (p.toWgsl "f") (by unfold Program.toWgsl?; rw [if_pos h]; rfl)

theorem rustArray_eval (name : String) (p : ArrayProgram) (h : p.checked = true)
    (args : List (BitVec 32)) : (rustArrayOf name p).eval args = p.eval args :=
  p.toRust?_eval "f" (p.toRust "f") (by unfold ArrayProgram.toRust?; rw [if_pos h]; rfl) args

theorem wgslArray_eval (name : String) (p : ArrayProgram) (h : p.checked = true)
    (args : List (BitVec 32)) : (wgslArrayOf name p).eval args = p.eval args :=
  p.toWgsl?_eval "f" (p.toWgsl "f") (by unfold ArrayProgram.toWgsl?; rw [if_pos h]; rfl) args

theorem wgslArray_noConstArith (name : String) (p : ArrayProgram) (h : p.checked = true) :
    (wgslArrayOf name p).noConstArith = true :=
  p.toWgsl?_noConstArith "f" (p.toWgsl "f") (by unfold ArrayProgram.toWgsl?; rw [if_pos h]; rfl)

/-- The representative operation end to end: the Rust and WGSL functions `u32_checked_add`
return the checked `u32` sum as `[value, ok]` on every argument, and `i32_saturating_add` the
saturating `i32` sum of the bits. -/
theorem u32CheckedAdd_targets (a b : BitVec 32) :
    (rustArrayOf "u32_checked_add" u32CheckedAdd).eval [a, b] =
        some (checkedWords ((U32.checkedAdd a.toNat b.toNat).map (BitVec.ofNat 32))) ∧
      (wgslArrayOf "u32_checked_add" u32CheckedAdd).eval [a, b] =
        some (checkedWords ((U32.checkedAdd a.toNat b.toNat).map (BitVec.ofNat 32))) := by
  rw [rustArray_eval _ _ programs_checked.2.2.1, wgslArray_eval _ _ programs_checked.2.2.1,
    u32CheckedAdd_eval]
  exact ⟨rfl, rfl⟩

theorem i32SaturatingAdd_targets (a b : BitVec 32) :
    ((rustOf "i32_saturating_add" i32SaturatingAdd).eval [a, b]).map BitVec.toInt =
        some (I32.saturatingAdd a.toInt b.toInt) ∧
      ((wgslOf "i32_saturating_add" i32SaturatingAdd).eval [a, b]).map BitVec.toInt =
        some (I32.saturatingAdd a.toInt b.toInt) := by
  rw [rust_eval _ _ programs_checked.2.2.2.2.1, wgsl_eval _ _ programs_checked.2.2.2.2.1]
  exact ⟨i32SaturatingAdd_eval a b, i32SaturatingAdd_eval a b⟩

/-- The functions of one result, by name. -/
def scalarFns : List (String × Program) := [
  ("u32_wrapping_add", u32WrappingAdd),
  ("u32_saturating_add", u32SaturatingAdd),
  ("i32_saturating_add", i32SaturatingAdd),
  ("u32_to_i32_saturating", u32ToI32Saturating),
  ("i32_to_u32_saturating", i32ToU32Saturating),
  ("byte_saturating_add", byteSaturatingAdd),
  ("byte_saturating_add_full", byteSaturatingAddFull)]

/-- The functions of two result words, by name. -/
def arrayFns : List (String × ArrayProgram) := [
  ("u32_checked_add", u32CheckedAdd),
  ("u32_widening_add", u32WideningAdd),
  ("i32_checked_add", i32CheckedAdd),
  ("i32_widening_add", i32WideningAdd),
  ("sign_cast_checked", signCastChecked),
  ("byte_checked_add", byteCheckedAdd)]

end OverflowPolicy
