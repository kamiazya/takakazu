import OverflowPolicy.Lower

/-!
# The signed sum and the conversions as expressions of the wrapping IR

The `i32` part of `OverflowPolicy.Lower` (see its documentation): the signed overflow flag, the
saturating, checked and widening `i32` sums on the bits of the operands, and the saturating and
checked conversions between `u32` and `i32`. It is a module of its own so that each Lean process
of the build stays within the memory bound of `check.sh`.
-/

namespace OverflowPolicy

open Evidentc Evidentc.Ir

/-! ## Signed -/

/-- The signed overflow flag of `x + y`: the top bit of `(x ^ s) & (y ^ s)`. -/
def signedOverflow (x y : Expr) : Expr :=
  .shr (.and (.xor x (.add x y)) (.xor y (.add x y))) 31

/-- The wrapping `i32` sum: the wrapping sum of the words. -/
def i32Wrapping (x y : Expr) : Expr := .add x y

/-- The saturating `i32` sum. -/
def i32Saturating (x y : Expr) : Expr :=
  .select .eq (signedOverflow x y) (.lit 0) (.add x y) (.add (.shr x 31) (.lit 0x7FFFFFFF))

/-- The checked `i32` sum `[value, ok]`. -/
def i32Checked (x y : Expr) : List Expr :=
  [.select .eq (signedOverflow x y) (.lit 0) (.add x y) (.lit 0),
   .select .eq (signedOverflow x y) (.lit 0) (.lit 1) (.lit 0)]

/-- The widening `i32` sum `[lo, hi]`, an `i64` in two words. -/
def i32Widening (x y : Expr) : List Expr :=
  [.add x y,
   .add (.add (.mul (.shr x 31) (.lit 0xFFFFFFFF)) (.mul (.shr y 31) (.lit 0xFFFFFFFF)))
     (.select .lt (.add x y) x (.lit 1) (.lit 0))]

/-- The top bit of `(a ^ s) & (b ^ s)` is Lean core's `BitVec.saddOverflow`. -/
theorem msb_overflow (a b : BitVec 32) :
    ((a ^^^ (a + b)) &&& (b ^^^ (a + b))).msb = a.saddOverflow b := by
  rw [BitVec.saddOverflow_eq, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  cases a.msb <;> cases b.msb <;> cases (a + b).msb <;> rfl

/-- `z >> 31` is `1` where the top bit of `z` is set and `0` elsewhere. -/
theorem shr31_eq (z : BitVec 32) : z >>> 31 = if z.msb then 1 else 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [ushiftRight_31]
  split <;> rfl

/-- `toInt` in terms of `toNat`, for a 32-bit word. -/
theorem toInt_32 (w : BitVec 32) :
    w.toInt = if w.toNat < 2 ^ 31 then (w.toNat : Int) else (w.toNat : Int) - 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases h : w.toNat < 2 ^ 31
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]
    simp

theorem saddOverflow_iff (a b : BitVec 32) :
    a.saddOverflow b = true ↔ ¬ I32.InRange (a.toInt + b.toInt) := by
  simp only [BitVec.saddOverflow, I32.InRange, I32.min, I32.max, Nat.add_one_sub_one, ge_iff_le,
    Bool.or_eq_true, decide_eq_true_eq]
  omega

section
variable (env : Env) (x y : Expr) (a b : BitVec 32) (hx : x.eval env = some a)
  (hy : y.eval env = some b)
include hx hy

/-- The overflow flag is `1` exactly on signed overflow, and `0` otherwise. -/
theorem signedOverflow_eval :
    (signedOverflow x y).eval env = some (if a.saddOverflow b then 1 else 0) := by
  simp only [signedOverflow, Expr.eval, hx, hy, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  rw [ushiftRight_31, msb_overflow]
  split <;> rfl

/-- The wrapping `i32` sum. -/
theorem i32Wrapping_eval :
    ((i32Wrapping x y).eval env).map BitVec.toInt = some (I32.wrappingAdd a.toInt b.toInt) := by
  simp only [i32Wrapping, Expr.eval, hx, hy, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.map_some, BitVec.toInt_add, I32.wrappingAdd]

/-- The saturating `i32` sum. -/
theorem i32Saturating_eval :
    ((i32Saturating x y).eval env).map BitVec.toInt = some (I32.saturatingAdd a.toInt b.toInt) := by
  have ho := signedOverflow_eval env x y a b hx hy
  simp only [i32Saturating, Expr.eval, ho, hx, hy, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.map_some, CmpOp.apply, Option.some.injEq]
  have hia := toInt_32 a
  have hib := toInt_32 b
  have ha := a.isLt
  have hb := b.isLt
  by_cases hov : a.saddOverflow b = true
  · have hr := (saddOverflow_iff a b).1 hov
    simp only [hov, if_true, show ((1 : BitVec 32) == 0) = false by decide, Bool.false_eq_true,
      if_false]
    rw [toInt_32, BitVec.toNat_add, ushiftRight_31, BitVec.msb_eq_decide]
    simp only [I32.saturatingAdd, I32.InRange, I32.min, I32.max] at hr ⊢
    by_cases hm : 2 ^ 31 ≤ a.toNat
    · simp only [Nat.add_one_sub_one, hm, decide_true, if_true]
      split <;> split at hia <;> split at hib <;> simp_all <;> omega
    · simp only [Nat.add_one_sub_one, hm, decide_false, Bool.false_eq_true, if_false]
      split <;> split at hia <;> split at hib <;> simp_all <;> omega
  · have hr : I32.InRange (a.toInt + b.toInt) := by
      have := mt (saddOverflow_iff a b).2 hov; exact Classical.not_not.1 this
    simp only [Bool.not_eq_true] at hov
    simp only [hov, Bool.false_eq_true, if_false, show ((0 : BitVec 32) == 0) = true by decide,
      if_true, BitVec.toInt_add]
    have := (I32.policies_of_inRange hr)
    rw [this.2.1]
    simp only [I32.InRange, I32.min, I32.max] at hr
    simp only [Int.bmod_def]
    split <;> omega

/-- The checked `i32` sum. -/
theorem i32Checked_eval :
    (i32Checked x y).mapM (Expr.eval env) =
      some (checkedWords ((I32.checkedAdd a.toInt b.toInt).map (BitVec.ofInt 32))) := by
  have ho := signedOverflow_eval env x y a b hx hy
  simp only [i32Checked, List.mapM_cons, List.mapM_nil, Expr.eval, ho, hx, hy,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, CmpOp.apply, I32.checkedAdd_toInt]
  by_cases hov : a.saddOverflow b = true
  · simp only [hov, if_true, show ((1 : BitVec 32) == 0) = false by decide, Bool.false_eq_true,
      if_false, Option.map_none, checkedWords]
  · simp only [Bool.not_eq_true] at hov
    simp only [hov, Bool.false_eq_true, if_false, show ((0 : BitVec 32) == 0) = true by decide,
      if_true, Option.map_some, checkedWords, Option.some.injEq, List.cons.injEq, and_true]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_add, BitVec.toInt_ofInt]

/-- The widening `i32` sum: `hi.toInt * 2^32 + lo.toNat` is the exact sum. -/
theorem i32Widening_eval : ∃ lo hi, (i32Widening x y).mapM (Expr.eval env) = some [lo, hi] ∧
    hi.toInt * 2 ^ 32 + lo.toNat = I32.wideningAdd a.toInt b.toInt := by
  simp only [i32Widening, List.mapM_cons, List.mapM_nil, Expr.eval, hx, hy, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, CmpOp.apply, BitVec.ult_eq_decide_lt]
  refine ⟨_, _, rfl, ?_⟩
  have ha := a.isLt
  have hb := b.isLt
  have hma : a.msb = true ↔ 2 ^ 31 ≤ a.toNat := by rw [BitVec.msb_eq_decide]; simp
  have hmb : b.msb = true ↔ 2 ^ 31 ≤ b.toNat := by rw [BitVec.msb_eq_decide]; simp
  have hc := add_lt_self_iff a b
  rw [shr31_eq a, shr31_eq b, I32.wideningAdd, toInt_32 a, toInt_32 b, BitVec.toNat_add]
  cases hA : a.msb <;> cases hB : b.msb <;> by_cases hS : a + b < a <;>
    simp only [hA, hB, hS, decide_true, decide_false, Bool.false_eq_true, if_true, if_false,
      BitVec.reduceMul, BitVec.reduceAdd, BitVec.reduceToInt, true_iff, false_iff] at hma hmb hc ⊢ <;>
    split <;> split <;> omega

end

/-! ## Conversions -/

/-- `u32` to `i32`, saturating. -/
def toI32Saturating (x : Expr) : Expr := .select .lt x (.lit 0x80000000) x (.lit 0x7FFFFFFF)

/-- `i32` to `u32`, saturating. -/
def toU32Saturating (x : Expr) : Expr := .select .lt x (.lit 0x80000000) x (.lit 0)

/-- Both checked conversions, `u32` to `i32` and `i32` to `u32`: `[value, ok]`. -/
def castChecked (x : Expr) : List Expr :=
  [.select .lt x (.lit 0x80000000) x (.lit 0), .select .lt x (.lit 0x80000000) (.lit 1) (.lit 0)]

theorem toNat_8 : (0x80000000 : BitVec 32).toNat = 2 ^ 31 := rfl

section
variable (env : Env) (x : Expr) (a : BitVec 32) (hx : x.eval env = some a)
include hx

theorem toI32Saturating_eval :
    ((toI32Saturating x).eval env).map BitVec.toInt = some (U32.toI32Saturating a.toNat) := by
  simp only [toI32Saturating, Expr.eval, hx, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.map_some, CmpOp.apply, BitVec.ult_eq_decide, Option.some.injEq,
    U32.toI32Saturating, Nat.min_def, toNat_8]
  have := a.isLt
  by_cases h : a.toNat < 2 ^ 31
  · simp only [h, decide_true, ite_true]
    rw [if_pos (by omega), toInt_32, if_pos h]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    rw [if_neg (by omega)]
    rfl

theorem toU32Saturating_eval :
    ((toU32Saturating x).eval env).map BitVec.toNat = some (I32.toU32Saturating a.toInt) := by
  simp only [toU32Saturating, Expr.eval, hx, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.map_some, CmpOp.apply, BitVec.ult_eq_decide, Option.some.injEq,
    I32.toU32Saturating, toNat_8]
  have := a.isLt
  rw [toInt_32]
  by_cases h : a.toNat < 2 ^ 31
  · simp only [h, decide_true, ite_true]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    show 0 = _
    omega

/-- The checked conversion from `u32` to `i32`: `[value, ok]` of `U32.toI32Checked`, the value
as its bits. -/
theorem castChecked_toI32 :
    (castChecked x).mapM (Expr.eval env) =
      some (checkedWords ((U32.toI32Checked a.toNat).map (BitVec.ofInt 32))) := by
  simp only [castChecked, List.mapM_cons, List.mapM_nil, Expr.eval, hx, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, CmpOp.apply, BitVec.ult_eq_decide, U32.toI32Checked_eq, toNat_8]
  by_cases h : a.toNat < 2 ^ 31
  · simp [h, checkedWords]
  · simp [h, checkedWords]

/-- The checked conversion from `i32` to `u32`: `[value, ok]` of `I32.toU32Checked`. -/
theorem castChecked_toU32 :
    (castChecked x).mapM (Expr.eval env) =
      some (checkedWords ((I32.toU32Checked a.toInt).map (BitVec.ofNat 32))) := by
  simp only [castChecked, List.mapM_cons, List.mapM_nil, Expr.eval, hx, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, CmpOp.apply, BitVec.ult_eq_decide, I32.toU32Checked_eq, toNat_8]
  by_cases h : a.toNat < 2 ^ 31
  · simp [h, checkedWords]
  · simp [h, checkedWords]

end

end OverflowPolicy
