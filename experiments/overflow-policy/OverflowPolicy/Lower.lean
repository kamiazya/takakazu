import OverflowPolicy.Policy
import Evidentc.Ir

/-!
# The policies as expressions of the wrapping IR

The IR of the evidentc library (`Evidentc/Ir.lean`) has one addition, `Ir.Expr.add`, whose value
is the wrapping sum (`ir_add_wrapping`), and lowers it to `wrapping_add` in Rust and to `+` on
`u32` in WGSL. It has no saturating, checked or widening operation, no signed type and no
optional value, and neither does WGSL: it has no saturating or checked integer built-in, and no
64-bit integer. This module writes each policy of `OverflowPolicy.Policy` for the sum of two
operand expressions `x` and `y` as IR expressions, built from the wrapping sum, comparisons and
`select`, and proves that they compute the policy on every environment where the operands have
values. The IR, its checks and its lowerings stay as they are; the policies are a layer above
it, so the lowering theorems of the library (`Ir.Program.toRust?_eval`, ...) carry these proofs
to the Rust and WGSL functions (`OverflowPolicy.Kernel`).

## The unsigned sum (`u32`)

The wrapping sum `s = x + y` wraps exactly when `s < x` as unsigned integers
(`add_lt_self_iff`). With that comparison:

* wrapping: `s` (`wrapping`);
* saturating: `select(s < x, 0xFFFFFFFF, s)` (`saturatingFull`);
* checked: the two words `[value, ok]`: `ok` is `1` and `value` is the sum where the sum is below
  `2^32`, and both are `0` where it is not (`checkedFull`, `checkedWords`), the convention of the
  `[value, accepted]` result of `experiments/bounded-u32`;
* widening: the two words `[lo, hi]` of the `u64` sum, little-endian: `lo = s`, and `hi` is the
  carry, `select(s < x, 1, 0)` (`wideningFull`).

## Checks removed by a proof

`upper e` is a bound on the value of `e` read off its syntax: a literal is its own bound, `a & b`
is bounded by either operand, `a >> k` by the bound of `a` divided by `2^k`, a `select` by the
larger of its two values, and every other expression by `2^32 - 1`. `upper_eval` proves it sound:
wherever `e` has a value, the value is at most `upper e`. Where `upper x + upper y < 2^32`
(`fits`), the sum never wraps, and the lowerings `saturating`, `checked` and `widening` drop the
comparison: `x + y`, `[x + y, 1]` and `[x + y, 0]`. Their theorems (`saturating_eval`,
`checked_eval`, `widening_eval`) state the same policy value for both forms, so the lowering
that removes the check is proven, not trusted. A bound that does not follow from the syntax (a
precondition of the caller, a loop invariant) is not used: the analysis is local to one
expression, like `Ir.Expr.below32` and `Ir.Expr.nonZero` of the library.

## The signed sum (`i32`)

An `i32` is held in a `u32` word, its two's complement bits (`BitVec.toInt`). The wrapping sum of
the words is the wrapping `i32` sum (`i32Wrapping_eval`, from `BitVec.toInt_add` of Lean core),
so `Ir.Expr.add` serves both signednesses. Signed overflow is a different condition: it happens
exactly when both operands have the same sign and the sum has the other one (Lean core's
`BitVec.saddOverflow_eq`), which is the top bit of `(x ^ s) & (y ^ s)`: `o = ((x ^ s) & (y ^ s)) >>
31` is `1` on overflow and `0` otherwise (`signedOverflow_eval`). With it:

* saturating: `select(o == 0, s, (x >> 31) + 0x7FFFFFFF)`: on overflow the operands share their
  sign, and the bound is `0x7FFFFFFF` (`2^31 - 1`) for a non-negative `x` and `0x80000000`
  (`-2^31`) for a negative one;
* checked: `[select(o == 0, s, 0), select(o == 0, 1, 0)]`;
* widening: the words `[lo, hi]` of the `i64` sum: `lo = s`, and
  `hi = (x >> 31) * 0xFFFFFFFF + (y >> 31) * 0xFFFFFFFF + carry`, the upper words of the operands
  sign-extended (`0` or `0xFFFFFFFF`) plus the unsigned carry, so that
  `hi.toInt * 2^32 + lo.toNat` is the exact sum (`i32Widening_eval`).

## Conversions between `u32` and `i32`

The wrapping conversion is no expression at all: the word is kept (`OverflowPolicy.Policy`). The
saturating and checked ones compare the word with `0x80000000`: `u32` to `i32` saturating is
`select(x < 0x80000000, x, 0x7FFFFFFF)`, `i32` to `u32` saturating is
`select(x < 0x80000000, x, 0)`, and both checked conversions are
`[select(x < 0x80000000, x, 0), select(x < 0x80000000, 1, 0)]` (`castChecked`).
-/

namespace OverflowPolicy

open Evidentc Evidentc.Ir

/-! ## Words -/

/-- The words `[value, ok]` of a checked result: `[v, 1]` for `some v` and `[0, 0]` for `none`. -/
def checkedWords : Option (BitVec 32) → List (BitVec 32)
  | some v => [v, 1]
  | none => [0, 0]

theorem toNat_lit (n : Nat) (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- The wrapping sum wraps exactly when it is below its first operand. -/
theorem add_lt_self_iff (a b : BitVec 32) : a + b < a ↔ 2 ^ 32 ≤ a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.lt_def, BitVec.toNat_add]
  omega

/-- `z >> 31` is the top bit of `z`. -/
theorem ushiftRight_31 (z : BitVec 32) : (z >>> 31).toNat = if z.msb then 1 else 0 := by
  have hz := z.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  by_cases h : 2 ^ 31 ≤ z.toNat
  · simp only [Nat.add_one_sub_one, h, decide_true, if_true]
    omega
  · simp only [Nat.add_one_sub_one, h, decide_false, Bool.false_eq_true, if_false]
    omega

/-! ## The existing wrapping operation -/

/-- `Ir.Expr.add` is the wrapping policy: its value is the sum modulo `2^32`, on every
environment where both operands have values. -/
theorem ir_add_wrapping (env : Env) (x y : Expr) (a b : BitVec 32) (hx : x.eval env = some a)
    (hy : y.eval env = some b) :
    ((Expr.add x y).eval env).map BitVec.toNat = some (U32.wrappingAdd a.toNat b.toNat) := by
  simp [Expr.eval, hx, hy, U32.wrappingAdd]

/-! ## Bounds read off the syntax -/

/-- An upper bound on the value of the expression (see the module documentation). -/
def upper : Expr → Nat
  | .lit v => v.toNat
  | .and a b => Nat.min (upper a) (upper b)
  | .shr a k => upper a / 2 ^ k
  | .select _ _ _ t f => Nat.max (upper t) (upper f)
  | _ => 2 ^ 32 - 1

/-- Wherever an expression has a value, the value is at most `upper` of it. -/
theorem upper_eval (env : Env) : ∀ (e : Expr) (v : BitVec 32), e.eval env = some v → v.toNat ≤ upper e
  | .lit w, v, h => by
    simp only [Expr.eval, Option.some.injEq] at h
    subst h
    exact Nat.le_refl _
  | .and a b, v, h => by
    simp only [Expr.eval, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
      Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    have h1 := upper_eval env a va ha
    have h2 := upper_eval env b vb hb
    rw [BitVec.toNat_and]
    have := @Nat.and_le_left va.toNat vb.toNat
    have := @Nat.and_le_right va.toNat vb.toNat
    simp only [upper, Nat.min_def]
    split <;> omega
  | .shr a k, v, h => by
    simp only [Expr.eval, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
      Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    have h1 := upper_eval env a va ha
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [upper]
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos k)]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) h1
  | .select op a b t f, v, h => by
    simp only [Expr.eval, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
      Option.some.injEq] at h
    obtain ⟨_, _, _, _, vt, ht, vf, hf, rfl⟩ := h
    have h1 := upper_eval env t vt ht
    have h2 := upper_eval env f vf hf
    simp only [upper, Nat.max_def]
    split <;> split <;> omega
  | .var _, v, _ | .xor _ _, v, _ | .or _ _, v, _ | .not _, v, _ | .shl _ _, v, _
  | .add _ _, v, _ | .mul _ _, v, _ | .rotl _ _, v, _ | .rem _ _, v, _ | .div _ _, v, _
  | .shlBy _ _, v, _ | .shrBy _ _, v, _ => by
    have := v.isLt
    simp only [upper]
    omega

/-- The sum of `x` and `y` never wraps, by `upper`. -/
def fits (x y : Expr) : Bool := decide (upper x + upper y < 2 ^ 32)

theorem fits_sum (env : Env) {x y : Expr} (h : fits x y = true) {a b : BitVec 32}
    (hx : x.eval env = some a) (hy : y.eval env = some b) : a.toNat + b.toNat < 2 ^ 32 := by
  have h1 := upper_eval env x a hx
  have h2 := upper_eval env y b hy
  simp only [fits, decide_eq_true_eq] at h
  omega

/-! ## Unsigned: the lowerings -/

/-- The wrapping sum. -/
def wrapping (x y : Expr) : Expr := .add x y

/-- The saturating sum, with its comparison. -/
def saturatingFull (x y : Expr) : Expr := .select .lt (.add x y) x (.lit 0xFFFFFFFF) (.add x y)

/-- The checked sum `[value, ok]`, with its comparison. -/
def checkedFull (x y : Expr) : List Expr :=
  [.select .lt (.add x y) x (.lit 0) (.add x y), .select .lt (.add x y) x (.lit 0) (.lit 1)]

/-- The widening sum `[lo, hi]`, with its comparison. -/
def wideningFull (x y : Expr) : List Expr := [.add x y, .select .lt (.add x y) x (.lit 1) (.lit 0)]

/-- The saturating sum: the wrapping sum where `fits` proves that it never wraps. -/
def saturating (x y : Expr) : Expr := if fits x y then wrapping x y else saturatingFull x y

/-- The checked sum: `[x + y, 1]` where `fits` proves that it never fails. -/
def checked (x y : Expr) : List Expr := if fits x y then [.add x y, .lit 1] else checkedFull x y

/-- The widening sum: `[x + y, 0]` where `fits` proves that there is no carry. -/
def widening (x y : Expr) : List Expr := if fits x y then [.add x y, .lit 0] else wideningFull x y

/-! ## Unsigned: the proofs -/

section
variable (env : Env) (x y : Expr) (a b : BitVec 32) (hx : x.eval env = some a)
  (hy : y.eval env = some b)
include hx hy

theorem wrapping_eval :
    (wrapping x y).eval env = some (BitVec.ofNat 32 (U32.wrappingAdd a.toNat b.toNat)) := by
  simp only [wrapping, Expr.eval, hx, hy, Option.bind_eq_bind, Option.some_bind, Option.pure_def,
    Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, U32.wrappingAdd, Nat.mod_mod]

theorem saturatingFull_eval :
    (saturatingFull x y).eval env = some (BitVec.ofNat 32 (U32.saturatingAdd a.toNat b.toNat)) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [saturatingFull, Expr.eval, hx, hy, Option.bind_eq_bind, Option.some_bind,
    Option.pure_def, Option.some.injEq, CmpOp.apply, BitVec.ult_eq_decide_lt]
  apply BitVec.eq_of_toNat_eq
  have hs : U32.saturatingAdd a.toNat b.toNat < 2 ^ 32 := by
    simp only [U32.saturatingAdd, U32.max, Nat.min_def]; split <;> omega
  rw [toNat_lit _ hs]
  by_cases h : a + b < a
  · rw [if_pos (decide_eq_true h)]
    have := (add_lt_self_iff a b).1 h
    simp only [U32.saturatingAdd, U32.max, Nat.min_def]
    rw [if_neg (by omega)]
    rfl
  · rw [if_neg (by simpa using h)]
    have : a.toNat + b.toNat < 2 ^ 32 := by have := mt (add_lt_self_iff a b).2 h; omega
    simp only [U32.saturatingAdd, U32.max, Nat.min_def, BitVec.toNat_add]
    rw [if_pos (by omega)]
    omega

theorem checkedFull_eval :
    (checkedFull x y).mapM (Expr.eval env) =
      some (checkedWords ((U32.checkedAdd a.toNat b.toNat).map (BitVec.ofNat 32))) := by
  simp only [checkedFull, List.mapM_cons, List.mapM_nil, Expr.eval, hx, hy, Option.bind_eq_bind,
    Option.some_bind, Option.pure_def, CmpOp.apply, BitVec.ult_eq_decide_lt]
  by_cases h : a + b < a
  · have := (add_lt_self_iff a b).1 h
    simp only [decide_eq_true h, if_true, U32.checkedAdd, if_neg (show ¬ a.toNat + b.toNat < 2 ^ 32 by omega),
      Option.map_none', checkedWords]
  · have : a.toNat + b.toNat < 2 ^ 32 := by have := mt (add_lt_self_iff a b).2 h; omega
    simp only [h, decide_false, Bool.false_eq_true, if_false, U32.checkedAdd, if_pos this,
      Option.map_some', checkedWords, Option.some.injEq, List.cons.injEq, and_true]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_lit _ this]
    exact Nat.mod_eq_of_lt this

theorem wideningFull_eval : ∃ lo hi, (wideningFull x y).mapM (Expr.eval env) = some [lo, hi] ∧
    hi.toNat * 2 ^ 32 + lo.toNat = U32.wideningAdd a.toNat b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [wideningFull, List.mapM_cons, List.mapM_nil, Expr.eval, hx, hy, Option.bind_eq_bind,
    Option.some_bind, Option.pure_def, CmpOp.apply, BitVec.ult_eq_decide_lt]
  refine ⟨_, _, rfl, ?_⟩
  rw [BitVec.toNat_add, U32.wideningAdd]
  by_cases h : a + b < a
  · have := (add_lt_self_iff a b).1 h
    rw [if_pos (decide_eq_true h)]
    show 1 % 2 ^ 32 * 2 ^ 32 + _ = _
    omega
  · have : a.toNat + b.toNat < 2 ^ 32 := by have := mt (add_lt_self_iff a b).2 h; omega
    rw [if_neg (by simpa using h)]
    show 0 % 2 ^ 32 * 2 ^ 32 + _ = _
    omega

/-- The saturating lowering, with or without its comparison, computes the saturating sum. -/
theorem saturating_eval :
    (saturating x y).eval env = some (BitVec.ofNat 32 (U32.saturatingAdd a.toNat b.toNat)) := by
  unfold saturating
  split
  · next hf =>
    have hs := fits_sum env hf hx hy
    rw [wrapping_eval env x y a b hx hy, (U32.policies_of_lt hs).1, (U32.policies_of_lt hs).2.1]
  · exact saturatingFull_eval env x y a b hx hy

/-- The checked lowering, with or without its comparison, computes the checked sum. -/
theorem checked_eval :
    (checked x y).mapM (Expr.eval env) =
      some (checkedWords ((U32.checkedAdd a.toNat b.toNat).map (BitVec.ofNat 32))) := by
  unfold checked
  split
  · next hf =>
    have hs := fits_sum env hf hx hy
    rw [(U32.policies_of_lt hs).2.2.1]
    simp only [List.mapM_cons, List.mapM_nil, Expr.eval, hx, hy, Option.bind_eq_bind,
      Option.some_bind, Option.pure_def, Option.map_some', checkedWords, Option.some.injEq,
      List.cons.injEq, and_true]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_lit _ hs]
    exact Nat.mod_eq_of_lt hs
  · exact checkedFull_eval env x y a b hx hy

/-- The widening lowering, with or without its comparison, computes the exact sum. -/
theorem widening_eval : ∃ lo hi, (widening x y).mapM (Expr.eval env) = some [lo, hi] ∧
    hi.toNat * 2 ^ 32 + lo.toNat = U32.wideningAdd a.toNat b.toNat := by
  unfold widening
  split
  · next hf =>
    have hs := fits_sum env hf hx hy
    simp only [List.mapM_cons, List.mapM_nil, Expr.eval, hx, hy, Option.bind_eq_bind,
      Option.some_bind, Option.pure_def]
    refine ⟨_, _, rfl, ?_⟩
    rw [BitVec.toNat_add, U32.wideningAdd]
    show 0 % 2 ^ 32 * 2 ^ 32 + _ = _
    omega
  · exact wideningFull_eval env x y a b hx hy

end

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
  simp only [signedOverflow, Expr.eval, hx, hy, Option.bind_eq_bind, Option.some_bind,
    Option.pure_def, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  rw [ushiftRight_31, msb_overflow]
  split <;> rfl

/-- The wrapping `i32` sum. -/
theorem i32Wrapping_eval :
    ((i32Wrapping x y).eval env).map BitVec.toInt = some (I32.wrappingAdd a.toInt b.toInt) := by
  simp only [i32Wrapping, Expr.eval, hx, hy, Option.bind_eq_bind, Option.some_bind,
    Option.pure_def, Option.map_some', BitVec.toInt_add, I32.wrappingAdd]

/-- The saturating `i32` sum. -/
theorem i32Saturating_eval :
    ((i32Saturating x y).eval env).map BitVec.toInt = some (I32.saturatingAdd a.toInt b.toInt) := by
  have ho := signedOverflow_eval env x y a b hx hy
  simp only [i32Saturating, Expr.eval, ho, hx, hy, Option.bind_eq_bind, Option.some_bind,
    Option.pure_def, Option.map_some', CmpOp.apply, Option.some.injEq]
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
    Option.bind_eq_bind, Option.some_bind, Option.pure_def, CmpOp.apply, I32.checkedAdd_toInt]
  by_cases hov : a.saddOverflow b = true
  · simp only [hov, if_true, show ((1 : BitVec 32) == 0) = false by decide, Bool.false_eq_true,
      if_false, Option.map_none', checkedWords]
  · simp only [Bool.not_eq_true] at hov
    simp only [hov, Bool.false_eq_true, if_false, show ((0 : BitVec 32) == 0) = true by decide,
      if_true, Option.map_some', checkedWords, Option.some.injEq, List.cons.injEq, and_true]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_add, BitVec.toInt_ofInt]

/-- The widening `i32` sum: `hi.toInt * 2^32 + lo.toNat` is the exact sum. -/
theorem i32Widening_eval : ∃ lo hi, (i32Widening x y).mapM (Expr.eval env) = some [lo, hi] ∧
    hi.toInt * 2 ^ 32 + lo.toNat = I32.wideningAdd a.toInt b.toInt := by
  simp only [i32Widening, List.mapM_cons, List.mapM_nil, Expr.eval, hx, hy, Option.bind_eq_bind,
    Option.some_bind, Option.pure_def, CmpOp.apply, BitVec.ult_eq_decide_lt]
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
  simp only [toI32Saturating, Expr.eval, hx, Option.bind_eq_bind, Option.some_bind,
    Option.pure_def, Option.map_some', CmpOp.apply, BitVec.ult_eq_decide, Option.some.injEq,
    U32.toI32Saturating, Nat.min_def, toNat_8]
  have := a.isLt
  by_cases h : a.toNat < 2 ^ 31
  · rw [if_pos (decide_eq_true h), if_pos (by omega), toInt_32, if_pos h]
    rfl
  · rw [if_neg (by simpa using h), if_neg (by omega)]
    rfl

theorem toU32Saturating_eval :
    ((toU32Saturating x).eval env).map BitVec.toNat = some (I32.toU32Saturating a.toInt) := by
  simp only [toU32Saturating, Expr.eval, hx, Option.bind_eq_bind, Option.some_bind,
    Option.pure_def, Option.map_some', CmpOp.apply, BitVec.ult_eq_decide, Option.some.injEq,
    I32.toU32Saturating, toNat_8]
  have := a.isLt
  rw [toInt_32]
  by_cases h : a.toNat < 2 ^ 31
  · rw [if_pos (decide_eq_true h), if_pos (by omega)]
    rfl
  · rw [if_neg (by simpa using h), if_neg (by omega)]
    show 0 = _
    omega

/-- The checked conversion from `u32` to `i32`: `[value, ok]` of `U32.toI32Checked`, the value
as its bits. -/
theorem castChecked_toI32 :
    (castChecked x).mapM (Expr.eval env) =
      some (checkedWords ((U32.toI32Checked a.toNat).map (BitVec.ofInt 32))) := by
  simp only [castChecked, List.mapM_cons, List.mapM_nil, Expr.eval, hx, Option.bind_eq_bind,
    Option.some_bind, Option.pure_def, CmpOp.apply, BitVec.ult_eq_decide, U32.toI32Checked_eq, toNat_8]
  by_cases h : a.toNat < 2 ^ 31
  · simp [h, checkedWords]
  · simp [h, checkedWords]

/-- The checked conversion from `i32` to `u32`: `[value, ok]` of `I32.toU32Checked`. -/
theorem castChecked_toU32 :
    (castChecked x).mapM (Expr.eval env) =
      some (checkedWords ((I32.toU32Checked a.toInt).map (BitVec.ofNat 32))) := by
  simp only [castChecked, List.mapM_cons, List.mapM_nil, Expr.eval, hx, Option.bind_eq_bind,
    Option.some_bind, Option.pure_def, CmpOp.apply, BitVec.ult_eq_decide, I32.toU32Checked_eq, toNat_8]
  by_cases h : a.toNat < 2 ^ 31
  · simp [h, checkedWords]
  · simp [h, checkedWords]

end

end OverflowPolicy
