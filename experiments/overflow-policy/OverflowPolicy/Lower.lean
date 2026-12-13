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

## The signed sum (`i32`), in `OverflowPolicy.Signed`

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

## Conversions between `u32` and `i32`, in `OverflowPolicy.Signed`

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
    simp only [Expr.eval, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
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
    simp only [Expr.eval, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    have h1 := upper_eval env a va ha
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [upper]
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos k)]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) h1
  | .select op a b t f, v, h => by
    simp only [Expr.eval, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨_, _, _, _, vt, ht, vf, hf, rfl⟩ := h
    have h1 := upper_eval env t vt ht
    have h2 := upper_eval env f vf hf
    simp only [upper, Nat.max_def]
    split <;> split <;> omega
  | .var _, v, _ | .xor _ _, v, _ | .or _ _, v, _ | .not _, v, _ | .shl _ _, v, _
  | .add _ _, v, _ | .sub _ _, v, _ | .mul _ _, v, _ | .rotl _ _, v, _ | .rem _ _, v, _
  | .div _ _, v, _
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

/-- The checked sum with the comparison removed where `test x y` holds: `[x + y, 1]`. The test
is a parameter so that check.sh can build the lowering with a wrong test, as a negative
control; `checked` uses `fits`. -/
def checkedWith (test : Expr → Expr → Bool) (x y : Expr) : List Expr :=
  if test x y then [.add x y, .lit 1] else checkedFull x y

/-- The checked sum: `[x + y, 1]` where `fits` proves that it never fails. -/
def checked (x y : Expr) : List Expr := checkedWith fits x y

/-- The widening sum: `[x + y, 0]` where `fits` proves that there is no carry. -/
def widening (x y : Expr) : List Expr := if fits x y then [.add x y, .lit 0] else wideningFull x y

/-! ## Unsigned: the proofs -/

section
variable (env : Env) (x y : Expr) (a b : BitVec 32) (hx : x.eval env = some a)
  (hy : y.eval env = some b)
include hx hy

theorem wrapping_eval :
    (wrapping x y).eval env = some (BitVec.ofNat 32 (U32.wrappingAdd a.toNat b.toNat)) := by
  simp only [wrapping, Expr.eval, hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, U32.wrappingAdd, Nat.mod_mod]

theorem saturatingFull_eval :
    (saturatingFull x y).eval env = some (BitVec.ofNat 32 (U32.saturatingAdd a.toNat b.toNat)) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [saturatingFull, Expr.eval, hx, hy, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq, CmpOp.apply, BitVec.ult_eq_decide_lt]
  apply BitVec.eq_of_toNat_eq
  have hs : U32.saturatingAdd a.toNat b.toNat < 2 ^ 32 := by
    simp only [U32.saturatingAdd, U32.max, Nat.min_def]; split <;> omega
  rw [toNat_lit _ hs]
  by_cases h : a + b < a
  · simp only [decide_eq_true h, ite_true]
    have := (add_lt_self_iff a b).1 h
    simp only [U32.saturatingAdd, U32.max, Nat.min_def]
    rw [if_neg (by omega)]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    have : a.toNat + b.toNat < 2 ^ 32 := by have := mt (add_lt_self_iff a b).2 h; omega
    simp only [U32.saturatingAdd, U32.max, Nat.min_def, BitVec.toNat_add]
    rw [if_pos (by omega)]
    omega

theorem checkedFull_eval :
    (checkedFull x y).mapM (Expr.eval env) =
      some (checkedWords ((U32.checkedAdd a.toNat b.toNat).map (BitVec.ofNat 32))) := by
  simp only [checkedFull, List.mapM_cons, List.mapM_nil, Expr.eval, hx, hy, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, CmpOp.apply, BitVec.ult_eq_decide_lt]
  by_cases h : a + b < a
  · have := (add_lt_self_iff a b).1 h
    simp only [decide_eq_true h, if_true, U32.checkedAdd, if_neg (show ¬ a.toNat + b.toNat < 2 ^ 32 by omega),
      Option.map_none, checkedWords]
  · have : a.toNat + b.toNat < 2 ^ 32 := by have := mt (add_lt_self_iff a b).2 h; omega
    simp only [h, decide_false, Bool.false_eq_true, if_false, U32.checkedAdd, if_pos this,
      Option.map_some, checkedWords, Option.some.injEq, List.cons.injEq, and_true]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_lit _ this]
    exact Nat.mod_eq_of_lt this

theorem wideningFull_eval : ∃ lo hi, (wideningFull x y).mapM (Expr.eval env) = some [lo, hi] ∧
    hi.toNat * 2 ^ 32 + lo.toNat = U32.wideningAdd a.toNat b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [wideningFull, List.mapM_cons, List.mapM_nil, Expr.eval, hx, hy, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, CmpOp.apply, BitVec.ult_eq_decide_lt]
  refine ⟨_, _, rfl, ?_⟩
  rw [BitVec.toNat_add, U32.wideningAdd]
  by_cases h : a + b < a
  · have := (add_lt_self_iff a b).1 h
    simp only [decide_eq_true h, ite_true]
    show 1 % 2 ^ 32 * 2 ^ 32 + _ = _
    omega
  · have : a.toNat + b.toNat < 2 ^ 32 := by have := mt (add_lt_self_iff a b).2 h; omega
    simp only [h, decide_false, Bool.false_eq_true, ite_false]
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
  unfold checked checkedWith
  split
  · next hf =>
    have hs := fits_sum env hf hx hy
    rw [(U32.policies_of_lt hs).2.2.1]
    simp only [List.mapM_cons, List.mapM_nil, Expr.eval, hx, hy, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Option.map_some, checkedWords, Option.some.injEq,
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
      Option.bind_some, Option.pure_def]
    refine ⟨_, _, rfl, ?_⟩
    rw [BitVec.toNat_add, U32.wideningAdd]
    show 0 % 2 ^ 32 * 2 ^ 32 + _ = _
    omega
  · exact wideningFull_eval env x y a b hx hy

end

end OverflowPolicy
