import RefinedValues.Refined
import Conversions

/-!
# Refinements of `u32` words: not zero, and below a bound

A `u32` is a `BitVec 32`, as in the IR of the evidentc library, whose `+` and `*` wrap modulo
`2^32`. Two properties:

* `NonZero x`: `x ≠ 0`. It is the predicate `Evident.Verification.StatePred.nonzero` of evident-std
  (`nonZero_iff_statePred`), whose Rust type is `NonZeroU32` (`Evidentc.ContractTarget.rustType`).
* `Below n x`: `x < n` as natural numbers. Every word is `Below (2^32)` (`below_top`).

## Propagation, and where it stops

The operations of the machine are not those of ℕ, so each rule has a side condition that keeps
the operation in the range where the two agree, and a counterexample without it.

* `+`: with `a < m`, `b < n` and `m + n ≤ 2^32 + 1` the sum does not wrap, it is the sum in ℕ
  (`add_exact`) and is below `m + n - 1` (`below_add`); a sum that does not wrap keeps a non-zero
  operand non-zero (`nonZero_add`). Without the condition: `0xFFFFFFFF + 1 = 0`, two non-zero
  words with a zero sum (`nonZero_add_wraps`).
* `*`: non-zero times non-zero is non-zero when the product in ℕ is below `2^32`
  (`nonZero_mul`). Without the condition: `0x10000 * 0x10000 = 0` (`nonZero_mul_wraps`). With
  `a ≤ m`, `b ≤ n` and `m * n < 2^32` the product is the product in ℕ and at most `m * n`
  (`below_mul`).
* `%`: a non-zero divisor bounds the remainder, `a % b < b` (`below_rem`), and the remainder
  never exceeds the dividend (`rem_le`). With a zero divisor the value of `%` on `BitVec`, which
  is the IR's, is the dividend (`rem_zero`); what a target does with a zero divisor is not
  modelled here, and `NonZero b` is the evidence under which the question does not arise.

## Conversion

* `Below m` is `Below n` for `m ≤ n` (`below_weaken`); `NonZero` is `¬ Below 1`
  (`nonZero_iff_not_below_one`).
* To a narrower integer: for a word below `2^k`, the checked narrowing of
  `experiments/conversions` succeeds and keeps the value (`narrow_of_below`).
* To binary32: a word that is at most `2^24` converts exactly (`ofU32_exact_of_below`), and a
  non-zero word converts to a finite value with a clear sign bit and a positive number of units
  (`ofU32_positive`); both from `Conversions.ofU32_spec`. That such a value is `Positive` is
  `positive_ofU32` of `RefinedValues.F32`, where `Positive` is defined.

Searched before defining: `Evident.Verification.StatePred.nonzero` (reused as the meaning of `NonZero`);
`Evidentc.Ir.Expr.nonZero` and `Expr.below32` (properties of the syntax of an expression, not of
a value); `OverflowPolicy.upper` (a bound read off the syntax); `Conversions.FitsIn24`,
`uNarrowChecked`, `ofU32_spec` (reused). No existing definition of a value below a bound was
found in Evidentc or the experiments; Lean core's `Fin n` is a bounded natural number, not a
bounded 32-bit word.
-/

namespace RefinedValues

open Evidentc.Binary32

/-- The word is not zero. -/
def NonZero (x : BitVec 32) : Prop := x ≠ 0

/-- The word is below `n`, as a natural number. -/
def Below (n : Nat) (x : BitVec 32) : Prop := x.toNat < n

instance : DecidablePred NonZero := fun x => inferInstanceAs (Decidable (x ≠ 0))
instance (n : Nat) : DecidablePred (Below n) := fun x => inferInstanceAs (Decidable (x.toNat < n))

/-- `NonZero` is the predicate `nonzero` of the contract language of evident-std. -/
theorem nonZero_iff_statePred (x : BitVec 32) :
    NonZero x ↔ Evident.Verification.StatePred.nonzero.holds x := Iff.rfl

theorem nonZero_iff_toNat (x : BitVec 32) : NonZero x ↔ x.toNat ≠ 0 := by
  unfold NonZero
  constructor
  · intro h h0
    exact h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  · intro h hx
    exact h (by rw [hx]; rfl)

theorem nonZero_iff_not_below_one (x : BitVec 32) : NonZero x ↔ ¬ Below 1 x := by
  rw [nonZero_iff_toNat]; unfold Below; omega

/-! ## Introduction -/

/-- A literal carries its evidence by evaluation, with no run-time check. -/
def five : Refined NonZero := ⟨5, by decide⟩

/-- A literal below a bound. -/
def seven : Refined (Below 8) := ⟨7, by decide⟩

/-- The run-time check accepts `7` and rejects `8` and `0`. -/
theorem check_examples :
    (Refined.check (Below 8) 7).map Subtype.val = some 7 ∧
      (Refined.check (Below 8) 8).map Subtype.val = none ∧
      (Refined.check NonZero 0).map Subtype.val = none ∧
      (Refined.check NonZero 1).map Subtype.val = some 1 := by
  decide

/-! ## Conversion between bounds -/

theorem below_weaken {m n : Nat} (h : m ≤ n) {x : BitVec 32} (hx : Below m x) : Below n x :=
  Nat.lt_of_lt_of_le hx h

/-- Every word is below `2^32`: the bound that carries no information. -/
theorem below_top (x : BitVec 32) : Below (2 ^ 32) x := x.isLt

/-! ## Propagation through `+` -/

/-- With bounds that sum to at most `2^32 + 1`, the wrapping sum is the sum in ℕ. -/
theorem add_exact {m n : Nat} {a b : BitVec 32} (ha : Below m a) (hb : Below n b)
    (h : m + n ≤ 2 ^ 32 + 1) : (a + b).toNat = a.toNat + b.toNat := by
  unfold Below at ha hb
  rw [BitVec.toNat_add]
  omega

/-- **Bounded plus bounded is bounded**, when the bounds exclude a wrap. -/
theorem below_add {m n : Nat} {a b : BitVec 32} (ha : Below m a) (hb : Below n b)
    (h : m + n ≤ 2 ^ 32 + 1) : Below (m + n - 1) (a + b) := by
  have he := add_exact ha hb h
  unfold Below at *
  omega

/-- A sum that does not wrap keeps a non-zero operand non-zero. -/
theorem nonZero_add {a b : BitVec 32} (ha : NonZero a) (h : a.toNat + b.toNat < 2 ^ 32) :
    NonZero (a + b) := by
  rw [nonZero_iff_toNat] at ha ⊢
  rw [BitVec.toNat_add]
  omega

/-- Without the side condition: two non-zero words whose wrapping sum is zero. -/
theorem nonZero_add_wraps :
    NonZero 0xFFFFFFFF ∧ NonZero 1 ∧ (0xFFFFFFFF : BitVec 32) + 1 = 0 ∧
      ¬ NonZero ((0xFFFFFFFF : BitVec 32) + 1) := by
  decide

/-! ## Propagation through `*` -/

/-- A product below `2^32` in ℕ is the wrapping product. -/
theorem mul_exact {a b : BitVec 32} (h : a.toNat * b.toNat < 2 ^ 32) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt h

/-- **Non-zero times non-zero is non-zero, when the product does not wrap.** -/
theorem nonZero_mul {a b : BitVec 32} (ha : NonZero a) (hb : NonZero b)
    (h : a.toNat * b.toNat < 2 ^ 32) : NonZero (a * b) := by
  rw [nonZero_iff_toNat] at ha hb ⊢
  rw [mul_exact h]
  exact Nat.mul_ne_zero ha hb

/-- Without the side condition: `0x10000 * 0x10000 = 2^32`, which wraps to zero. -/
theorem nonZero_mul_wraps :
    NonZero 0x10000 ∧ (0x10000 : BitVec 32) * 0x10000 = 0 ∧
      ¬ NonZero ((0x10000 : BitVec 32) * 0x10000) := by
  decide

/-- **Bounded times bounded is bounded**: with `a ≤ m`, `b ≤ n` and `m * n < 2^32`, the product
is the product in ℕ and at most `m * n`. -/
theorem below_mul {m n : Nat} {a b : BitVec 32} (ha : Below (m + 1) a) (hb : Below (n + 1) b)
    (h : m * n < 2 ^ 32) :
    (a * b).toNat = a.toNat * b.toNat ∧ Below (m * n + 1) (a * b) := by
  unfold Below at *
  have hle : a.toNat * b.toNat ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
  have he := mul_exact (a := a) (b := b) (by omega)
  exact ⟨he, by omega⟩

/-! ## Propagation through `%` -/

/-- **A non-zero divisor bounds the remainder.** -/
theorem below_rem (a : BitVec 32) {b : BitVec 32} (hb : NonZero b) : Below b.toNat (a % b) := by
  rw [nonZero_iff_toNat] at hb
  unfold Below
  rw [BitVec.toNat_umod]
  exact Nat.mod_lt _ (by omega)

/-- The remainder never exceeds the dividend, whatever the divisor. -/
theorem rem_le (a b : BitVec 32) : (a % b).toNat ≤ a.toNat := by
  rw [BitVec.toNat_umod]
  exact Nat.mod_le _ _

/-- The IR's value of a remainder by zero is the dividend (Rust panics instead). -/
theorem rem_zero (a : BitVec 32) : a % 0 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod]
  exact Nat.mod_zero _

/-! ## Conversion to other representations -/

/-- **A word below `2^k` narrows to `k` bits without a failure and without a change.** -/
theorem narrow_of_below {k : Nat} {w : BitVec 32} (h : Below (2 ^ k) w) :
    Conversions.uNarrowChecked k w = some (w.setWidth k) ∧ (w.setWidth k).toNat = w.toNat :=
  ⟨((Conversions.uNarrowChecked_spec k).1 w).1 h, ((Conversions.uNarrowChecked_spec k).2 w h).1⟩

/-- **A word that is at most `2^24` converts to binary32 exactly**: the value of `ofU32 n`, in
units of `2^-149`, is `n * 2^149`. -/
theorem ofU32_exact_of_below {n : BitVec 32} (h : Below (2 ^ 24 + 1) n) :
    signedUnits (ofU32 n) = ((n.toNat * 2 ^ 149 : Nat) : Int) :=
  (Conversions.ofU32_exact_iff n).2 (Conversions.fitsIn24_of_le n.toNat (by unfold Below at h; omega))

/-- **A non-zero word converts to a finite binary32 value with a clear sign bit and a positive
number of units**, whether or not the conversion rounds. -/
theorem ofU32_positive {n : BitVec 32} (h : NonZero n) :
    isFinite (ofU32 n) = true ∧ signBit (ofU32 n) = false ∧ 0 < units (ofU32 n) := by
  rw [nonZero_iff_toNat] at h
  obtain ⟨hf, hs, _, hr, _⟩ := Conversions.ofU32_spec n h
  refine ⟨hf, hs, ?_⟩
  apply Nat.pos_of_ne_zero
  intro h0
  rw [h0] at hr
  have hp : 0 < n.toNat * 2 ^ 149 := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  generalize n.toNat * 2 ^ 149 = N at hr hp
  omega

end RefinedValues
