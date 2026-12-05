import RefinedValues.U32
import TwoSum.Bridge
import TwoSum.Controls

/-!
# Refinements of binary32 values, and real against rounded positivity

A binary32 value is its bit pattern, a `BitVec 32`, in the executable model of the evidentc
library (`Evidentc.Binary32`: round to nearest, ties to even, with subnormals, infinities and
NaN). Two properties of a bit pattern:

* `Finite x`: not an infinity and not a NaN (`Binary32.isFinite`).
* `Positive x`: not a NaN, not a zero, and the sign bit clear. `+∞` is positive
  (`positive_inf`). This is *rounded* positivity: a property of the value that the machine
  holds. For a finite value it is positivity of the represented value
  (`positive_iff_signedUnits`). On every bit pattern it is the comparison `0 < x` of the
  library, `Binary32.lt (zero false) x`, IEEE 754 compareQuietLess (`positive_iff_lt`); that a
  target's `0 < x` computes that comparison is the library's assumption about its targets, not a
  theorem here.

*Real* positivity is a property of the mathematical quantity. The quantities here are
non-negative rationals `p / q` in units of `2^-149` (the smallest positive binary32 value), with
`q > 0`; `p / q` is positive exactly when `0 < p`. Lean core has no rational numbers, so the
statements keep the numerator and the denominator apart.

## Real positivity does not give rounded positivity

Rounding `p / q` units to binary32 gives a positive value **exactly when `q < 2 * p`**, that is,
when the quantity is above half the smallest positive value, `2^-150` (`positive_ofRat_iff`,
from `roundMag_eq_zero_iff`). At or below that it rounds to `+0` (`rounds_to_zero`; a tie at
exactly `2^-150` goes to the even neighbour, which is `0`: `threshold_examples`). So `0 < x` in the mathematical model
does not give `0 < round x` (`real_positive_not_rounded`), and the sufficient condition that
does not mention the tie is `x ≥ 2^-149`, the smallest positive representable value
(`positive_of_ge_min`).

For the operations, on finite operands:

* `+` of two positive values is positive (`positive_add`): a sum of representable positive
  values is at least `2^-149`.
* `-`: the rounded difference `x - y` is positive exactly when the difference of the two
  *represented* values is (`positive_sub_iff`): the model has subnormals (gradual underflow), so
  two different finite values never have a zero difference. What is lost is lost earlier, when
  the operands were rounded: `2^24 + 1` and `2^24` are different integers with the positive
  difference `1`, they convert to the same binary32 value, and the rounded difference is `+0`
  (`rounded_operands_lose_positivity`). With operands that convert exactly (at most `2^24`,
  `ofU32_exact_of_below`) the difference keeps its sign (`positive_sub_ofU32`).
* `*` of two positive values is positive exactly when the real product is above `2^-150`
  (`positive_mul_iff`); `2^-100 * 2^-100` is a positive real number and rounds to `+0`
  (`mul_underflows`).
* A target that flushes subnormal results to zero loses more: `flush` is a model of such a
  target, written here, and the positive difference `1.5 * 2^-126 - 2^-126` of two normal values is flushed
  to zero (`flush_loses_positivity`). A normal value is not changed (`flush_of_isNormal`).

## Finiteness needs a range

A value of `p` units with `p < 2^276` (below `2^127`) rounds to a finite value
(`finite_ofRat_one`), so the sum of two finite values whose magnitudes sum below `2^127` is
finite (`finite_add`). Without a range it is not: the largest finite value plus itself is `+∞`
(`finite_add_overflows`).

Searched before defining: `Evidentc.Binary32` has `isFinite`, `isNaN`, `isZero`, `signBit`,
`units` and `signedUnits` (reused) and no predicate for a positive value; its comparison `lt`
was added after `Positive`, which is kept as the definition because the proofs read its three
conditions, and is proven equal to `0 < x` (`positive_iff_lt`);
`experiments/runtime-interval` has `Pos` over mathlib's ℝ and the classifier `cls`, whose class
`pos` has the condition of `Positive` (its package requires mathlib, so neither is reused);
`experiments/two-sum` has the decoding of `add` and `sub` and the lemmas on negation
(`TwoSum.add_eq`, `TwoSum.signedUnits_neg`, reused); `experiments/conversions` has the rounding
of an integer number of units (`Conversions.roundMag_one`, reused), and `TwoSum.ftz`
(`TwoSum.Controls`), a rounding function (sign, numerator and denominator to a bit pattern) that
is round to nearest even with a subnormal result replaced by the zero of that sign. `ftz` rounds
a fraction and so cannot be applied to a bit pattern that is already a result, such as the value
of `sub x y`; `flush` is the same condition as a function of a bit pattern, defined here, and
`flush_ofRat` proves that `flush` after `ofRat` is `ftz`.
-/

namespace RefinedValues

open Evidentc Evidentc.Binary32

/-- The value is neither an infinity nor a NaN. -/
def Finite (x : BitVec 32) : Prop := isFinite x = true

/-- Rounded positivity: the value is not a NaN, not a zero, and its sign bit is clear. -/
def Positive (x : BitVec 32) : Prop := isNaN x = false ∧ isZero x = false ∧ signBit x = false

instance : DecidablePred Finite := fun x => inferInstanceAs (Decidable (isFinite x = true))
instance : DecidablePred Positive := fun x =>
  inferInstanceAs (Decidable (isNaN x = false ∧ isZero x = false ∧ signBit x = false))

/-! ## Rounding to zero -/

/-- **`p / q` units round to the magnitude `0` exactly when `2 * p ≤ q`**: at or below half the
smallest positive value. -/
theorem roundMag_eq_zero_iff (p q : Nat) (hq : 0 < q) : roundMag p q = 0 ↔ 2 * p ≤ q := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hc
    simp only [roundMag] at h
    generalize log2 (p / q) - 23 = s at h
    have hinf : 0 < infMag := by decide
    have h0 := Nat.eq_zero_of_add_eq_zero
      ((Nat.le_total _ infMag).elim (fun hle => (Nat.min_eq_left hle).symm.trans h)
        (fun hge => absurd ((Nat.min_eq_right hge).symm.trans h) (by omega)))
    obtain ⟨hs0, hm⟩ := h0
    obtain rfl : s = 0 := by omega
    rw [Nat.pow_zero, Nat.mul_one] at hm
    split at hm
    · exact absurd hm (Nat.succ_ne_zero _)
    · next hneg =>
      have hdm := Nat.div_add_mod p q
      rw [hm, Nat.mul_zero, Nat.zero_add] at hdm
      rw [hdm] at hneg
      omega
  · intro h
    have hpq : p / q = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : p % q = p := Nat.mod_eq_of_lt (by omega)
    have hs : log2 (p / q) - 23 = 0 := by rw [hpq, log2_eq, Nat.log2_zero]
    simp only [roundMag]
    rw [hs]
    simp only [Nat.pow_zero, Nat.mul_one, hpq, hmod]
    rw [if_neg (by omega)]
    decide

theorem roundMag_le (p q : Nat) : roundMag p q ≤ infMag := by
  simp only [roundMag]
  exact Nat.min_le_right _ _

/-- A magnitude of at most `infMag` with a sign: never a NaN, a zero exactly for the magnitude
`0`, and of that sign. -/
theorem signed_facts (neg : Bool) (b : Nat) (hb : b ≤ infMag) :
    isNaN (signed neg b) = false ∧ (isZero (signed neg b) = true ↔ b = 0) ∧
      signBit (signed neg b) = neg := by
  unfold infMag at hb
  have h2 := TwoSum.signed_toNat neg b (by omega)
  refine ⟨?_, ?_, (Conversions.units_signed neg b (by omega)).2⟩
  · unfold isNaN expField fracField
    rw [h2]
    have h : (if neg = true then 2 ^ 31 + b else b) / 2 ^ 23 % 2 ^ 8 = 255 →
        (if neg = true then 2 ^ 31 + b else b) % 2 ^ 23 = 0 := by split <;> omega
    generalize (if neg = true then 2 ^ 31 + b else b) / 2 ^ 23 % 2 ^ 8 = E at h
    generalize (if neg = true then 2 ^ 31 + b else b) % 2 ^ 23 = F at h
    by_cases hE : E = 255
    · simp [hE, h hE]
    · simp [hE]
  · unfold isZero
    rw [h2]
    have h : (if neg = true then 2 ^ 31 + b else b) % 2 ^ 31 = b := by split <;> omega
    rw [h]
    simp

/-- **Rounded positivity of a rounded quantity**: `p / q` units, rounded to nearest, is a
positive binary32 value exactly when `q < 2 * p`. -/
theorem positive_ofRat_iff (p q : Nat) (hq : 0 < q) : Positive (ofRat false p q) ↔ q < 2 * p := by
  obtain ⟨h1, h2, h3⟩ := signed_facts false (roundMag p q) (roundMag_le p q)
  have hz := roundMag_eq_zero_iff p q hq
  unfold Positive ofRat
  rw [h1, h3]
  constructor
  · rintro ⟨_, hz', _⟩
    apply Nat.lt_of_not_le
    intro hle
    rw [h2.2 (hz.2 hle)] at hz'
    cases hz'
  · intro h
    refine ⟨rfl, ?_, rfl⟩
    cases hc : isZero (signed false (roundMag p q)) with
    | false => rfl
    | true => have := hz.1 (h2.1 hc); omega

/-- A quantity of at most half the smallest positive value rounds to `+0`. -/
theorem rounds_to_zero {p q : Nat} (hq : 0 < q) (h : 2 * p ≤ q) : ofRat false p q = zero false := by
  unfold ofRat zero
  rw [(roundMag_eq_zero_iff p q hq).2 h]

/-- **Real positivity does not give rounded positivity**: a positive rational, `1 / 2` unit
(`2^-150`), whose rounded value is not positive. -/
theorem real_positive_not_rounded : ∃ p q, 0 < p ∧ 0 < q ∧ ¬ Positive (ofRat false p q) :=
  ⟨1, 2, by decide, by decide, by rw [positive_ofRat_iff 1 2 (by decide)]; decide⟩

/-- The two sides of the threshold, as values: `1 / 2` unit (`2^-150`, a tie) rounds to `+0`, and
`3 / 4` unit rounds to the smallest positive value, `2^-149`. -/
theorem threshold_examples :
    ofRat false 1 2 = 0x00000000 ∧ ¬ Positive (ofRat false 1 2) ∧
      ofRat false 3 4 = 0x00000001 ∧ Positive (ofRat false 3 4) := by
  decide +kernel

/-- **Positivity is kept from the smallest positive representable value up**: `p / q ≥ 1` unit. -/
theorem positive_of_ge_min {p q : Nat} (hq : 0 < q) (h : q ≤ p) : Positive (ofRat false p q) :=
  (positive_ofRat_iff p q hq).2 (by omega)

/-! ## Finiteness -/

/-- Fewer than `2^23` units are a subnormal or zero, and are not rounded. -/
theorem roundMag_small (p : Nat) (h : p < 2 ^ 23) : roundMag p 1 = p := by
  have hs : log2 (p / 1) - 23 = 0 := by
    rw [Nat.div_one, log2_eq]
    by_cases hp : p = 0
    · subst hp; rw [Nat.log2_zero]
    · have := (Nat.log2_lt hp).2 h; omega
  simp only [roundMag]
  rw [hs]
  simp only [Nat.pow_zero, Nat.mul_one, Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add]
  rw [if_neg (by omega)]
  unfold infMag
  exact Nat.min_eq_left (by omega)

/-- **A magnitude below `2^276` units (`2^127`) rounds to a finite value.** -/
theorem finite_ofRat_one (neg : Bool) (p : Nat) (h : p < 2 ^ 276) : Finite (ofRat neg p 1) := by
  unfold Finite ofRat
  by_cases hp : 2 ^ 23 ≤ p
  · obtain ⟨m, hr, _, hm2, hs, _⟩ := Conversions.roundMag_one p hp h
    rw [hr]
    exact Conversions.isFinite_signed _ _ (Conversions.mag_lt_infMag _ m hm2 hs)
  · have hp' : p < 2 ^ 23 := Nat.lt_of_not_le hp
    rw [roundMag_small p hp']
    exact Conversions.isFinite_signed _ _ (by unfold infMag; omega)

theorem natAbs_signedUnits (x : BitVec 32) : (signedUnits x).natAbs = units x := by
  unfold signedUnits; split <;> simp

/-- **Finite plus finite is finite, when the magnitudes sum below `2^127`.** -/
theorem finite_add {x y : BitVec 32} (hx : Finite x) (hy : Finite y)
    (h : units x + units y < 2 ^ 276) : Finite (add x y) := by
  unfold Finite at hx hy
  show isFinite (add x y) = true
  rw [TwoSum.add_eq hx hy]
  unfold roundSum
  split
  · exact TwoSum.isFinite_zero _
  · apply finite_ofRat_one
    have h1 := natAbs_signedUnits x
    have h2 := natAbs_signedUnits y
    have := Int.natAbs_add_le (signedUnits x) (signedUnits y)
    omega

/-- Without the range: the largest finite value plus itself is `+∞`. -/
theorem finite_add_overflows :
    Finite 0x7F7FFFFF ∧ add 0x7F7FFFFF 0x7F7FFFFF = 0x7F800000 ∧
      ¬ Finite (add 0x7F7FFFFF 0x7F7FFFFF) := by
  decide +kernel

/-! ## Positivity through the operations -/

/-- A value that is not a zero has a positive number of units. -/
theorem units_pos_of_not_isZero {x : BitVec 32} (h : isZero x = false) : 0 < units x := by
  unfold isZero at h
  have h' : x.toNat % 2 ^ 31 ≠ 0 := by simpa using h
  unfold units expField fracField
  split
  · omega
  · exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)

/-- A zero has no units. -/
theorem units_eq_zero_of_isZero {x : BitVec 32} (h : isZero x = true) : units x = 0 := by
  unfold isZero at h
  have h' : x.toNat % 2 ^ 31 = 0 := by simpa using h
  unfold units expField fracField
  have he : x.toNat / 2 ^ 23 % 2 ^ 8 = 0 := by omega
  rw [if_pos he]
  omega

/-- **`Positive` is positivity of the represented value**, for a finite bit pattern: the signed
number of units is above zero. -/
theorem positive_iff_signedUnits {x : BitVec 32} (hx : Finite x) :
    Positive x ↔ 0 < signedUnits x := by
  unfold Finite at hx
  constructor
  · rintro ⟨_, hz, hs⟩
    have := units_pos_of_not_isZero hz
    unfold signedUnits
    rw [hs]
    simp only [Bool.false_eq_true, if_false]
    omega
  · intro h
    unfold signedUnits at h
    cases hs : signBit x with
    | true => rw [hs] at h; simp only [if_true] at h; omega
    | false =>
      rw [hs] at h
      simp only [Bool.false_eq_true, if_false] at h
      refine ⟨not_isNaN_of_isFinite hx, ?_, hs⟩
      cases hz : isZero x with
      | false => rfl
      | true => have := units_eq_zero_of_isZero hz; omega

/-- **`Positive` is the comparison `0 < x`** of the shared library, on every bit pattern:
`Binary32.lt` (IEEE 754 compareQuietLess, the `<` of `Evidentc.Ir.FExpr.selectLt`) with `+0` on
the left. A NaN is unordered, both zeros equal `+0`, and `+∞` is above it. -/
theorem positive_iff_lt (x : BitVec 32) : Positive x ↔ lt (zero false) x = true := by
  have hn : isNaN (zero false) = false := by decide
  have hs0 : signedUnits (zero false) = 0 := by decide
  unfold lt
  rw [hn, hs0]
  simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨hnan, hz, hs⟩
    have := units_pos_of_not_isZero hz
    refine ⟨hnan, ?_⟩
    unfold signedUnits
    rw [hs]
    simp only [Bool.false_eq_true, if_false]
    omega
  · rintro ⟨hnan, h⟩
    unfold signedUnits at h
    cases hs : signBit x with
    | true => rw [hs] at h; simp only [if_true] at h; omega
    | false =>
      rw [hs] at h
      simp only [Bool.false_eq_true, if_false] at h
      refine ⟨hnan, ?_, hs⟩
      cases hz : isZero x with
      | false => rfl
      | true => have := units_eq_zero_of_isZero hz; omega

/-- `+∞` is positive and is not finite: rounded positivity does not give finiteness. -/
theorem positive_inf : Positive (inf false) ∧ ¬ Finite (inf false) := by
  decide +kernel

/-- **Positive plus positive is positive**, on finite operands. -/
theorem positive_add {x y : BitVec 32} (hx : Finite x) (hy : Finite y) (px : Positive x)
    (py : Positive y) : Positive (add x y) := by
  unfold Finite at hx hy
  obtain ⟨_, hzx, hsx⟩ := px
  obtain ⟨_, _, hsy⟩ := py
  have ux := units_pos_of_not_isZero hzx
  have hsu : signedUnits x = (units x : Int) := by unfold signedUnits; rw [hsx]; rfl
  have hsv : signedUnits y = (units y : Int) := by unfold signedUnits; rw [hsy]; rfl
  rw [TwoSum.add_eq hx hy, hsu, hsv]
  unfold roundSum
  rw [if_neg (by omega),
    show decide ((units x : Int) + (units y : Int) < 0) = false from decide_eq_false (by omega),
    show ((units x : Int) + (units y : Int)).natAbs = units x + units y by omega]
  exact (positive_ofRat_iff _ 1 (by decide)).2 (by omega)

/-- **The rounded difference of two finite values is positive exactly when the difference of the
represented values is**: subtraction of representable values does not lose the sign. -/
theorem positive_sub_iff {x y : BitVec 32} (hx : Finite x) (hy : Finite y) :
    Positive (sub x y) ↔ signedUnits y < signedUnits x := by
  unfold Finite at hx hy
  rw [TwoSum.sub_eq, TwoSum.add_eq hx (by rw [TwoSum.isFinite_neg]; exact hy),
    TwoSum.signedUnits_neg]
  unfold roundSum
  constructor
  · intro hp
    apply Int.lt_of_not_ge
    intro hn
    by_cases h0 : signedUnits x + -signedUnits y = 0
    · rw [if_pos h0] at hp
      revert hp
      cases (signBit x && signBit (neg y)) <;> decide
    · rw [if_neg h0, show decide (signedUnits x + -signedUnits y < 0) = true from
        decide_eq_true (by omega)] at hp
      have hs := (signed_facts true (roundMag (signedUnits x + -signedUnits y).natAbs 1)
        (roundMag_le _ _)).2.2
      have hp' := hp.2.2
      unfold ofRat at hp'
      rw [hs] at hp'
      cases hp'
  · intro h
    rw [if_neg (by omega), show decide (signedUnits x + -signedUnits y < 0) = false from
      decide_eq_false (by omega)]
    exact (positive_ofRat_iff _ 1 (by decide)).2 (by omega)

/-- The product of two finite values. -/
theorem mul_eq {x y : BitVec 32} (hx : isFinite x = true) (hy : isFinite y = true) :
    mul x y = ofRat (signBit x != signBit y) (units x * units y) (2 ^ 149) := by
  simp [mul, mulWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
    not_isInf_of_isFinite hx, not_isInf_of_isFinite hy]

/-- **The product of two finite values with clear sign bits is positive exactly when the real
product is above `2^-150`** (`units x * units y / 2^149` units above one half). -/
theorem positive_mul_iff {x y : BitVec 32} (hx : Finite x) (hy : Finite y)
    (hsx : signBit x = false) (hsy : signBit y = false) :
    Positive (mul x y) ↔ 2 ^ 149 < 2 * (units x * units y) := by
  rw [mul_eq hx hy, hsx, hsy]
  exact positive_ofRat_iff _ _ (Nat.two_pow_pos _)

/-- Underflow: `2^-100` is positive and finite, and its square, the positive real number
`2^-200`, rounds to `+0`. -/
theorem mul_underflows :
    Positive 0x0D800000 ∧ Finite 0x0D800000 ∧ mul 0x0D800000 0x0D800000 = 0x00000000 ∧
      ¬ Positive (mul 0x0D800000 0x0D800000) := by
  decide +kernel

/-- **Positivity lost before the subtraction**: the integers `2^24 + 1` and `2^24` differ by
`1`, convert to the same binary32 value, and the rounded difference is `+0`. -/
theorem rounded_operands_lose_positivity :
    (0x01000000 : BitVec 32).toNat < (0x01000001 : BitVec 32).toNat ∧
      sub (ofU32 0x01000001) (ofU32 0x01000000) = 0x00000000 ∧
      ¬ Positive (sub (ofU32 0x01000001) (ofU32 0x01000000)) := by
  decide +kernel

/-- **With operands that convert exactly, the difference keeps its sign**: for `b < a ≤ 2^24`,
the binary32 difference of the converted words is positive. -/
theorem positive_sub_ofU32 {a b : BitVec 32} (ha : Below (2 ^ 24 + 1) a)
    (hb : Below (2 ^ 24 + 1) b) (h : b.toNat < a.toNat) :
    Positive (sub (ofU32 a) (ofU32 b)) := by
  have hfa : Finite (ofU32 a) := (Conversions.ofU32_spec a (by omega)).1
  have hfb : Finite (ofU32 b) := by
    by_cases h0 : b.toNat = 0
    · have : b = 0 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      subst this; decide +kernel
    · exact (Conversions.ofU32_spec b h0).1
  rw [positive_sub_iff hfa hfb, ofU32_exact_of_below ha, ofU32_exact_of_below hb]
  exact Int.ofNat_lt.2 (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _))

/-! ## Flushing subnormals to zero -/

/-- A subnormal value replaced by the zero of its sign: a model, written here, of a target that
flushes subnormal results to zero. Not a model of any implementation. -/
def flush (x : BitVec 32) : BitVec 32 := if expField x = 0 then zero (signBit x) else x

/-- Flushing loses positivity that the IEEE 754 model keeps: the smallest positive value, and
the positive difference `1.5 * 2^-126 - 2^-126 = 2^-127` of two normal values. -/
theorem flush_loses_positivity :
    Positive 0x00000001 ∧ flush 0x00000001 = 0x00000000 ∧ ¬ Positive (flush 0x00000001) ∧
      isNormal 0x00C00000 = true ∧ isNormal 0x00800000 = true ∧
      sub 0x00C00000 0x00800000 = 0x00400000 ∧ Positive (sub 0x00C00000 0x00800000) ∧
      flush (sub 0x00C00000 0x00800000) = 0x00000000 ∧
      ¬ Positive (flush (sub 0x00C00000 0x00800000)) := by
  decide +kernel

/-- **`flush` after round to nearest even is the flushing rounding of `experiments/two-sum`.** -/
theorem flush_ofRat (neg : Bool) (p q : Nat) : flush (ofRat neg p q) = TwoSum.ftz neg p q := by
  have hs : signBit (ofRat neg p q) = neg := (signed_facts neg (roundMag p q) (roundMag_le p q)).2.2
  unfold flush TwoSum.ftz
  rw [hs]

/-- **A non-zero word converts to a finite `Positive` value**, whether or not the conversion
rounds. -/
theorem positive_ofU32 {n : BitVec 32} (h : NonZero n) :
    Finite (ofU32 n) ∧ Positive (ofU32 n) := by
  obtain ⟨hf, hs, hu⟩ := ofU32_positive h
  refine ⟨hf, (positive_iff_signedUnits hf).2 ?_⟩
  unfold signedUnits
  rw [hs]
  simp only [Bool.false_eq_true, if_false]
  omega

/-- A normal value is not flushed. -/
theorem flush_of_isNormal {x : BitVec 32} (h : isNormal x = true) : flush x = x := by
  unfold isNormal at h
  unfold flush
  rw [if_neg]
  intro h0
  rw [h0] at h
  cases h

end RefinedValues
