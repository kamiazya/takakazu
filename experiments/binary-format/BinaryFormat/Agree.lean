import BinaryFormat.Encoding
import BinaryFormat.Ops
import Evidentc.Target.Binary32

/-!
# The binary32 instance agrees with the shared library's `Evidentc.Binary32`

`Evidentc.Binary32` is a model of binary32 on bit patterns (`BitVec 32`): the magnitude of a
finite pattern in units of `2^-149` (`units`), a rounding function that returns magnitude bits
(`roundMag`, `ofRat`) and operations by cases on the bits (`addWith`, `mulWith`, `divWith`).
The model of this package is on values (`Val`) of an arbitrary format. This module proves that
its instance `binary32` is the same arithmetic, for round to nearest, ties to even:

* decoding: `dec_cases`, for every one of the `2^32` patterns, the pattern is a NaN, an
  infinity or a finite value in both models, with the same sign and the same number of units;
  and a unit is `2^-149` in both (`binary32_unit`);
* encoding: `enc_dec`, every pattern that is not a NaN is the encoding of its value;
* rounding: `ofRat_agrees`, for every sign and every `p` and `q` (zero included, where both
  divide by zero in the same way), the encoding of `round binary32 .nearestEven` is
  `Binary32.ofRat`;
* operations: `add_agrees`, `sub_agrees`, `mul_agrees`, `div_agrees`, for every pair of
  patterns, NaN, infinities, zeros of both signs and subnormals included, the encoding of the
  generic operation on the decoded operands is the pattern that `Binary32.add`, `sub`, `mul`,
  `div` return. Both models return the one quiet NaN `0x7FC00000` for every NaN result.

Nothing here is about the other rounding directions: `Evidentc.Binary32` has only round to
nearest, ties to even, and its `addWith` fixes the sign of an exact zero sum for that direction.
Its `sqrt`, `trunc`, `toU32`, `ofBits`, `ofU32` and `ofDecimal` have no counterpart defined
here, though the last two are `ofRat` of a fraction, which `ofRat_agrees` covers.
-/

set_option exponentiation.threshold 512

namespace BinaryFormat

open Evidentc

/-- The value of a 32-bit pattern in the generic model. -/
def dec (x : BitVec 32) : Val := decode binary32 x.toNat

/-- The 32-bit pattern of a value of the generic model. -/
def enc (v : Val) : BitVec 32 := BitVec.ofNat 32 (encode binary32 v)

theorem binary32_valid : binary32.Valid := by decide

/-- One unit of the generic binary32 is `1 / 2^149`, the unit of `Evidentc.Binary32.units`. -/
theorem binary32_unit : binary32.unitNum = 1 ∧ binary32.unitDen = 2 ^ 149 := by decide

/-! ## Decoding -/

theorem fracField_eq (x : BitVec 32) : fracField binary32 x.toNat = Binary32.fracField x := rfl

theorem expField_eq (x : BitVec 32) : expField binary32 x.toNat = Binary32.expField x := rfl

theorem signField_eq (x : BitVec 32) : signField binary32 x.toNat = Binary32.signBit x := by
  have := x.isLt
  show (x.toNat / 2 ^ 23 / 2 ^ 8 % 2 == 1) = decide (2 ^ 31 ≤ x.toNat)
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  omega

/-- A pattern is a zero exactly when it has no units. -/
theorem isZero_eq (x : BitVec 32) : Binary32.isZero x = decide (Binary32.units x = 0) := by
  have := x.isLt
  unfold Binary32.isZero Binary32.units Binary32.expField Binary32.fracField
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  split
  · omega
  · have hpos : 0 < (2 ^ 23 + x.toNat % 2 ^ 23) * 2 ^ (x.toNat / 2 ^ 23 % 2 ^ 8 - 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    omega

/-- **Decoding agrees on every pattern**: a NaN in both models; or an infinity in both, of the
same sign; or finite in both, with the same sign and the same number of units, the generic
value being a value of the format, and zero in both or in neither. -/
theorem dec_cases (x : BitVec 32) :
    (Binary32.isNaN x = true ∧ Binary32.isInf x = false ∧ Binary32.isZero x = false ∧
      dec x = .nan) ∨
    (Binary32.isNaN x = false ∧ Binary32.isInf x = true ∧ Binary32.isZero x = false ∧
      dec x = .inf (Binary32.signBit x)) ∨
    (Binary32.isNaN x = false ∧ Binary32.isInf x = false ∧
      ∃ m e, dec x = .fin (Binary32.signBit x) m e ∧ m * 2 ^ e = Binary32.units x ∧
        Canonical binary32 (.fin (Binary32.signBit x) m e) ∧
        Binary32.isZero x = decide (m = 0)) := by
  have hc := decode_canonical binary32 binary32_valid x.toNat
  have hz := isZero_eq x
  have h255 : 2 ^ binary32.ebits - 1 = 255 := rfl
  have h23 : 2 ^ (binary32.prec - 1) = 2 ^ 23 := rfl
  have hzf : Binary32.expField x = 255 → Binary32.isZero x = false := by
    unfold Binary32.isZero Binary32.expField
    simp only [beq_eq_false_iff_ne, ne_eq]
    omega
  unfold dec decode at *
  simp only [fracField_eq, expField_eq, signField_eq, h255, h23] at hc ⊢
  unfold Binary32.units at hz
  by_cases hE : Binary32.expField x = 255
  · by_cases hT : Binary32.fracField x = 0
    · right; left
      exact ⟨by simp [Binary32.isNaN, hE, hT], by simp [Binary32.isInf, hE, hT], hzf hE,
        by simp [hE, hT]⟩
    · left
      exact ⟨by simp [Binary32.isNaN, hE, hT], by simp [Binary32.isInf, hE, hT], hzf hE,
        by simp [hE, hT]⟩
  · right; right
    by_cases hE0 : Binary32.expField x = 0
    · simp only [hE, hE0, if_true, if_false] at hc hz ⊢
      refine ⟨by simp [Binary32.isNaN, hE0], by simp [Binary32.isInf, hE0], _, _, rfl, ?_, hc,
        hz⟩
      simp [Binary32.units, hE0]
    · simp only [hE, hE0, if_false] at hc hz ⊢
      refine ⟨by simp [Binary32.isNaN, hE], by simp [Binary32.isInf, hE], _, _, rfl, ?_, hc, ?_⟩
      · simp [Binary32.units, hE0]
      · rw [hz]
        have hp : 0 < 2 ^ (Binary32.expField x - 1) := Nat.pow_pos (by decide)
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Nat.mul_eq_zero]
        omega

/-! ## Encoding -/

/-- **Every pattern that is not a NaN is the encoding of its value.** -/
theorem enc_dec (x : BitVec 32) (h : Binary32.isNaN x = false) : enc (dec x) = x := by
  have hne : dec x ≠ .nan := by
    rcases dec_cases x with ⟨h1, -⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, m, e, h2, -⟩
    · rw [h] at h1; exact Bool.noConfusion h1
    · rw [h2]; exact Val.noConfusion
    · rw [h2]; exact Val.noConfusion
  unfold enc dec at *
  rw [encode_decode binary32 (by decide) x.isLt hne, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem enc_nan : enc .nan = Binary32.nan := by decide

theorem enc_inf (s : Bool) : enc (.inf s) = Binary32.inf s := by cases s <;> decide

theorem enc_zero (s : Bool) : enc (.fin s 0 0) = Binary32.zero s := by cases s <;> decide

/-! ## Rounding -/

theorem ulpExp_eq (p q : Nat) : ulpExp binary32 p q = Binary32.log2 (p / q) - 23 := by
  unfold ulpExp
  rw [ilog2_eq, Binary32.log2_eq]
  rfl

/-- The encoding of the generic rounding, as a natural number: the magnitude bits that
`Binary32.roundMag` returns, under the sign bit. -/
theorem encode_round (neg : Bool) (p q : Nat) :
    encode binary32 (round binary32 .nearestEven neg p q) =
      if neg then 2 ^ 31 + Binary32.roundMag p q else Binary32.roundMag p q := by
  obtain ⟨-, -, h3, h4⟩ := roundSig_bounds binary32 (by decide) .nearestEven neg p q
  have hmag : Binary32.roundMag p q =
      min (ulpExp binary32 p q * 2 ^ 23 + roundSig binary32 .nearestEven neg p q)
        Binary32.infMag := by
    unfold Binary32.roundMag roundSig Mode.up
    simp only [ulpExp_eq, decide_eq_true_eq]
  rw [hmag]
  unfold round overflow
  simp only []
  have h24 : 2 ^ binary32.prec = 2 ^ 24 := rfl
  have h23 : 2 ^ (binary32.prec - 1) = 2 ^ 23 := rfl
  have hsp : binary32.span = 253 := by decide
  rw [h24] at h3
  rw [h23] at h4
  rw [h24, h23, hsp]
  generalize roundSig binary32 .nearestEven neg p q = m at *
  generalize ulpExp binary32 p q = s at *
  have h4' : s = 0 ∨ 2 ^ 23 ≤ m := by
    by_cases hs : s = 0
    · exact Or.inl hs
    · exact Or.inr (h4 (by omega))
  have e1 : ∀ (b : Bool) (E T : Nat), pack binary32 b E T = T + 2 ^ 23 * (E + 2 ^ 8 * b.toNat) :=
    fun _ _ _ => rfl
  have e255 : 2 ^ binary32.ebits - 1 = 255 := rfl
  unfold Binary32.infMag
  by_cases hm : m = 2 ^ 24
  · rw [if_pos hm, if_pos hm]
    by_cases ho : 253 < s + 1
    · rw [if_pos ho]
      simp only [Mode.overflowInf, if_true, encode, e1, e255]
      cases neg <;> simp <;> omega
    · rw [if_neg ho]
      simp only [encode, e1, h23]
      cases neg <;> simp <;> omega
  · rw [if_neg hm, if_neg hm]
    by_cases ho : 253 < s
    · rw [if_pos ho]
      simp only [Mode.overflowInf, if_true, encode, e1, e255]
      cases neg <;> simp <;> omega
    · rw [if_neg ho]
      simp only [encode, e1, h23]
      by_cases hsub : m < 2 ^ 23
      · rw [if_pos hsub]
        cases neg <;> simp <;> omega
      · rw [if_neg hsub]
        cases neg <;> simp <;> omega

/-- **Rounding agrees for every rational**: the encoding of the generic round to nearest, ties
to even, of `±p / q` units is `Evidentc.Binary32.ofRat neg p q`, for every sign, `p` and
`q`. -/
theorem ofRat_agrees (neg : Bool) (p q : Nat) :
    enc (round binary32 .nearestEven neg p q) = Binary32.ofRat neg p q := by
  unfold enc Binary32.ofRat Binary32.signed
  rw [encode_round]

/-! ## Operations -/

theorem signedUnits_eq (x : BitVec 32) {m e : Nat} (h : m * 2 ^ e = Binary32.units x) :
    signedUnits (Binary32.signBit x) (m * 2 ^ e) = Binary32.signedUnits x := by
  unfold signedUnits Binary32.signedUnits
  rw [h]

/-- **Addition agrees on every pair of patterns.** -/
theorem add_agrees (x y : BitVec 32) :
    enc (add binary32 .nearestEven (dec x) (dec y)) = Binary32.add x y := by
  unfold Binary32.add Binary32.addWith
  rcases dec_cases x with ⟨hxn, hxi, -, hx⟩ | ⟨hxn, hxi, -, hx⟩ |
      ⟨hxn, hxi, mx, ex, hx, hux, -, -⟩ <;>
    rcases dec_cases y with ⟨hyn, hyi, -, hy⟩ | ⟨hyn, hyi, -, hy⟩ |
      ⟨hyn, hyi, my, ey, hy, huy, -, -⟩ <;>
    simp only [hxn, hyn, hxi, hyi, Bool.or_true, Bool.true_or, Bool.or_false, if_true,
      Bool.false_eq_true, if_false, Bool.true_and] <;>
    rw [hx, hy] <;> simp only [add] <;> try exact enc_nan
  · have ex := hx ▸ enc_dec x hxn
    by_cases hs : Binary32.signBit x = Binary32.signBit y
    · simp [hs] at ex ⊢; exact ex
    · simp [hs]; exact enc_nan
  · exact hx ▸ enc_dec x hxn
  · exact hy ▸ enc_dec y hyn
  · rw [signedUnits_eq x hux, signedUnits_eq y huy]
    unfold Binary32.roundSum
    split
    · rw [enc_zero]
      congr 1
      cases Binary32.signBit x <;> cases Binary32.signBit y <;> rfl
    · exact ofRat_agrees _ _ _

/-- **Multiplication agrees on every pair of patterns.** -/
theorem mul_agrees (x y : BitVec 32) :
    enc (mul binary32 .nearestEven (dec x) (dec y)) = Binary32.mul x y := by
  unfold Binary32.mul Binary32.mulWith
  rcases dec_cases x with ⟨hxn, hxi, hxz, hx⟩ | ⟨hxn, hxi, hxz, hx⟩ |
      ⟨hxn, hxi, mx, ex, hx, hux, -, hxz⟩ <;>
    rcases dec_cases y with ⟨hyn, hyi, hyz, hy⟩ | ⟨hyn, hyi, hyz, hy⟩ |
      ⟨hyn, hyi, my, ey, hy, huy, -, hyz⟩ <;>
    simp only [hxn, hyn, hxi, hyi, hxz, hyz, Bool.or_true, Bool.true_or, Bool.or_false,
      if_true, Bool.false_eq_true, if_false] <;>
    rw [hx, hy] <;> simp only [mul] <;> try exact enc_nan
  · exact enc_inf _
  · by_cases h : my = 0
    · simp [h]; exact enc_nan
    · simp [h]; exact enc_inf _
  · by_cases h : mx = 0
    · simp [h]; exact enc_nan
    · simp [h]; exact enc_inf _
  · rw [hux, huy, binary32_unit.1, binary32_unit.2, Nat.mul_one]
    exact ofRat_agrees _ _ _

/-- **Division agrees on every pair of patterns.** -/
theorem div_agrees (x y : BitVec 32) :
    enc (div binary32 .nearestEven (dec x) (dec y)) = Binary32.div x y := by
  unfold Binary32.div Binary32.divWith
  rcases dec_cases x with ⟨hxn, hxi, hxz, hx⟩ | ⟨hxn, hxi, hxz, hx⟩ |
      ⟨hxn, hxi, mx, ex, hx, hux, -, hxz⟩ <;>
    rcases dec_cases y with ⟨hyn, hyi, hyz, hy⟩ | ⟨hyn, hyi, hyz, hy⟩ |
      ⟨hyn, hyi, my, ey, hy, huy, -, hyz⟩ <;>
    simp only [hxn, hyn, hxi, hyi, hxz, hyz, Bool.or_true, Bool.true_or, Bool.or_false,
      if_true, Bool.false_eq_true, if_false] <;>
    rw [hx, hy] <;> simp only [div] <;> try exact enc_nan
  · exact enc_inf _
  · exact enc_zero _
  · by_cases h : my = 0
    · by_cases h' : mx = 0
      · simp [h, h']; exact enc_nan
      · simp [h, h']; exact enc_inf _
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      rw [hux, huy, binary32_unit.1, binary32_unit.2, Nat.mul_one]
      exact ofRat_agrees _ _ _

/-! ## Negation and subtraction -/

/-- Flipping the sign bit adds `2^31` modulo `2^32`. The proof follows
`Binary32Real.neg_toNat` of `experiments/binary32-real`, which needs mathlib and is not
imported here. -/
theorem neg_toNat (x : BitVec 32) : (Binary32.neg x).toNat = (x.toNat + 2 ^ 31) % 2 ^ 32 := by
  unfold Binary32.neg
  rw [BitVec.toNat_xor]
  have hx := x.isLt
  obtain ⟨b, a, ha, hb, hxe⟩ : ∃ b a, a < 2 ^ 31 ∧ b < 2 ∧ x.toNat = 2 ^ 31 * b + a :=
    ⟨x.toNat / 2 ^ 31, x.toNat % 2 ^ 31, Nat.mod_lt _ (by decide), by omega, by omega⟩
  have hr : (x.toNat + 2 ^ 31) % 2 ^ 32 = 2 ^ 31 * (1 - b) + a := by omega
  rw [hr, hxe]
  apply Nat.eq_of_testBit_eq
  intro i
  have hc : BitVec.toNat (2147483648 : BitVec 32) = 2 ^ 31 := by decide
  rw [hc, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow]
  split
  · have : ¬ 31 = i := by omega
    simp [this]
  · rcases Nat.lt_or_ge 31 i with h | h
    · have : i - 31 ≠ 0 := by omega
      have h31 : ¬ 31 = i := by omega
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
        simp [Nat.testBit, this, h31, Nat.shiftRight_eq_div_pow] <;>
        rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow this)] <;> decide
    · have : i = 31 := by omega
      subst this
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp

/-- **Negation agrees on every pattern**: flipping the sign bit is the negation of the
value. -/
theorem dec_neg (y : BitVec 32) : dec (Binary32.neg y) = (dec y).neg := by
  have hy := y.isLt
  have hn := neg_toNat y
  have hf : fracField binary32 (Binary32.neg y).toNat = fracField binary32 y.toNat := by
    show _ % 2 ^ 23 = _ % 2 ^ 23
    omega
  have he : expField binary32 (Binary32.neg y).toNat = expField binary32 y.toNat := by
    show _ / 2 ^ 23 % 2 ^ 8 = _ / 2 ^ 23 % 2 ^ 8
    omega
  have hs : signField binary32 (Binary32.neg y).toNat = !signField binary32 y.toNat := by
    show (_ / 2 ^ 23 / 2 ^ 8 % 2 == 1) = !(_ / 2 ^ 23 / 2 ^ 8 % 2 == 1)
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    omega
  unfold dec decode
  simp only [hf, he, hs]
  split
  · split <;> rfl
  · split <;> rfl

/-- **Subtraction agrees on every pair of patterns.** -/
theorem sub_agrees (x y : BitVec 32) :
    enc (sub binary32 .nearestEven (dec x) (dec y)) = Binary32.sub x y := by
  unfold sub
  rw [← dec_neg]
  exact add_agrees x (Binary32.neg y)

end BinaryFormat
