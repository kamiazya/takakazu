import LeanNativeFrontend.M3.R2

/-!
# M3: the realization of `sum4` on `Int` in two 32-bit words (R3), and the choice by domain

- **R3** represents an integer by two words, `hi` (signed) and `lo` (unsigned), with the value
  `hi.toInt * 2^32 + lo.toNat` (`W2.val`), a 64-bit two's complement value. Addition is
  word addition with a carry, found by the unsigned comparison `lo.ult x.lo` (`W2.add`).
  Its stated domain is `Dom 64`: the inputs and every intermediate value fit in signed 64 bits.
  Outside it, `r3` refuses (`none`).
- R3 stops at a Lean function: `Ir.Program` returns one word, so its lowering is not attempted.

**The choice is a requirement.** For the requirement `Dom 32` both realizations qualify
(`r2_meets`, `r3_meets_dom32`); for `Dom 64` R3 qualifies (`r3_meets`) and R2 does not
(`r2_not_meets_dom64`). `Dom 64` holds for any four inputs that fit in 32 bits
(`dom64_of_inputs`). Nothing here inspects the model to choose.

Lean core lemmas used: `BitVec.ofInt_add`, `BitVec.ofInt_toInt`, `BitVec.toInt_ofInt_eq_self`,
`BitVec.toNat_add`, `BitVec.toNat_ofInt`, `BitVec.ult_eq_decide`, `BitVec.isLt`.
-/

namespace LeanNativeFrontend.M3

open LeanNativeFrontend.Models

/-- Two 32-bit words. -/
structure W2 where
  hi : BitVec 32
  lo : BitVec 32

/-- The integer that two words stand for. -/
def W2.val (x : W2) : Int := x.hi.toInt * 2 ^ 32 + x.lo.toNat

/-- The encoding of an integer as two words (modulo `2^64`). -/
def W2.ofInt (x : Int) : W2 := ⟨BitVec.ofInt 32 (x / 2 ^ 32), BitVec.ofInt 32 x⟩

/-- Addition with carry: the low words wrap, and a carry is added to the high words when the
low sum is below an operand. -/
def W2.add (x y : W2) : W2 :=
  let lo := x.lo + y.lo
  ⟨x.hi + y.hi + (if lo.ult x.lo then 1 else 0), lo⟩

/-- R3 on words: the additions of `sum4`, in its order. -/
def r3Word (a b c d : W2) : W2 := ((a.add b).add c).add d

/-- R3 on integers: refuses (`none`) outside `Dom 64`. -/
def r3 (a b c d : Int) : Option Int :=
  if Dom 64 a b c d then some (r3Word (.ofInt a) (.ofInt b) (.ofInt c) (.ofInt d)).val else none

/-- An input that fits in 64 bits is represented faithfully. -/
theorem W2.val_ofInt {x : Int} (h : Fits 64 x) : (W2.ofInt x).val = x := by
  have hhi : (BitVec.ofInt 32 (x / 2 ^ 32)).toInt = x / 2 ^ 32 :=
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have hlo : ((BitVec.ofInt 32 x).toNat : Int) = x % 2 ^ 32 := by
    simp [BitVec.toNat_ofInt]; omega
  simp only [W2.val, W2.ofInt, hhi, hlo]
  omega

/-- The high words with the carry, read as integers, when their sum fits. -/
theorem toInt_add3 (p q c : BitVec 32) (h : Fits 32 (p.toInt + q.toInt + c.toInt)) :
    (p + q + c).toInt = p.toInt + q.toInt + c.toInt := by
  have e : p + q + c = BitVec.ofInt 32 (p.toInt + q.toInt + c.toInt) := by simp [BitVec.ofInt_add]
  rw [e]
  exact BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

/-- Addition with carry is integer addition when the sum fits in 64 bits. -/
theorem W2.val_add (x y : W2) (h : Fits 64 (x.val + y.val)) : (x.add y).val = x.val + y.val := by
  have hxl := x.lo.isLt
  have hyl := y.lo.isLt
  have hlo : (x.lo + y.lo).toNat = (x.lo.toNat + y.lo.toNat) % 2 ^ 32 := BitVec.toNat_add ..
  simp only [W2.val, Fits] at *
  simp only [W2.add, BitVec.ult_eq_decide, hlo]
  by_cases hc : (x.lo.toNat + y.lo.toNat) % 2 ^ 32 < x.lo.toNat
  · simp only [hc, decide_true, ↓reduceIte]
    have h1 : (1 : BitVec 32).toInt = 1 := by decide
    rw [toInt_add3 _ _ _ (by omega), h1]
    omega
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h0 : (0 : BitVec 32).toInt = 0 := by decide
    rw [toInt_add3 _ _ _ (by omega), h0]
    omega

/-- **R3 agrees with R1 on its stated domain.** -/
theorem r3_agrees {a b c d : Int} (h : Dom 64 a b c d) : r3 a b c d = some (sum4 a b c d) := by
  obtain ⟨ha, hb, hc, hd, hab, habc, habcd⟩ := h
  have e1 : ((W2.ofInt a).add (.ofInt b)).val = a + b := by
    rw [W2.val_add, W2.val_ofInt ha, W2.val_ofInt hb] <;> rwa [W2.val_ofInt ha, W2.val_ofInt hb]
  have e2 : (((W2.ofInt a).add (.ofInt b)).add (.ofInt c)).val = a + b + c := by
    rw [W2.val_add, e1, W2.val_ofInt hc] <;> rwa [e1, W2.val_ofInt hc]
  have e3 : (r3Word (.ofInt a) (.ofInt b) (.ofInt c) (.ofInt d)).val = a + b + c + d := by
    rw [r3Word, W2.val_add, e2, W2.val_ofInt hd] <;> rwa [e2, W2.val_ofInt hd]
  rw [r3, ite_eq_left_of_eq_true _ _ (eq_true ⟨ha, hb, hc, hd, hab, habc, habcd⟩), e3]
  rfl

/-- R3 refuses outside its stated domain. -/
theorem r3_refuses {a b c d : Int} (h : ¬ Dom 64 a b c d) : r3 a b c d = none := by
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-! ## The choice between R2 and R3, as a requirement -/

theorem r3_meets : Meets (Dom 64) r3 := fun _ _ _ _ => r3_agrees

/-- `Dom 64` contains `Dom 32`. -/
theorem dom64_of_dom32 {a b c d : Int} (h : Dom 32 a b c d) : Dom 64 a b c d := by
  simp only [Dom, Fits] at *
  omega

theorem r3_meets_dom32 : Meets (Dom 32) r3 := fun _ _ _ _ h => r3_agrees (dom64_of_dom32 h)

/-- Any four inputs that fit in 32 bits are in `Dom 64`. -/
theorem dom64_of_inputs {a b c d : Int} (ha : Fits 32 a) (hb : Fits 32 b) (hc : Fits 32 c)
    (hd : Fits 32 d) : Dom 64 a b c d := by
  simp only [Dom, Fits] at *
  omega

/-- R2 does not meet the requirement `Dom 64`: it refuses `2^31 - 1 + 1 + 0 + 0`. -/
theorem r2_not_meets_dom64 : ¬ Meets (Dom 64) r2 := fun h => by
  have := h (2 ^ 31 - 1) 1 0 0 (by decide)
  rw [r2_refuses (by decide)] at this
  exact absurd this (by simp)

/-! ## Pins of the statements -/

/--
info: LeanNativeFrontend.M3.r3_agrees {a b c d : Int} (h : Dom 64 a b c d) : r3 a b c d = some (sum4 a b c d)
-/
#guard_msgs in
#check r3_agrees

/-- info: LeanNativeFrontend.M3.r2_not_meets_dom64 : ¬Meets (Dom 64) r2 -/
#guard_msgs in
#check r2_not_meets_dom64

end LeanNativeFrontend.M3
