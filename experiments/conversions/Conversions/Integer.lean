import Conversions.Kinds
import OverflowPolicy.Policy

/-!
# Integer conversions: widening and narrowing

Unsigned integers of `n` bits are `BitVec n` read by `BitVec.toNat`, signed ones `BitVec n` read
by `BitVec.toInt` (two's complement), as in `experiments/overflow-policy`.

**Widening** is exact (`IsExact`): zero extension (`BitVec.setWidth`) keeps the value of an
unsigned integer (`zeroExtend_exact`: `u8`, `u16` to `u32`), and sign extension
(`BitVec.signExtend`) keeps the value of a signed one (`signExtend_exact`: `i8`, `i16` to `i32`;
Lean core's `BitVec.toInt_signExtend_of_le`). Zero extension of a signed integer is not a
widening (`Conversions.zeroExtend_i16_wrong` in `Conversions.Examples`).

**Narrowing** from `n` to `k < n` bits has three policies, defined on the exact value in `ℕ` or
`ℤ` as `experiments/overflow-policy` defines them for the 32-bit sum (and equal to them at
`k = 32`: `uNarrow_policies_32`, `sNarrow_policies_32`):

* wrapping: the value modulo `2^k` (`Int.bmod` for signed), which is keeping the low `k` bits
  (`BitVec.setWidth k`; Rust's `as`, and `x & 0xFFFF` in WGSL, which has no 16-bit integers);
* saturating: the value clamped to the range of the target;
* checked: the value where it is in the range of the target, `none` elsewhere (`IsChecked`: Rust's
  `u16::try_from`).

The three agree with the value wherever it is in the range (`uNarrow_agree`, `sNarrow_agree`)
and differ only outside it.
-/

namespace Conversions

open OverflowPolicy

/-! ## Policies on exact values -/

/-- Unsigned narrowing to `k` bits, wrapping: the value modulo `2^k`. -/
def uWrapping (k a : Nat) : Nat := a % 2 ^ k

/-- Unsigned narrowing to `k` bits, saturating: the value clamped to `[0, 2^k - 1]`. -/
def uSaturating (k a : Nat) : Nat := Nat.min a (2 ^ k - 1)

/-- Unsigned narrowing to `k` bits, checked: `none` from `2^k` up. -/
def uChecked (k a : Nat) : Option Nat := if a < 2 ^ k then some a else none

/-- The range of a signed integer of `k` bits, `[-2^(k-1), 2^(k-1) - 1]`. -/
def SInRange (k : Nat) (a : Int) : Prop := -2 ^ (k - 1) ≤ a ∧ a ≤ 2 ^ (k - 1) - 1

instance (k : Nat) (a : Int) : Decidable (SInRange k a) := inferInstanceAs (Decidable (_ ∧ _))

/-- Signed narrowing to `k` bits, wrapping: the value reduced into `[-2^(k-1), 2^(k-1))` modulo
`2^k`. -/
def sWrapping (k : Nat) (a : Int) : Int := Int.bmod a (2 ^ k)

/-- Signed narrowing to `k` bits, saturating: the value clamped to the range. -/
def sSaturating (k : Nat) (a : Int) : Int := Max.max (-2 ^ (k - 1)) (Min.min a (2 ^ (k - 1) - 1))

/-- Signed narrowing to `k` bits, checked: `none` outside the range. -/
def sChecked (k : Nat) (a : Int) : Option Int := if SInRange k a then some a else none

/-- At 32 bits, the unsigned policies are those of `experiments/overflow-policy` applied to a
sum. -/
theorem uNarrow_policies_32 (a b : Nat) :
    uWrapping 32 (a + b) = U32.wrappingAdd a b ∧ uSaturating 32 (a + b) = U32.saturatingAdd a b ∧
      uChecked 32 (a + b) = U32.checkedAdd a b :=
  ⟨rfl, rfl, rfl⟩

/-- At 32 bits, the signed policies are those of `experiments/overflow-policy` applied to a sum. -/
theorem sNarrow_policies_32 (a b : Int) :
    sWrapping 32 (a + b) = I32.wrappingAdd a b ∧ sSaturating 32 (a + b) = I32.saturatingAdd a b ∧
      sChecked 32 (a + b) = I32.checkedAdd a b := by
  refine ⟨rfl, rfl, ?_⟩
  -- The two `if`s test `SInRange 32 (a + b)` and `I32.InRange (a + b)`, equal by unfolding,
  -- under different `Decidable` instances, which `split` does not handle. Each `if` is reduced
  -- by `if_pos`/`if_neg` (which take any instance) on its own condition.
  unfold sChecked I32.checkedAdd
  by_cases hc : SInRange 32 (a + b)
  · rw [if_pos hc, if_pos (show I32.InRange (a + b) from hc)]
  · rw [if_neg hc, if_neg (show ¬I32.InRange (a + b) from hc)]

/-- Where the value is in the range, the unsigned policies all give it. -/
theorem uNarrow_agree {k a : Nat} (h : a < 2 ^ k) :
    uWrapping k a = a ∧ uSaturating k a = a ∧ uChecked k a = some a := by
  refine ⟨Nat.mod_eq_of_lt h, ?_, if_pos h⟩
  simp only [uSaturating, Nat.min_def]
  rw [if_pos (by omega)]

/-- Where the value is in the range, the signed policies all give it. -/
theorem sNarrow_agree {k : Nat} {a : Int} (hk : 0 < k) (h : SInRange k a) :
    sWrapping k a = a ∧ sSaturating k a = a ∧ sChecked k a = some a := by
  have hp : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← Int.pow_succ', Nat.sub_add_cancel hk]
  simp only [SInRange] at h
  refine ⟨?_, ?_, if_pos (by simp only [SInRange]; exact h)⟩
  · have hcast : ((2 ^ k : Nat) : Int) = 2 * 2 ^ (k - 1) := by rw [Int.natCast_pow]; exact hp
    simp only [sWrapping]
    apply Int.bmod_eq_of_le <;> rw [hcast] <;> omega
  · simp only [sSaturating]
    omega

/-! ## Widening -/

/-- **Zero extension is exact** on unsigned integers: from `m` to `n ≥ m` bits, the value is
kept. -/
theorem zeroExtend_exact {m n : Nat} (h : m ≤ n) :
    IsExact (fun w : BitVec m => w.toNat) (fun w : BitVec n => w.toNat) (BitVec.setWidth n) := by
  intro w
  show (BitVec.setWidth n w).toNat = w.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) h))

/-- **Sign extension is exact** on signed integers: from `m` to `n ≥ m` bits, the value is kept
(Lean core: `BitVec.toInt_signExtend_of_le`). -/
theorem signExtend_exact {m n : Nat} (h : m ≤ n) :
    IsExact (fun w : BitVec m => w.toInt) (fun w : BitVec n => w.toInt) (BitVec.signExtend n) :=
  fun _ => BitVec.toInt_signExtend_of_le h

/-- `u8` and `u16` to `u32`, and `i8` and `i16` to `i32`. -/
theorem widening_exact :
    IsExact (fun w : BitVec 8 => w.toNat) (fun w : BitVec 32 => w.toNat) (BitVec.setWidth 32) ∧
    IsExact (fun w : BitVec 16 => w.toNat) (fun w : BitVec 32 => w.toNat) (BitVec.setWidth 32) ∧
    IsExact (fun w : BitVec 8 => w.toInt) (fun w : BitVec 32 => w.toInt) (BitVec.signExtend 32) ∧
    IsExact (fun w : BitVec 16 => w.toInt) (fun w : BitVec 32 => w.toInt) (BitVec.signExtend 32) :=
  ⟨zeroExtend_exact (by decide), zeroExtend_exact (by decide), signExtend_exact (by decide),
    signExtend_exact (by decide)⟩

/-! ## Unsigned narrowing on words -/

/-- Unsigned narrowing to `k` bits, wrapping: the low `k` bits (Rust's `as`). -/
def uNarrowWrapping {n : Nat} (k : Nat) (w : BitVec n) : BitVec k := w.setWidth k

/-- Unsigned narrowing to `k` bits, saturating. -/
def uNarrowSaturating {n : Nat} (k : Nat) (w : BitVec n) : BitVec k :=
  BitVec.ofNat k (uSaturating k w.toNat)

/-- Unsigned narrowing to `k` bits, checked (Rust's `try_from`). -/
def uNarrowChecked {n : Nat} (k : Nat) (w : BitVec n) : Option (BitVec k) :=
  if w.toNat < 2 ^ k then some (w.setWidth k) else none

theorem uNarrowWrapping_toNat {n : Nat} (k : Nat) (w : BitVec n) :
    (uNarrowWrapping k w).toNat = uWrapping k w.toNat :=
  BitVec.toNat_setWidth k w

theorem uNarrowSaturating_toNat {n : Nat} (k : Nat) (w : BitVec n) :
    (uNarrowSaturating k w).toNat = uSaturating k w.toNat := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  rw [uNarrowSaturating, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  simp only [uSaturating, Nat.min_def]
  split <;> omega

/-- **Unsigned checked narrowing** is the checked form of `setWidth k` on the words below `2^k`,
and there `setWidth k` keeps the value; it is `none` exactly from `2^k` up. -/
theorem uNarrowChecked_spec {n : Nat} (k : Nat) :
    IsChecked (fun w : BitVec n => w.toNat < 2 ^ k) (BitVec.setWidth k) (uNarrowChecked k) ∧
      ∀ w : BitVec n, w.toNat < 2 ^ k → (w.setWidth k).toNat = w.toNat ∧
        (uNarrowChecked k w).map BitVec.toNat = uChecked k w.toNat := by
  refine ⟨fun w => ⟨fun h => if_pos h, fun h => if_neg h⟩, fun w h => ⟨?_, ?_⟩⟩
  · rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt h
  · rw [uNarrowChecked, if_pos h, uChecked, if_pos h, Option.map_some, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt h]

/-- The checked narrowing on words is the checked policy on values. -/
theorem uNarrowChecked_toNat {n : Nat} (k : Nat) (w : BitVec n) :
    (uNarrowChecked k w).map BitVec.toNat = uChecked k w.toNat := by
  by_cases h : w.toNat < 2 ^ k
  · exact ((uNarrowChecked_spec k).2 w h).2
  · rw [uNarrowChecked, if_neg h, uChecked, if_neg h]; rfl

/-! ## Signed narrowing on words: `i32` to `i16` -/

/-- `i32` to `i16`, wrapping: the low 16 bits (Rust's `as`). -/
def i32ToI16Wrapping (w : BitVec 32) : BitVec 16 := w.setWidth 16

/-- `i32` to `i16`, saturating. -/
def i32ToI16Saturating (w : BitVec 32) : BitVec 16 := BitVec.ofInt 16 (sSaturating 16 w.toInt)

/-- `i32` to `i16`, checked (Rust's `i16::try_from`). -/
def i32ToI16Checked (w : BitVec 32) : Option (BitVec 16) :=
  if SInRange 16 w.toInt then some (w.setWidth 16) else none

/-- Keeping the low 16 bits of an `i32` is the wrapping policy on its value. -/
theorem i32ToI16Wrapping_toInt (w : BitVec 32) :
    (i32ToI16Wrapping w).toInt = sWrapping 16 w.toInt := by
  have hlt := w.isLt
  rw [i32ToI16Wrapping, BitVec.toInt_setWidth, sWrapping, Int.bmod_def, Int.bmod_def,
    BitVec.toInt_eq_toNat_cond]
  split <;> split <;> (try split) <;> omega

theorem i32ToI16Saturating_toInt (w : BitVec 32) :
    (i32ToI16Saturating w).toInt = sSaturating 16 w.toInt := by
  rw [i32ToI16Saturating, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> simp only [sSaturating] <;> omega

/-- **Signed checked narrowing** is the checked form of `setWidth 16` on the `i32` values in the
range of `i16`, and there `setWidth 16` keeps the value; it is `none` exactly outside that
range. -/
theorem i32ToI16Checked_spec :
    IsChecked (fun w : BitVec 32 => SInRange 16 w.toInt) (BitVec.setWidth 16) i32ToI16Checked ∧
      ∀ w : BitVec 32, SInRange 16 w.toInt → (w.setWidth 16).toInt = w.toInt ∧
        (i32ToI16Checked w).map BitVec.toInt = sChecked 16 w.toInt := by
  refine ⟨fun w => ⟨fun h => if_pos h, fun h => if_neg h⟩, fun w h => ?_⟩
  have hw : (w.setWidth 16).toInt = w.toInt := by
    rw [← i32ToI16Wrapping, i32ToI16Wrapping_toInt]
    exact (sNarrow_agree (by decide) h).1
  refine ⟨hw, ?_⟩
  rw [i32ToI16Checked, if_pos h, sChecked, if_pos h, Option.map_some, hw]

end Conversions
