import Evidentc.Target.Binary32

/-!
# Encodings: the repository's bit patterns read into core's `Float32.Model`

`toModel` reads a pattern of `Evidentc.Binary32` (a `BitVec 32`) into Lean core's
`Float32.Model` (v4.36.0, `Init/Data/Float/Model/Float32.lean`) with core's `Float32.Model.ofBits`,
and `bits` reads the bits back. `unpack_of_isNaN`, `unpack_of_isInf`, `unpack_of_isZero` and
`unpack_of_finite` give core's unpacked form (`UnpackedFloat`) of every pattern in the
repository's terms (`isNaN`, `signBit`, the mantissa `mant` with the implicit bit and the
exponent `expo`, so that `units x = mant x · 2^(expo x + 149)`), and `bits_toModel` proves that
the round trip keeps every pattern except a NaN, which becomes `0x7FC00000`: core's canonical NaN,
which is also the repository's `nan`.
-/

namespace Float32ModelBridge

open Evidentc Evidentc.Binary32
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)

/-- A bit pattern of the repository's model read as Lean core's `Float32.Model`. -/
def toModel (x : BitVec 32) : Float32.Model := Float32.Model.ofBits (UInt32.ofBitVec x)

/-- The bit pattern of a `Float32.Model`. -/
def bits (m : Float32.Model) : BitVec 32 := m.toBits.toBitVec

/-- The sign of core's unpacked form for the repository's sign bit. -/
def sgn (b : Bool) : Sign := if b then .negative else .positive

/-- The bits of core's `pack` of an unpacked float. -/
theorem bits_pack (u : UnpackedFloat) :
    bits (Float32.Model.pack u) = UnpackedFloat.pack Format.binary32 u := rfl

theorem toNat_packComponents (s : Sign) (e : BitVec 8) (m : BitVec 23) :
    (UnpackedFloat.packComponents Format.binary32 s e m).toNat =
      s.toBitVec.toNat * 2 ^ 31 + e.toNat * 2 ^ 23 + m.toNat := by
  simp only [UnpackedFloat.packComponents, BitVec.toNat_append_eq_mul_add]
  omega

theorem toNat_sgn (b : Bool) : (sgn b).toBitVec.toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem signed_toNat (neg : Bool) (mag : Nat) (h : mag < 2 ^ 31) :
    (signed neg mag).toNat = (if neg then 1 else 0) * 2 ^ 31 + mag := by
  cases neg <;> simp [signed] <;> omega

theorem bits_pack_nan : UnpackedFloat.pack Format.binary32 .notANumber = nan := rfl

theorem bits_pack_inf (b : Bool) :
    UnpackedFloat.pack Format.binary32 (.infinity (sgn b)) = inf b := by
  cases b <;> rfl

theorem bits_pack_zero (b : Bool) :
    UnpackedFloat.pack Format.binary32 (.zero (sgn b)) = zero b := by
  cases b <;> rfl

theorem sgn_signBit_toBitVec (x : BitVec 32) :
    Sign.ofBitVec (UnpackedFloat.unpackSign (spec := Format.binary32) x) = sgn (signBit x) := by
  have hx := x.isLt
  unfold Sign.ofBitVec sgn signBit
  by_cases h : 2 ^ 31 ≤ x.toNat
  · have : UnpackedFloat.unpackSign (spec := Format.binary32) x ≠ 0#1 := by
      intro h0
      have := congrArg BitVec.toNat h0
      simp [UnpackedFloat.unpackSign] at this
      omega
    simp [this, h]
  · have : UnpackedFloat.unpackSign (spec := Format.binary32) x = 0#1 := by
      apply BitVec.eq_of_toNat_eq
      simp [UnpackedFloat.unpackSign]
      omega
    simp [this, h]


theorem unpackExponent_toNat (x : BitVec 32) :
    (UnpackedFloat.unpackExponent (spec := Format.binary32) x).toNat = expField x := by
  simp [UnpackedFloat.unpackExponent, expField, Nat.shiftRight_eq_div_pow]

theorem unpackMantissa_toNat (x : BitVec 32) :
    (UnpackedFloat.unpackMantissa (spec := Format.binary32) x).toNat = fracField x := by
  simp [UnpackedFloat.unpackMantissa, fracField]

theorem unpackExponent_eq_allOnes (x : BitVec 32) :
    UnpackedFloat.unpackExponent (spec := Format.binary32) x = -1#_ ↔ expField x = 255 := by
  rw [← unpackExponent_toNat, ← BitVec.toNat_inj]; simp

theorem unpackExponent_eq_zero (x : BitVec 32) :
    UnpackedFloat.unpackExponent (spec := Format.binary32) x = 0#_ ↔ expField x = 0 := by
  rw [← unpackExponent_toNat, ← BitVec.toNat_inj]; simp

theorem unpackMantissa_eq_zero (x : BitVec 32) :
    UnpackedFloat.unpackMantissa (spec := Format.binary32) x = 0#_ ↔ fracField x = 0 := by
  rw [← unpackMantissa_toNat, ← BitVec.toNat_inj]; simp

/-- The unpacked form of a NaN pattern, whatever its sign and payload. -/
theorem unpack_of_isNaN {x : BitVec 32} (h : isNaN x = true) :
    UnpackedFloat.unpack Format.binary32 x = .notANumber := by
  simp only [isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  have h1 := (unpackExponent_eq_allOnes x).2 h.1
  have h2 : ¬ UnpackedFloat.unpackMantissa (spec := Format.binary32) x = 0#_ :=
    fun h' => h.2 ((unpackMantissa_eq_zero x).1 h')
  simp only [UnpackedFloat.unpack, h1, h2, ite_true, ite_false]

theorem unpack_of_isInf {x : BitVec 32} (h : isInf x = true) :
    UnpackedFloat.unpack Format.binary32 x = .infinity (sgn (signBit x)) := by
  simp only [isInf, Bool.and_eq_true, beq_iff_eq] at h
  have h1 := (unpackExponent_eq_allOnes x).2 h.1
  have h2 := (unpackMantissa_eq_zero x).2 h.2
  simp only [UnpackedFloat.unpack, h1, h2, ite_true, sgn_signBit_toBitVec]

theorem isZero_iff (x : BitVec 32) : isZero x = true ↔ expField x = 0 ∧ fracField x = 0 := by
  simp only [isZero, expField, fracField, beq_iff_eq]
  have := x.isLt
  omega

theorem unpack_of_isZero {x : BitVec 32} (h : isZero x = true) :
    UnpackedFloat.unpack Format.binary32 x = .zero (sgn (signBit x)) := by
  obtain ⟨he, hf⟩ := (isZero_iff x).1 h
  have h0 : ¬ UnpackedFloat.unpackExponent (spec := Format.binary32) x = -1#_ := by
    rw [unpackExponent_eq_allOnes]; omega
  have h1 := (unpackExponent_eq_zero x).2 he
  have h2 := (unpackMantissa_eq_zero x).2 hf
  have h3 : ¬ (0#8 : BitVec 8) = -1#8 := by decide
  simp only [UnpackedFloat.unpack, h1, h2, ite_true, h3, ite_false, dite_true, sgn_signBit_toBitVec]

/-- The unpacked mantissa of a finite nonzero pattern: the trailing significand of a subnormal,
with the implicit bit of a normal value. -/
def mant (x : BitVec 32) : Nat := if expField x = 0 then fracField x else 2 ^ 23 + fracField x

/-- The unpacked exponent of a finite nonzero pattern. -/
def expo (x : BitVec 32) : Int := if expField x = 0 then -149 else (expField x : Int) - 150

theorem expField_lt (x : BitVec 32) : expField x < 256 := Nat.mod_lt _ (by decide)
theorem fracField_lt (x : BitVec 32) : fracField x < 2 ^ 23 := Nat.mod_lt _ (by decide)

theorem mant_pos {x : BitVec 32} (h : isZero x = false) : 0 < mant x := by
  have : ¬ (expField x = 0 ∧ fracField x = 0) := fun h' => by simp [(isZero_iff x).2 h'] at h
  unfold mant; split <;> omega

/-- The unpacked form of a finite nonzero pattern. -/
theorem unpack_of_finite {x : BitVec 32} (hf : isFinite x = true) (hz : isZero x = false) :
    UnpackedFloat.unpack Format.binary32 x = .finite (sgn (signBit x)) (mant x) (expo x) (mant_pos hz) := by
  have h255 : expField x ≠ 255 := by simpa [isFinite] using hf
  have h0 : ¬ UnpackedFloat.unpackExponent (spec := Format.binary32) x = -1#_ := by
    rw [unpackExponent_eq_allOnes]; exact h255
  have hz' : ¬ (expField x = 0 ∧ fracField x = 0) := fun h' => by simp [(isZero_iff x).2 h'] at hz
  simp only [UnpackedFloat.unpack, h0, ite_false, sgn_signBit_toBitVec]
  by_cases he : expField x = 0
  · have h1 := (unpackExponent_eq_zero x).2 he
    have h2 : ¬ UnpackedFloat.unpackMantissa (spec := Format.binary32) x = 0#_ := by
      rw [unpackMantissa_eq_zero]; omega
    simp only [h1, h2, ite_true, dite_false]
    simp only [mant, expo, he, ite_true, unpackMantissa_toNat]
    simp [Format.exponentBias]
  · have h1 : ¬ UnpackedFloat.unpackExponent (spec := Format.binary32) x = 0#_ := by
      rw [unpackExponent_eq_zero]; exact he
    simp only [h1, ite_false]
    simp only [mant, expo, he, ite_false, unpackExponent_toNat, BitVec.toNat_append_eq_mul_add,
      unpackMantissa_toNat]
    simp [Format.exponentBias]

theorem toNat_fields (x : BitVec 32) :
    x.toNat = (if signBit x then 1 else 0) * 2 ^ 31 + expField x * 2 ^ 23 + fracField x := by
  have := x.isLt
  unfold signBit expField fracField
  by_cases h : 2 ^ 31 ≤ x.toNat <;> simp [h] <;> omega

theorem log2_normal (t : Nat) (h : t < 2 ^ 23) : (2 ^ 23 + t).log2 = 23 :=
  (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩

/-- Packing the unpacked form of a finite nonzero pattern gives the pattern back. -/
theorem pack_finite {x : BitVec 32} (hf : isFinite x = true) (hz : isZero x = false) :
    UnpackedFloat.pack Format.binary32 (.finite (sgn (signBit x)) (mant x) (expo x) (mant_pos hz)) = x := by
  have h255 : expField x ≠ 255 := by simpa [isFinite] using hf
  have hz' : ¬ (expField x = 0 ∧ fracField x = 0) := fun h' => by simp [(isZero_iff x).2 h'] at hz
  have hE := expField_lt x
  have hT := fracField_lt x
  apply BitVec.eq_of_toNat_eq
  rw [toNat_fields x]
  simp only [UnpackedFloat.pack]
  by_cases he : expField x = 0
  · have hl : (fracField x).log2 + 1 ≠ 24 := by
      have : (fracField x).log2 < 23 := (Nat.log2_lt (by omega)).2 hT
      omega
    simp only [mant, expo, he, ite_true]
    simp [Format.exponentBias, Format.mantissaBits, hl, toNat_packComponents, toNat_sgn]
    omega
  · simp only [mant, expo, he, ite_false, log2_normal _ hT]
    split
    · rename_i h; exfalso; simp [Format.exponentBias] at h; omega
    · split
      · simp [toNat_packComponents, toNat_sgn, Format.exponentBias]; omega
      · rename_i h; simp [Format.mantissaBits] at h

/-- **The bridge on encodings**: reading a pattern into core's model and back gives the pattern,
except that every NaN becomes core's canonical NaN, which is the repository's `nan`
(`0x7FC00000`). -/
theorem bits_toModel (x : BitVec 32) : bits (toModel x) = if isNaN x then nan else x := by
  unfold toModel Float32.Model.ofBits
  rw [bits_pack]
  by_cases hn : isNaN x
  · rw [unpack_of_isNaN hn, ite_eq_left_of_eq_true _ _ (eq_true hn)]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
    by_cases hi : isInf x
    · rw [unpack_of_isInf hi, bits_pack_inf]
      have : x = inf (signBit x) := by
        apply BitVec.eq_of_toNat_eq
        simp only [isInf, Bool.and_eq_true, beq_iff_eq] at hi
        rw [toNat_fields x, inf, signed_toNat _ _ (by decide)]
        simp [infMag, hi]
      exact this.symm
    · by_cases hz : isZero x
      · rw [unpack_of_isZero hz, bits_pack_zero]
        apply BitVec.eq_of_toNat_eq
        obtain ⟨he, hf⟩ := (isZero_iff x).1 hz
        rw [toNat_fields x, zero, signed_toNat _ _ (by decide)]
        simp [he, hf]
      · have hf : isFinite x = true := by
          simp only [isNaN, isInf, isFinite, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hn hi ⊢
          omega
        have hz' : isZero x = false := by simpa using hz
        rw [unpack_of_finite hf hz']; exact pack_finite hf hz'

end Float32ModelBridge
