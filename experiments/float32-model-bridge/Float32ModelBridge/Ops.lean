import Float32ModelBridge.Round

/-!
# Addition, subtraction, multiplication, negation and the conversion from `u32`

Bit-for-bit agreement of core's `Float32.Model` and the repository's `Evidentc.Binary32` on every
input, NaN results included (both models return `0x7FC00000`), with the one difference that
negation keeps a NaN's payload and flips its sign in the repository and returns the canonical NaN
in core (`neg_bridge`).
-/

namespace Float32ModelBridge

open Evidentc Evidentc.Binary32
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)

/-! ## Reading patterns into core's model -/

/-- Core's unpacked form of a pattern read into its model is the unpacked form of the pattern:
a NaN of any payload unpacks to `notANumber` both ways. -/
theorem unpack_toModel (x : BitVec 32) :
    (toModel x).unpack = UnpackedFloat.unpack Format.binary32 x := by
  show UnpackedFloat.unpack Format.binary32 (bits (toModel x)) = _
  rw [bits_toModel]
  split
  · rename_i h; rw [unpack_of_isNaN h]; rfl
  · rfl

theorem sgn_mul (a b : Bool) : sgn a * sgn b = sgn (a != b) := by
  cases a <;> cases b <;> rfl

theorem sgn_div (a b : Bool) : sgn a / sgn b = sgn (a != b) := by
  cases a <;> cases b <;> rfl

theorem sgn_neg (a : Bool) : -sgn a = sgn (!a) := by
  cases a <;> rfl

theorem units_eq (x : BitVec 32) :
    units x = mant x * 2 ^ (expo x + 149).toNat := by
  unfold units mant expo
  split
  · simp
  · rename_i h
    have : ((expField x : Int) - 150 + 149).toNat = expField x - 1 := by omega
    rw [this]

theorem expo_ge (x : BitVec 32) : -149 ≤ expo x := by
  unfold expo; split <;> omega

/-- A finite nonzero pattern is canonical: normal with a 24-bit mantissa, or subnormal. -/
theorem canonical (x : BitVec 32) : 2 ^ 23 ≤ mant x ∨ expo x = -149 := by
  unfold mant expo; split
  · exact Or.inr rfl
  · exact Or.inl (by omega)

theorem units_zero {x : BitVec 32} (h : isZero x = true) : units x = 0 := by
  obtain ⟨he, hf⟩ := (isZero_iff x).1 h
  simp [units, he, hf]

theorem roundMag_zero (q : Nat) : roundMag 0 q = 0 := by
  unfold roundMag
  simp only [Nat.zero_div, Nat.zero_mod, log2_eq, Nat.log2_zero, Nat.zero_sub, Nat.pow_zero,
    Nat.mul_one, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
  have : ¬ (q < 0 ∨ 0 = q ∧ 0 % 2 = 1) := by omega
  rw [ite_eq_right this]
  exact Nat.zero_min _

/-- Rounding depends only on the value of the fraction. -/
theorem roundMag_congr {p q p' q' : Nat} (hq : 0 < q) (hq' : 0 < q') (h : p * q' = p' * q) :
    roundMag p q = roundMag p' q' := by
  rw [← roundMag_mul_right p q q' hq', h, Nat.mul_comm q q', roundMag_mul_right p' q' q hq]

theorem inf_eq_of_isInf {x : BitVec 32} (hi : isInf x = true) : x = inf (signBit x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [isInf, Bool.and_eq_true, beq_iff_eq] at hi
  rw [toNat_fields x, inf, signed_toNat _ _ (by decide)]
  simp [infMag, hi]

theorem zero_eq_of_isZero {x : BitVec 32} (hz : isZero x = true) : x = zero (signBit x) := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨he, hf⟩ := (isZero_iff x).1 hz
  rw [toNat_fields x, zero, signed_toNat _ _ (by decide)]
  simp [he, hf]

/-- Every pattern is a NaN, an infinity, a zero or finite and nonzero. -/
theorem cases_of (x : BitVec 32) :
    isNaN x = true ∨ (isNaN x = false ∧ isInf x = true) ∨
      (isNaN x = false ∧ isInf x = false ∧ isZero x = true) ∨
      (isNaN x = false ∧ isInf x = false ∧ isFinite x = true ∧ isZero x = false) := by
  cases hn : isNaN x <;> cases hi : isInf x <;> cases hz : isZero x <;> simp
  all_goals
    simp only [isNaN, isInf, isFinite, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
      bne_eq_false_iff_eq, bne_iff_ne] at hn hi ⊢
    omega

theorem isZero_of_isInf {x : BitVec 32} (h : isInf x = true) : isZero x = false :=
  not_isZero_of_isInf h

/-! ## Multiplication -/

theorem mul_eq_pack (x y : BitVec 32) :
    bits (toModel x * toModel y) =
      UnpackedFloat.pack Format.binary32
        (UnpackedFloat.mul Format.binary32 (UnpackedFloat.unpack Format.binary32 x)
          (UnpackedFloat.unpack Format.binary32 y)) := by
  show bits (Float32.Model.mul _ _) = _
  unfold Float32.Model.mul
  rw [bits_pack, unpack_toModel, unpack_toModel]


theorem pow_arith (A B i j k l : Nat) (h : i + j + k = l + 149) :
    A * 2 ^ i * (B * 2 ^ j) * 2 ^ k = A * B * 2 ^ l * 2 ^ 149 := by
  have e1 : A * 2 ^ i * (B * 2 ^ j) * 2 ^ k = A * B * 2 ^ (i + j + k) := by
    rw [Nat.pow_add, Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [e1, h, Nat.pow_add]; simp only [Nat.mul_assoc]

theorem unpack_mul_nan_right (u : UnpackedFloat) :
    UnpackedFloat.mul Format.binary32 u .notANumber = .notANumber := by cases u <;> rfl

/-- The product of two finite nonzero values. -/
theorem mul_finite {x y : BitVec 32} (hxf : isFinite x = true) (hxz : isZero x = false)
    (hyf : isFinite y = true) (hyz : isZero y = false) :
    UnpackedFloat.pack Format.binary32
        (UnpackedFloat.mul Format.binary32 (UnpackedFloat.unpack Format.binary32 x)
          (UnpackedFloat.unpack Format.binary32 y)) =
      ofRat (signBit x != signBit y) (units x * units y) (2 ^ 149) := by
  rw [unpack_of_finite hxf hxz, unpack_of_finite hyf hyz]
  simp only [UnpackedFloat.mul, sgn_mul]
  have hm : 0 < mant x * mant y := Nat.mul_pos (mant_pos hxz) (mant_pos hyz)
  have hc : expo x + expo y ≤ max (((mant x * mant y).log2 : Nat) + (expo x + expo y) - 23) (-149) := by
    rcases canonical x with h | h
    · have : 23 ≤ (mant x * mant y).log2 :=
        (Nat.le_log2 (Nat.pos_iff_ne_zero.1 hm)).2
          (Nat.le_trans h (Nat.le_mul_of_pos_right _ (mant_pos hyz)))
      omega
    · rcases canonical y with h' | h'
      · have : 23 ≤ (mant x * mant y).log2 :=
          (Nat.le_log2 (Nat.pos_iff_ne_zero.1 hm)).2
            (Nat.le_trans h' (Nat.le_mul_of_pos_left _ (mant_pos hxz)))
        omega
      · have := expo_ge x; have := expo_ge y; omega
  rw [pack_roundWithAccuracy_exact _ _ _ hm hc]
  unfold ofRat
  apply congrArg (signed _)
  rw [units_eq x, units_eq y]
  apply roundMag_congr (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have := expo_ge x; have := expo_ge y
  refine (pow_arith _ _ _ _ _ _ ?_).symm
  omega

/-- **Multiplication agrees bit for bit**, on every pair of patterns, NaN results included
(both models return `0x7FC00000`). -/
theorem mul_bridge (x y : BitVec 32) : bits (toModel x * toModel y) = Binary32.mul x y := by
  rw [mul_eq_pack]
  rcases cases_of x with hx | ⟨hxn, hxi⟩ | ⟨hxn, hxi, hxz⟩ | ⟨hxn, hxi, hxf, hxz⟩
  · rw [unpack_of_isNaN hx]; simp [Binary32.mul, mulWith, hx]; rfl
  all_goals rcases cases_of y with hy | ⟨hyn, hyi⟩ | ⟨hyn, hyi, hyz⟩ | ⟨hyn, hyi, hyf, hyz⟩
  all_goals first
    | (rw [unpack_of_isNaN hy, unpack_mul_nan_right]; simp [Binary32.mul, mulWith, hy]; rfl)
    | skip
  -- the eight cases with an infinity or a zero, and none with a NaN
  all_goals first
    | (rw [mul_finite hxf hxz hyf hyz]
       simp [Binary32.mul, mulWith, hxn, hyn, not_isInf_of_isFinite hxf, not_isInf_of_isFinite hyf])
    | (simp only [unpack_of_isInf, unpack_of_isZero, unpack_of_finite, *, UnpackedFloat.mul, sgn_mul,
         bits_pack_inf, bits_pack_zero, bits_pack_nan, Binary32.mul, mulWith, isZero_of_isInf,
         Bool.or_false, Bool.or_true, ite_true, ite_false, Bool.false_eq_true]
       try simp only [units_zero, *, Nat.zero_mul, Nat.mul_zero, ofRat, roundMag_zero]
       try rfl)

/-! ## Rounding with a left shift (`UnpackedFloat.round`) -/

theorem pow_arith2 (m j a b a' b' : Nat) (h : j + a' + b = a + b') :
    m * 2 ^ j * 2 ^ a' * 2 ^ b = m * 2 ^ a * 2 ^ b' := by
  simp only [Nat.mul_assoc, ← Nat.pow_add]
  rw [h]

/-- Core's `round` (the left shift to the target exponent, then `roundWithAccuracy`) agrees with
the repository's rounding of `m · 2^e`, for every `m > 0` and `e`. -/
theorem pack_round (b : Bool) (m : Nat) (e : Int) (hm : 0 < m) :
    UnpackedFloat.pack Format.binary32 (UnpackedFloat.round Format.binary32 (sgn b) m e) =
      ofRat b (m * 2 ^ (e + 149).toNat) (2 ^ (-(e + 149)).toNat) := by
  unfold UnpackedFloat.round
  simp only [targetExponent_eq, totalExponent_eq, UnpackedFloat.decreaseExponent, Nat.shiftLeft_eq]
  generalize hj : (e - max ((m.log2 : Int) + 1 + e - 24) (-149)).toNat = j
  have hm' : 0 < m * 2 ^ j := Nat.mul_pos hm (Nat.two_pow_pos j)
  have hl : (m * 2 ^ j).log2 = m.log2 + j := log2_mul_pow m j hm
  have hc : e - (j : Int) ≤ max (((m * 2 ^ j).log2 : Nat) + (e - j) - 23) (-149) := by
    rw [hl]; omega
  rw [pack_roundWithAccuracy_exact b _ _ hm' hc]
  unfold ofRat
  apply congrArg (signed _)
  apply roundMag_congr (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  apply pow_arith2
  omega

/-! ## Conversion from `u32` -/

/-- **The conversion of a `u32` value agrees bit for bit**, on every value. -/
theorem ofUInt32_bridge (n : BitVec 32) :
    bits (Float32.Model.ofUInt32 (UInt32.ofBitVec n)) = Binary32.ofU32 n := by
  unfold Float32.Model.ofUInt32
  rw [bits_pack]
  simp only [UnpackedFloat.ofUInt32, UnpackedFloat.ofNat, UnpackedFloat.ofInt,
    UnpackedFloat.normalize, UInt32.toNat_ofBitVec]
  by_cases h : n.toNat = 0
  · have : compare (n.toNat : Int) 0 = .eq := by rw [h]; rfl
    rw [this]
    simp only [Binary32.ofU32, ofU32With, h, Nat.zero_mul, ofRat, roundMag_zero]
    rfl
  · have : compare (n.toNat : Int) 0 = .gt := by
      rw [Int.compare_eq_gt]; omega
    rw [this]
    have e := pack_round false n.toNat 0 (by omega)
    show UnpackedFloat.pack _ (UnpackedFloat.round _ (sgn false) (n.toNat : Int).toNat 0) = _
    rw [Int.toNat_natCast, e]
    rfl

/-! ## Addition and subtraction -/

theorem add_eq_pack (x y : BitVec 32) :
    bits (toModel x + toModel y) =
      UnpackedFloat.pack Format.binary32
        (UnpackedFloat.add Format.binary32 (UnpackedFloat.unpack Format.binary32 x)
          (UnpackedFloat.unpack Format.binary32 y)) := by
  show bits (Float32.Model.add _ _) = _
  unfold Float32.Model.add
  rw [bits_pack, unpack_toModel, unpack_toModel]

/-- The signed units of a finite value, split at a power of two below its exponent. -/
theorem signedUnits_split (x : BitVec 32) (c : Nat) (hc : c ≤ (expo x + 149).toNat) :
    signedUnits x =
      (sgn (signBit x)).apply ((mant x * 2 ^ ((expo x + 149).toNat - c) : Nat) : Int) *
        ((2 ^ c : Nat) : Int) := by
  have e : units x = mant x * 2 ^ ((expo x + 149).toNat - c) * 2 ^ c := by
    rw [units_eq, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hc]
  unfold signedUnits sgn Sign.apply
  cases signBit x <;> simp [e, Int.natCast_mul, Int.neg_mul]

/-- Core's `normalize` of a signed mantissa `M` at an exponent `μ ≥ -149` is the repository's
rounding of the sum `M · 2^(μ + 149)` units, when the zero sign `negZero` of the repository is `+`
for a zero sum. -/
theorem pack_normalize (M : Int) (μ : Int) (hμ : -149 ≤ μ) (negZero : Bool)
    (hz : M = 0 → negZero = false) :
    UnpackedFloat.pack Format.binary32 (UnpackedFloat.normalize Format.binary32 M μ .positive) =
      roundSum ofRat (M * ((2 ^ (μ + 149).toNat : Nat) : Int)) negZero := by
  have hb : (-(μ + 149)).toNat = 0 := by omega
  have hP : 0 < 2 ^ (μ + 149).toNat := Nat.two_pow_pos _
  unfold UnpackedFloat.normalize roundSum
  rcases Int.lt_trichotomy M 0 with h | h | h
  · have hc : compare M 0 = .lt := Int.compare_eq_lt.2 h
    rw [hc]
    have e := pack_round true (-M).toNat μ (by omega)
    rw [show sgn true = .negative from rfl, hb, Nat.pow_zero] at e
    rw [e]
    have hne : M * ((2 ^ (μ + 149).toNat : Nat) : Int) ≠ 0 := by
      intro h0; rcases Int.mul_eq_zero.1 h0 with h1 | h1 <;> omega
    have hneg : M * ((2 ^ (μ + 149).toNat : Nat) : Int) < 0 := Int.mul_neg_of_neg_of_pos h (by omega)
    rw [ite_eq_right hne, decide_eq_true hneg, Int.natAbs_mul]
    congr 2
    omega
  · subst h
    rw [hz rfl]
    simp only [Int.zero_mul, ite_true]
    rfl
  · have hc : compare M 0 = .gt := Int.compare_eq_gt.2 h
    rw [hc]
    have e := pack_round false M.toNat μ (by omega)
    rw [show sgn false = .positive from rfl, hb, Nat.pow_zero] at e
    rw [e]
    have hne : M * ((2 ^ (μ + 149).toNat : Nat) : Int) ≠ 0 := by
      intro h0; rcases Int.mul_eq_zero.1 h0 with h1 | h1 <;> omega
    have hpos : ¬ M * ((2 ^ (μ + 149).toNat : Nat) : Int) < 0 :=
      Int.not_lt.2 (Int.le_of_lt (Int.mul_pos h (by omega)))
    rw [ite_eq_right hne, decide_eq_false hpos, Int.natAbs_mul]
    congr 2
    omega

theorem add_finite {x y : BitVec 32} (hxf : isFinite x = true) (hxz : isZero x = false)
    (hyf : isFinite y = true) (hyz : isZero y = false) :
    UnpackedFloat.pack Format.binary32
        (UnpackedFloat.add Format.binary32 (UnpackedFloat.unpack Format.binary32 x)
          (UnpackedFloat.unpack Format.binary32 y)) =
      roundSum ofRat (signedUnits x + signedUnits y) (signBit x && signBit y) := by
  rw [unpack_of_finite hxf hxz, unpack_of_finite hyf hyz]
  simp only [UnpackedFloat.add, UnpackedFloat.decreaseExponent, Nat.shiftLeft_eq]
  have := expo_ge x; have := expo_ge y
  generalize hmin : min (expo x) (expo y) = μ
  have hx := signedUnits_split x (μ + 149).toNat (by omega)
  have hy := signedUnits_split y (μ + 149).toNat (by omega)
  have ex : (expo x + 149).toNat - (μ + 149).toNat = (expo x - μ).toNat := by omega
  have ey : (expo y + 149).toNat - (μ + 149).toNat = (expo y - μ).toNat := by omega
  rw [ex] at hx; rw [ey] at hy
  rw [hx, hy, ← Int.add_mul]
  apply pack_normalize _ _ (by omega)
  intro h0
  have px := mant_pos hxz; have py := mant_pos hyz
  have qx : (0 : Int) < (mant x : Int) * 2 ^ (expo x - μ).toNat := by
    have := Nat.mul_pos px (Nat.two_pow_pos (expo x - μ).toNat); exact_mod_cast this
  have qy : (0 : Int) < (mant y : Int) * 2 ^ (expo y - μ).toNat := by
    have := Nat.mul_pos py (Nat.two_pow_pos (expo y - μ).toNat); exact_mod_cast this
  revert h0
  unfold sgn Sign.apply
  cases signBit x <;> cases signBit y <;> simp <;> omega

theorem pack_unpack {x : BitVec 32} (h : isNaN x = false) :
    UnpackedFloat.pack Format.binary32 (UnpackedFloat.unpack Format.binary32 x) = x := by
  have := bits_toModel x
  rw [h] at this
  exact this

theorem units_pos {x : BitVec 32} (hz : isZero x = false) : 0 < units x := by
  rw [units_eq]; exact Nat.mul_pos (mant_pos hz) (Nat.two_pow_pos _)

theorem signedUnits_zero {x : BitVec 32} (h : isZero x = true) : signedUnits x = 0 := by
  unfold signedUnits; rw [units_zero h]; split <;> rfl

/-- A finite nonzero value rounds to itself. -/
theorem ofRat_self {y : BitVec 32} (hf : isFinite y = true) (hz : isZero y = false) :
    ofRat (signBit y) (units y) 1 = y := by
  have hm := mant_pos hz
  have hc : expo y ≤ max ((mant y).log2 + expo y - 23) (-149) := by
    rcases canonical y with h | h
    · have : 23 ≤ (mant y).log2 := (Nat.le_log2 (by omega)).2 h
      omega
    · omega
  have e := roundMag_pow (mant y) (expo y + 149).toNat 0 (expo y) hm (by have := expo_ge y; omega) hc
  have hT := fracField_lt y
  have ht : max (((mant y).log2 : Int) + expo y - 23) (-149) = expo y := by
    unfold mant expo at *
    by_cases he : expField y = 0
    · simp only [he, ite_true] at hm ⊢
      have : (fracField y).log2 < 23 := (Nat.log2_lt (by omega)).2 hT
      omega
    · simp only [he, ite_false] at hm ⊢
      have : (2 ^ 23 + fracField y).log2 = 23 := log2_normal _ hT
      omega
  rw [ht, Int.sub_self, Int.toNat_zero, Nat.pow_zero] at e
  rw [units_eq, ofRat, e]
  have h255 : expField y ≠ 255 := by simpa [isFinite] using hf
  have hE := expField_lt y
  have hr : rne (mant y) 0 = mant y := by simp [rne, Nat.mod_one]
  rw [hr]
  apply BitVec.eq_of_toNat_eq
  rw [signed_toNat _ _ (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)), toNat_fields y]
  unfold mant expo infMag
  by_cases he : expField y = 0 <;> simp only [he, ite_true, ite_false] <;> omega

theorem unpack_add_nan_right (u : UnpackedFloat) :
    UnpackedFloat.add Format.binary32 u .notANumber = .notANumber := by cases u <;> rfl

theorem roundSum_single {y : BitVec 32} (hf : isFinite y = true) (hz : isZero y = false)
    (b : Bool) : roundSum ofRat (signedUnits y) b = y := by
  have hu := units_pos hz
  unfold roundSum signedUnits
  cases h : signBit y
  · have : ¬ ((units y : Int) = 0) := by omega
    simp only [Bool.false_eq_true, ite_false, ite_eq_right this]
    have := ofRat_self hf hz
    rw [h] at this
    have hl : ¬ (units y : Int) < 0 := by omega
    simpa [hl] using this
  · have : ¬ (-(units y : Int) = 0) := by omega
    simp only [ite_true, ite_eq_right this]
    have := ofRat_self hf hz
    rw [h] at this
    simpa [hu] using this

/-- **Addition agrees bit for bit**, on every pair of patterns: NaN results (both
`0x7FC00000`), infinities, zeros of both signs (an exact zero sum of addends with different
signs is `+0` in both), subnormals, overflow and underflow included. -/
theorem add_bridge (x y : BitVec 32) : bits (toModel x + toModel y) = Binary32.add x y := by
  rw [add_eq_pack]
  rcases cases_of x with hx | ⟨hxn, hxi⟩ | ⟨hxn, hxi, hxz⟩ | ⟨hxn, hxi, hxf, hxz⟩
  · rw [unpack_of_isNaN hx]; simp [Binary32.add, addWith, hx]; rfl
  all_goals rcases cases_of y with hy | ⟨hyn, hyi⟩ | ⟨hyn, hyi, hyz⟩ | ⟨hyn, hyi, hyf, hyz⟩
  all_goals first
    | (rw [unpack_of_isNaN hy, unpack_add_nan_right]; simp [Binary32.add, addWith, hy]; rfl)
    | skip
  · -- ∞ + ∞
    rw [unpack_of_isInf hxi, unpack_of_isInf hyi]
    simp only [Binary32.add, addWith, hxn, hyn, hxi, hyi, Bool.or_self, Bool.false_eq_true,
      ite_false, ite_true, Bool.true_and, UnpackedFloat.add]
    conv => rhs; rw [inf_eq_of_isInf hxi]
    cases signBit x <;> cases signBit y <;> rfl
  · -- ∞ + 0
    rw [unpack_of_isInf hxi, unpack_of_isZero hyz]
    simp only [Binary32.add, addWith, hxn, hyn, hxi, Bool.or_self, Bool.false_eq_true,
      ite_false, ite_true, hyi, Bool.false_and, UnpackedFloat.add, bits_pack_inf]
    exact (inf_eq_of_isInf hxi).symm
  · -- ∞ + finite
    rw [unpack_of_isInf hxi, unpack_of_finite hyf hyz]
    simp only [Binary32.add, addWith, hxn, hyn, hxi, Bool.or_self, Bool.false_eq_true,
      ite_false, ite_true, hyi, Bool.false_and, UnpackedFloat.add, bits_pack_inf]
    exact (inf_eq_of_isInf hxi).symm
  · -- 0 + ∞
    rw [unpack_of_isZero hxz, unpack_of_isInf hyi]
    simp only [Binary32.add, addWith, hxn, hyn, hxi, hyi, Bool.or_self, Bool.false_eq_true,
      ite_false, ite_true, UnpackedFloat.add, bits_pack_inf]
    exact (inf_eq_of_isInf hyi).symm
  · -- 0 + 0
    rw [unpack_of_isZero hxz, unpack_of_isZero hyz]
    simp only [Binary32.add, addWith, hxn, hyn, hxi, hyi, Bool.or_self, Bool.false_eq_true,
      ite_false, UnpackedFloat.add, signedUnits_zero hxz, signedUnits_zero hyz, roundSum]
    cases signBit x <;> cases signBit y <;> rfl
  · -- 0 + finite
    rw [unpack_of_isZero hxz, unpack_of_finite hyf hyz]
    simp only [Binary32.add, addWith, hxn, hyn, hxi, hyi, Bool.or_self, Bool.false_eq_true,
      ite_false, UnpackedFloat.add, signedUnits_zero hxz, Int.zero_add]
    rw [roundSum_single hyf hyz, ← unpack_of_finite hyf hyz, pack_unpack hyn]
  · -- finite + ∞
    rw [unpack_of_finite hxf hxz, unpack_of_isInf hyi]
    simp only [Binary32.add, addWith, hxn, hyn, hxi, hyi, Bool.or_self, Bool.false_eq_true,
      ite_false, ite_true, UnpackedFloat.add, bits_pack_inf]
    exact (inf_eq_of_isInf hyi).symm
  · -- finite + 0
    rw [unpack_of_finite hxf hxz, unpack_of_isZero hyz]
    simp only [Binary32.add, addWith, hxn, hyn, hxi, hyi, Bool.or_self, Bool.false_eq_true,
      ite_false, UnpackedFloat.add, signedUnits_zero hyz, Int.add_zero]
    rw [roundSum_single hxf hxz, ← unpack_of_finite hxf hxz, pack_unpack hxn]
  · -- finite + finite
    rw [add_finite hxf hxz hyf hyz]
    simp [Binary32.add, addWith, hxn, hyn, hxi, hyi]

/-! ## Negation and subtraction -/

theorem neg_isInf (x : BitVec 32) : isInf (Binary32.neg x) = isInf x := by
  simp only [isInf, neg_expField, neg_fracField]

theorem neg_isFinite (x : BitVec 32) : isFinite (Binary32.neg x) = isFinite x := by
  simp only [isFinite, neg_expField]

theorem neg_isZero (x : BitVec 32) : isZero (Binary32.neg x) = isZero x := by
  apply Bool.eq_iff_iff.2
  rw [isZero_iff, isZero_iff, neg_expField, neg_fracField]

theorem neg_mant (x : BitVec 32) : mant (Binary32.neg x) = mant x := by
  simp only [mant, neg_expField, neg_fracField]

theorem neg_expo (x : BitVec 32) : expo (Binary32.neg x) = expo x := by
  simp only [expo, neg_expField]

/-- Core's unpacked form of the repository's negation is core's negation of the unpacked form. -/
theorem unpack_neg (x : BitVec 32) :
    UnpackedFloat.unpack Format.binary32 (Binary32.neg x) =
      (UnpackedFloat.unpack Format.binary32 x).neg := by
  rcases cases_of x with hx | ⟨hxn, hxi⟩ | ⟨hxn, hxi, hxz⟩ | ⟨hxn, hxi, hxf, hxz⟩
  · rw [unpack_of_isNaN hx, unpack_of_isNaN (by rw [neg_isNaN]; exact hx)]; rfl
  · rw [unpack_of_isInf hxi, unpack_of_isInf (by rw [neg_isInf]; exact hxi), neg_signBit]
    simp only [UnpackedFloat.neg, sgn_neg]
  · rw [unpack_of_isZero hxz, unpack_of_isZero (by rw [neg_isZero]; exact hxz), neg_signBit]
    simp only [UnpackedFloat.neg, sgn_neg]
  · rw [unpack_of_finite hxf hxz,
      unpack_of_finite (by rw [neg_isFinite]; exact hxf) (by rw [neg_isZero]; exact hxz)]
    simp only [UnpackedFloat.neg, sgn_neg, neg_signBit, neg_mant, neg_expo]

theorem sign_apply_neg (s : Sign) (n : Int) : (-s).apply n = -(s.apply n) := by
  cases s
  · show n = -(-n); exact (Int.neg_neg n).symm
  · rfl

/-- In core's model, subtracting is adding the negation, on every pair of unpacked floats. -/
theorem unpacked_sub_eq_add_neg (a b : UnpackedFloat) :
    UnpackedFloat.sub Format.binary32 a b = UnpackedFloat.add Format.binary32 a b.neg := by
  cases a <;> cases b <;> simp [UnpackedFloat.sub, UnpackedFloat.add, UnpackedFloat.neg,
    sign_apply_neg, Int.sub_eq_add_neg]

/-- **Subtraction agrees bit for bit**, on every pair of patterns. -/
theorem sub_bridge (x y : BitVec 32) : bits (toModel x - toModel y) = Binary32.sub x y := by
  show bits (Float32.Model.sub _ _) = _
  unfold Float32.Model.sub
  rw [bits_pack, unpack_toModel, unpack_toModel, unpacked_sub_eq_add_neg, ← unpack_neg,
    ← add_eq_pack, add_bridge]
  rfl

/-- **Negation agrees except on a NaN**: core's model returns its one NaN `0x7FC00000`, the
repository flips the sign bit of the NaN (`Binary32.neg`, IEEE 754 § 5.5.1). -/
theorem neg_bridge (x : BitVec 32) :
    bits (-toModel x) = if isNaN x then nan else Binary32.neg x := by
  show bits (Float32.Model.neg _) = _
  unfold Float32.Model.neg
  rw [bits_pack, unpack_toModel, ← unpack_neg]
  have := bits_toModel (Binary32.neg x)
  rw [neg_isNaN] at this
  exact this

end Float32ModelBridge
