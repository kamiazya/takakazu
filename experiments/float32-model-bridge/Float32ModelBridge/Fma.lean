import Float32ModelBridge.Special

/-!
# A fused multiply-add in the repository's vocabulary

The repository's model has no fused multiply-add. `fmaRef` writes one in the vocabulary of
`Evidentc.Binary32` (units of `2^-149`, the rounding `ofRat`), so that core's `Float32.Model.fma`
can be compared with it: `x * y + z` is the exact sum `±units x · units y + signedUnits z · 2^149`
in units of `2^-298`, rounded once. Its special cases follow IEEE 754-2019 § 5.4.1
(fusedMultiplyAdd), § 6.3 (the sign of a zero sum: `-0` only when both the product and `z` are
negative, under roundTiesToEven) and § 7.2 (invalid: `0 · ∞`, and `∞ - ∞` after the product).
-/

namespace Float32ModelBridge

open Evidentc Evidentc.Binary32

/-- `x * y + z` with one rounding to nearest, ties to even. -/
def fmaRef (x y z : BitVec 32) : BitVec 32 :=
  if isNaN x || isNaN y || isNaN z then nan
  else if isInf x || isInf y then
    (if isZero x || isZero y then nan
     else if isInf z && signBit z != (signBit x != signBit y) then nan
     else inf (signBit x != signBit y))
  else if isInf z then z
  else
    let prod : Int :=
      if signBit x != signBit y then -((units x * units y : Nat) : Int) else (units x * units y : Nat)
    let p := prod + signedUnits z * 2 ^ 149
    if p = 0 then zero ((signBit x != signBit y) && signBit z)
    else ofRat (decide (p < 0)) p.natAbs (2 ^ 149)

open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)

/-- Core's `normalize` of a signed mantissa `M` at any exponent `μ`. -/
theorem pack_normalize_gen (M : Int) (μ : Int) (negZero : Bool) (hz : M = 0 → negZero = false) :
    UnpackedFloat.pack Format.binary32 (UnpackedFloat.normalize Format.binary32 M μ .positive) =
      if M = 0 then zero negZero
      else ofRat (decide (M < 0)) (M.natAbs * 2 ^ (μ + 149).toNat) (2 ^ (-(μ + 149)).toNat) := by
  unfold UnpackedFloat.normalize
  rcases Int.lt_trichotomy M 0 with h | h | h
  · rw [Int.compare_eq_lt.2 h, ite_eq_right (by omega), decide_eq_true h]
    have e := pack_round true (-M).toNat μ (by omega)
    rw [show sgn true = .negative from rfl] at e
    rw [e, show (-M).toNat = M.natAbs by omega]
  · subst h
    rw [hz rfl]
    rfl
  · rw [Int.compare_eq_gt.2 h, ite_eq_right (by omega), decide_eq_false (by omega)]
    have e := pack_round false M.toNat μ (by omega)
    rw [show sgn false = .positive from rfl] at e
    rw [e, show M.toNat = M.natAbs by omega]

theorem fma_eq_pack (x y z : BitVec 32) :
    bits (Float32.Model.fma (toModel x) (toModel y) (toModel z)) =
      UnpackedFloat.pack Format.binary32
        (UnpackedFloat.fma Format.binary32 (UnpackedFloat.unpack Format.binary32 x)
          (UnpackedFloat.unpack Format.binary32 y) (UnpackedFloat.unpack Format.binary32 z)) := by
  unfold Float32.Model.fma
  rw [bits_pack, unpack_toModel, unpack_toModel, unpack_toModel]

theorem signed_scale (b : Bool) (u B Q : Nat) (h : u * 2 ^ 149 = B * Q) :
    (if b then -(u : Int) else u) * 2 ^ 149 = (sgn b).apply (B : Int) * (Q : Int) := by
  have h' : (u : Int) * 2 ^ 149 = (B : Int) * Q := by exact_mod_cast h
  cases b
  · exact h'
  · show -(u : Int) * 2 ^ 149 = -(B : Int) * Q
    rw [Int.neg_mul, Int.neg_mul, h']

theorem signed_scale1 (b : Bool) (u A Q : Nat) (h : u = A * Q) :
    (if b = true then -(u : Int) else (u : Int)) = (sgn b).apply (A : Int) * (Q : Int) := by
  subst h
  cases b
  · show ((A * Q : Nat) : Int) = (A : Int) * Q; push_cast; rfl
  · show -((A * Q : Nat) : Int) = -(A : Int) * Q; push_cast; rw [Int.neg_mul]

/-- The exact sum of `fmaRef` for three finite nonzero values. -/
theorem fma_finite {x y z : BitVec 32} (hxf : isFinite x = true) (hxz : isZero x = false)
    (hyf : isFinite y = true) (hyz : isZero y = false)
    (hzf : isFinite z = true) (hzz : isZero z = false) :
    UnpackedFloat.pack Format.binary32
        (UnpackedFloat.fma Format.binary32 (UnpackedFloat.unpack Format.binary32 x)
          (UnpackedFloat.unpack Format.binary32 y) (UnpackedFloat.unpack Format.binary32 z)) =
      fmaRef x y z := by
  rw [unpack_of_finite hxf hxz, unpack_of_finite hyf hyz, unpack_of_finite hzf hzz]
  simp only [UnpackedFloat.fma, UnpackedFloat.decreaseExponent, Nat.shiftLeft_eq, sgn_mul]
  have gx := expo_ge x; have gy := expo_ge y; have gz := expo_ge z
  generalize hμ : min (expo x + expo y) (expo z) = μ
  have hμ1 : μ ≤ expo x + expo y := by omega
  have hμ2 : μ ≤ expo z := by omega
  have hμ3 : -298 ≤ μ := by omega
  generalize hA : mant x * mant y * 2 ^ (expo x + expo y - μ).toNat = A
  generalize hB : mant z * 2 ^ (expo z - μ).toNat = B
  have hApos : 0 < A := by
    rw [← hA]
    exact Nat.mul_pos (Nat.mul_pos (mant_pos hxz) (mant_pos hyz)) (Nat.two_pow_pos _)
  have hBpos : 0 < B := by rw [← hB]; exact Nat.mul_pos (mant_pos hzz) (Nat.two_pow_pos _)
  -- the exact sum of `fmaRef` is core's mantissa times `2^(μ + 298)`
  have eA : units x * units y = A * 2 ^ (μ + 298).toNat := by
    rw [units_eq x, units_eq y, ← hA]
    simp only [Nat.mul_assoc, Nat.mul_left_comm (2 ^ (expo x + 149).toNat), ← Nat.pow_add]
    congr 3
    omega
  have eB : units z * 2 ^ 149 = B * 2 ^ (μ + 298).toNat := by
    rw [units_eq z, ← hB, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    congr 2
    omega
  generalize hM : (sgn (signBit x != signBit y)).apply (A : Int) + (sgn (signBit z)).apply (B : Int) = M
  have hp : (if (signBit x != signBit y) = true then -((units x * units y : Nat) : Int)
        else ((units x * units y : Nat) : Int)) + signedUnits z * 2 ^ 149 =
      M * ((2 ^ (μ + 298).toNat : Nat) : Int) := by
    rw [← hM, eA]
    have ez : signedUnits z * 2 ^ 149 = (sgn (signBit z)).apply (B : Int) *
        ((2 ^ (μ + 298).toNat : Nat) : Int) := signed_scale _ _ _ _ eB
    rw [ez, Int.add_mul]
    exact congrArg (· + _) (signed_scale1 _ _ _ _ rfl)
  have hz : M = 0 → ((signBit x != signBit y) && signBit z) = false := by
    intro h0
    rw [← hM] at h0
    revert h0
    unfold sgn Sign.apply
    cases signBit x != signBit y <;> cases signBit z <;> simp <;> omega
  rw [pack_normalize_gen M μ _ hz]
  have hxn := not_isNaN_of_isFinite hxf; have hyn := not_isNaN_of_isFinite hyf
  have hzn := not_isNaN_of_isFinite hzf
  unfold fmaRef
  simp only [hxn, hyn, hzn, not_isInf_of_isFinite hxf, not_isInf_of_isFinite hyf,
    not_isInf_of_isFinite hzf, Bool.or_self, Bool.false_eq_true, ite_false]
  rw [hp]
  have hQ : (0 : Int) < ((2 ^ (μ + 298).toNat : Nat) : Int) := by
    have := Nat.two_pow_pos (μ + 298).toNat; omega
  by_cases h0 : M = 0
  · subst h0; simp
  · have h1 : ¬ M * ((2 ^ (μ + 298).toNat : Nat) : Int) = 0 := by
      intro h; rcases Int.mul_eq_zero.1 h with h | h <;> omega
    rw [ite_eq_right h0, ite_eq_right h1]
    have h2 : decide (M * ((2 ^ (μ + 298).toNat : Nat) : Int) < 0) = decide (M < 0) := by
      apply decide_eq_decide.2
      constructor
      · intro h; exact Int.lt_of_not_ge fun h' => Int.not_lt.2 (Int.mul_nonneg h' (Int.le_of_lt hQ)) h
      · intro h; exact Int.mul_neg_of_neg_of_pos h hQ
    rw [h2, Int.natAbs_mul, Int.natAbs_natCast]
    unfold ofRat
    apply congrArg (signed _)
    apply roundMag_congr (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    simp only [Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    omega


theorem units_mul_zero {x y : BitVec 32} (h : isZero x = true ∨ isZero y = true) :
    units x * units y = 0 := by
  rcases h with h | h <;> simp [units_zero h]

/-- `fmaRef` with a zero product and a finite nonzero `z` is `z`. -/
theorem fmaRef_prod_zero {x y z : BitVec 32} (hx : isNaN x = false ∧ isInf x = false)
    (hy : isNaN y = false ∧ isInf y = false) (h : isZero x = true ∨ isZero y = true)
    (hzf : isFinite z = true) (hzz : isZero z = false) : fmaRef x y z = z := by
  unfold fmaRef
  simp only [hx.1, hx.2, hy.1, hy.2, not_isNaN_of_isFinite hzf, not_isInf_of_isFinite hzf,
    Bool.or_self, Bool.false_eq_true, ite_false, units_mul_zero h, Int.natCast_zero, Int.neg_zero,
    ite_self, Int.zero_add]
  have hu := units_pos hzz
  have hne : ¬ signedUnits z * 2 ^ 149 = 0 := by
    unfold signedUnits; split <;> omega
  rw [ite_eq_right hne, Int.natAbs_mul]
  have e := ofRat_self hzf hzz
  unfold ofRat at e ⊢
  rw [← roundMag_mul_right (units z) 1 (2 ^ 149) (Nat.two_pow_pos _), Nat.one_mul] at e
  have hs : decide (signedUnits z * 2 ^ 149 < 0) = signBit z := by
    unfold signedUnits; cases signBit z <;> simp <;> omega
  have ha : (signedUnits z).natAbs = units z := by
    unfold signedUnits; split <;> omega
  rw [hs, ha]
  exact e

/-- `fmaRef` with a finite nonzero product and a zero `z` rounds the product. -/
theorem fmaRef_z_zero {x y z : BitVec 32} (hxf : isFinite x = true) (hxz : isZero x = false)
    (hyf : isFinite y = true) (hyz : isZero y = false) (hzn : isNaN z = false)
    (hzi : isInf z = false) (hz : isZero z = true) :
    fmaRef x y z = ofRat (signBit x != signBit y) (units x * units y) (2 ^ 149) := by
  unfold fmaRef
  simp only [not_isNaN_of_isFinite hxf, not_isNaN_of_isFinite hyf, hzn, not_isInf_of_isFinite hxf,
    not_isInf_of_isFinite hyf, hzi, Bool.or_self, Bool.false_eq_true, ite_false,
    signedUnits_zero hz, Int.zero_mul, Int.add_zero]
  have hu := Nat.mul_pos (units_pos hxz) (units_pos hyz)
  cases signBit x != signBit y
  · have : ¬ ((units x * units y : Nat) : Int) = 0 := by omega
    simp only [Bool.false_eq_true, ite_false, ite_eq_right this, Int.natAbs_natCast]
    rw [decide_eq_false (by omega)]
  · have : ¬ -((units x * units y : Nat) : Int) = 0 := by omega
    simp only [ite_true, ite_eq_right this, Int.natAbs_neg, Int.natAbs_natCast]
    rw [decide_eq_true (by omega)]

/-- `fmaRef` with a zero product and a zero `z`: the zero sign of IEEE 754 § 6.3. -/
theorem fmaRef_zeros {x y z : BitVec 32} (hx : isNaN x = false ∧ isInf x = false)
    (hy : isNaN y = false ∧ isInf y = false) (h : isZero x = true ∨ isZero y = true)
    (hzn : isNaN z = false) (hzi : isInf z = false) (hz : isZero z = true) :
    fmaRef x y z = zero ((signBit x != signBit y) && signBit z) := by
  unfold fmaRef
  simp only [hx.1, hx.2, hy.1, hy.2, hzn, hzi, Bool.or_self, Bool.false_eq_true, ite_false,
    units_mul_zero h, signedUnits_zero hz, Int.natCast_zero, Int.neg_zero, ite_self, Int.zero_mul,
    Int.add_zero, ite_true]

theorem fma_nan_mid (u v : UnpackedFloat) :
    UnpackedFloat.fma Format.binary32 u .notANumber v = .notANumber := by cases u <;> rfl

theorem fma_nan_right (u v : UnpackedFloat) :
    UnpackedFloat.fma Format.binary32 u v .notANumber = .notANumber := by
  cases u <;> cases v <;> rfl


/-- **Fused multiply-add agrees bit for bit** with `fmaRef`, on every triple of patterns: NaN
results (both `0x7FC00000`), the invalid `0 · ∞` and `∞ - ∞`, infinities, the zero signs of
IEEE 754 § 6.3, subnormals, overflow and underflow included. -/
theorem fma_bridge (x y z : BitVec 32) :
    bits (Float32.Model.fma (toModel x) (toModel y) (toModel z)) = fmaRef x y z := by
  rw [fma_eq_pack]
  rcases cases_of x with hx | ⟨hxn, hxi⟩ | ⟨hxn, hxi, hxz⟩ | ⟨hxn, hxi, hxf, hxz⟩
  · rw [unpack_of_isNaN hx]; simp [fmaRef, hx]; rfl
  all_goals rcases cases_of y with hy | ⟨hyn, hyi⟩ | ⟨hyn, hyi, hyz⟩ | ⟨hyn, hyi, hyf, hyz⟩
  all_goals first | (rw [unpack_of_isNaN hy, fma_nan_mid]; simp [fmaRef, hy]; rfl) | skip
  all_goals rcases cases_of z with hz | ⟨hzn, hzi⟩ | ⟨hzn, hzi, hzz⟩ | ⟨hzn, hzi, hzf, hzz⟩
  all_goals first | (rw [unpack_of_isNaN hz, fma_nan_right]; simp [fmaRef, hz]; rfl) | skip
  all_goals first
    | (rw [fma_finite hxf hxz hyf hyz hzf hzz])
    | skip
  -- a zero product and a finite nonzero `z`: both give `z`
  all_goals first
    | (rw [fmaRef_prod_zero ⟨hxn, hxi⟩ ⟨hyn, hyi⟩ (by simp [*]) hzf hzz]
       simp only [unpack_of_isZero, unpack_of_finite, *, UnpackedFloat.fma]
       rw [← unpack_of_finite hzf hzz, pack_unpack hzn])
    | skip
  -- a finite nonzero product and a zero `z`: both round the product
  all_goals first
    | (rw [fmaRef_z_zero hxf hxz hyf hyz hzn hzi hzz]
       rw [← mul_finite hxf hxz hyf hyz, unpack_of_isZero hzz, unpack_of_finite hxf hxz,
         unpack_of_finite hyf hyz]
       rfl)
    | skip
  -- a zero product and a zero `z`
  all_goals first
    | (rw [fmaRef_zeros ⟨hxn, hxi⟩ ⟨hyn, hyi⟩ (by simp [*]) hzn hzi hzz]
       simp only [unpack_of_isZero, unpack_of_finite, *, UnpackedFloat.fma, sgn_mul]
       cases signBit x <;> cases signBit y <;> cases signBit z <;> rfl)
    | skip
  -- the cases with an infinity
  all_goals
    simp only [unpack_of_isInf, unpack_of_isZero, unpack_of_finite, *, UnpackedFloat.fma, sgn_mul,
      fmaRef, isZero_of_isInf, Bool.or_true, Bool.or_false, ite_true,
      ite_false, Bool.false_eq_true, Bool.true_and, Bool.false_and,
      bits_pack_inf, bits_pack_nan]
  all_goals first
    | exact (inf_eq_of_isInf hzi).symm
    | (cases signBit x <;> cases signBit y <;> cases signBit z <;> rfl)

end Float32ModelBridge
