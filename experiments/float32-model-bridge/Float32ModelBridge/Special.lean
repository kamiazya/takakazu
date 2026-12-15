import Float32ModelBridge.Ops

/-!
# Division and square root on the special classes of operands

Division and square root round an inexact quotient or root, which the proofs of
`Float32ModelBridge.Round` (exact values only) do not cover. These theorems prove that the two
models agree on every input outside the one class that needs that rounding: for division,
every pair in which an operand is a NaN, an infinity or a zero; for square root, every input that
is not a positive finite nonzero value. The rest is checked on samples (`Samples.lean`).
-/

namespace Float32ModelBridge

open Evidentc Evidentc.Binary32
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)

theorem div_eq_pack (x y : BitVec 32) :
    bits (toModel x / toModel y) =
      UnpackedFloat.pack Format.binary32
        (UnpackedFloat.div Format.binary32 (UnpackedFloat.unpack Format.binary32 x)
          (UnpackedFloat.unpack Format.binary32 y)) := by
  show bits (Float32.Model.div _ _) = _
  unfold Float32.Model.div
  rw [bits_pack, unpack_toModel, unpack_toModel]

theorem unpack_div_nan_right (u : UnpackedFloat) :
    UnpackedFloat.div Format.binary32 u .notANumber = .notANumber := by cases u <;> rfl

/-- **Division agrees bit for bit when an operand is a NaN, an infinity or a zero**: every
pair of patterns except a finite nonzero value divided by a finite nonzero value. -/
theorem div_bridge_special (x y : BitVec 32)
    (h : isNaN x || isNaN y || isInf x || isInf y || isZero x || isZero y) :
    bits (toModel x / toModel y) = Binary32.div x y := by
  rw [div_eq_pack]
  rcases cases_of x with hx | ⟨hxn, hxi⟩ | ⟨hxn, hxi, hxz⟩ | ⟨hxn, hxi, hxf, hxz⟩
  · rw [unpack_of_isNaN hx]; simp [Binary32.div, divWith, hx]; rfl
  all_goals rcases cases_of y with hy | ⟨hyn, hyi⟩ | ⟨hyn, hyi, hyz⟩ | ⟨hyn, hyi, hyf, hyz⟩
  all_goals first
    | (rw [unpack_of_isNaN hy, unpack_div_nan_right]; simp [Binary32.div, divWith, hy]; rfl)
    | skip
  all_goals first
    | (simp [*, isZero_of_isInf] at h; done)
    | (simp only [unpack_of_isInf, unpack_of_isZero, unpack_of_finite, *, UnpackedFloat.div, sgn_div,
         bits_pack_inf, bits_pack_zero, bits_pack_nan, Binary32.div, divWith, isZero_of_isInf,
         Bool.or_false, ite_true, ite_false, Bool.false_eq_true]
       try simp only [units_zero, *, Nat.zero_mul, ofRat, roundMag_zero]
       try rfl)

theorem unpack_neg_finite_sqrt {x : BitVec 32} (hxf : isFinite x = true) (hxz : isZero x = false)
    (hs : signBit x = true) :
    UnpackedFloat.sqrt Format.binary32 (UnpackedFloat.unpack Format.binary32 x) = .notANumber := by
  rw [unpack_of_finite hxf hxz, hs]; rfl

/-- **Square root agrees bit for bit except on a positive finite nonzero value**: NaNs, both
zeros (kept with their sign), both infinities and every negative value. -/
theorem sqrt_bridge_special (x : BitVec 32)
    (h : isNaN x || isInf x || isZero x || signBit x) :
    bits (toModel x).sqrt = Binary32.sqrt x := by
  show bits (Float32.Model.sqrt _) = _
  unfold Float32.Model.sqrt
  rw [bits_pack, unpack_toModel]
  rcases cases_of x with hx | ⟨hxn, hxi⟩ | ⟨hxn, hxi, hxz⟩ | ⟨hxn, hxi, hxf, hxz⟩
  · rw [unpack_of_isNaN hx]; simp [Binary32.sqrt, sqrtWith, hx]; rfl
  · rw [unpack_of_isInf hxi]
    have hz := isZero_of_isInf hxi
    simp only [Binary32.sqrt, sqrtWith, hxn, hxi, hz, Bool.false_eq_true, ite_false, ite_true]
    cases hs : signBit x
    · simp only [sgn, Bool.false_eq_true, ite_false, UnpackedFloat.sqrt]
      rw [inf_eq_of_isInf hxi, hs]; rfl
    · simp only [sgn, ite_true, UnpackedFloat.sqrt]; rfl
  · rw [unpack_of_isZero hxz]
    simp only [Binary32.sqrt, sqrtWith, hxn, hxz, Bool.false_eq_true, ite_false, ite_true,
      UnpackedFloat.sqrt, bits_pack_zero]
    exact (zero_eq_of_isZero hxz).symm
  · have hs : signBit x = true := by simpa [hxn, hxi, hxz] using h
    rw [unpack_neg_finite_sqrt hxf hxz hs]
    simp [Binary32.sqrt, sqrtWith, hxn, hxz, hs]
    rfl

end Float32ModelBridge
