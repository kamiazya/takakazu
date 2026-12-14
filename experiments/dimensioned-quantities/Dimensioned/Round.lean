import Dimensioned.Quantity
import FixedPoint.Round

/-!
# Conversion in a finite representation: the numerical error and its scope

`convert` is exact on rationals. Code holds magnitudes in a finite representation, where a
conversion may round. This module covers one representation, integer magnitudes (a count of
units, as in fixed point), and states its scope.

A conversion from `u` to `v` whose ratio of scales is `p / q` (`u.scale * q = v.scale * p`, the
condition the checker of `Dimensioned.Expr` verifies for a written factor) takes the integer
magnitude `n` to the rational `n * p / q` (`convert_int`). `convRound mode n p q` rounds that
quotient by a mode of `FixedPoint.divRound` (floor, toward zero, or nearest-even; reused from
`experiments/fixed-point`). `convRound_spec` states the error: the result differs from the
exact converted magnitude by `r / q` for an integer `r` with `2 |r| ≤ h · q`, that is, by at
most half a unit of `v` for nearest-even and one unit for the directed modes. `convRound_exact`:
no error when `q` divides `n * p` (in particular `q = 1`, a conversion to a finer unit).

Scope. The statements above are about unbounded integers. In a 32-bit word the product
`n * p` wraps: `convU32_floor` shows that `(n * p) / q` computed on `u32` words is the floor
conversion whenever `0 < q` and `n * p < 2^32`, and `convU32_overflow` gives a magnitude outside that scope
where the word computation returns another value. Rounding is not invertible
(`round_trip_loses`). Nothing here is about binary32: the error of a conversion performed in
`f32` is not proven in this experiment.
-/

namespace Dimensioned

open FixedPoint

/-- The exact conversion of an integer magnitude: `n * p / q`. -/
theorem convert_int (u v : MUnit) (p q : Nat) (hq : q ≠ 0)
    (h : u.scale * Q.ofNat q = v.scale * Q.ofNat p) (n : Int) :
    convert u v (Q.ofInt n) = Q.ofInt (n * p) / Q.ofNat q := by
  have hv := Q.inv_eq_of_cross u.scale_ne v.scale_ne (Q.ofNat_ne_zero hq) h
  unfold convert
  rw [Q.div_eq_mul_inv, hv, Q.div_eq_mul_inv, Q.ofInt_mul]
  show Q.ofInt n * u.scale * (u.scale⁻¹ * Q.ofNat p * (Q.ofNat q)⁻¹) =
    Q.ofInt n * Q.ofNat p * (Q.ofNat q)⁻¹
  calc Q.ofInt n * u.scale * (u.scale⁻¹ * Q.ofNat p * (Q.ofNat q)⁻¹)
      = Q.ofInt n * Q.ofNat p * (Q.ofNat q)⁻¹ * (u.scale * u.scale⁻¹) := by ac_rfl
    _ = Q.ofInt n * Q.ofNat p * (Q.ofNat q)⁻¹ := by rw [Q.mul_inv_cancel u.scale_ne, Q.mul_one]

/-- The conversion of the integer magnitude `n` by the factor `p / q`, rounded by `mode`. -/
def convRound (mode : Mode) (n : Int) (p q : Nat) : Int := divRound mode (n * p) q

/-- The error of the rounded conversion, on integers: `2 · |n · p − c · q| ≤ h · q`. -/
theorem convRound_err (mode : Mode) (n : Int) (p : Nat) {q : Nat} (hq : 0 < q) :
    2 * (n * p - convRound mode n p q * q).natAbs ≤ mode.halves * q :=
  divRound_err mode (n * p) hq

/-- **The rounded conversion against the exact one**: for units `u`, `v` whose ratio of scales
is `p / q`, the rounded integer magnitude plus `r / q` is the exact converted magnitude, for an
integer `r` with `2 |r| ≤ h · q` (`h = 1` for nearest-even, `2` for floor and toward zero). -/
theorem convRound_spec (mode : Mode) (u v : MUnit) (p q : Nat) (hq : 0 < q)
    (h : u.scale * Q.ofNat q = v.scale * Q.ofNat p) (n : Int) :
    ∃ r : Int, 2 * r.natAbs ≤ mode.halves * q ∧
      Q.ofInt (convRound mode n p q) + Q.ofInt r / Q.ofNat q = convert u v (Q.ofInt n) := by
  refine ⟨n * p - convRound mode n p q * q, convRound_err mode n p hq, ?_⟩
  rw [convert_int u v p q (by omega) h, Q.ofInt_add_div _ _ (by omega)]
  congr 2
  omega

/-- No error when `q` divides `n * p`. -/
theorem convRound_exact (mode : Mode) (n : Int) (p : Nat) {q : Nat} (hq : 0 < q)
    (hdvd : (q : Int) ∣ n * p) : convRound mode n p q * q = n * p :=
  divRound_exact mode hq hdvd

/-- 1499 nm is 1 µm to the nearest µm, within half a µm of the exact 1.499 µm. -/
example : convRound .nearestEven 1499 1 1000 = 1 := by decide

/-- Rounding is not invertible: 1499 nm → 1 µm → 1000 nm. -/
theorem round_trip_loses :
    convRound .nearestEven (convRound .nearestEven 1499 1 1000) 1000 1 = 1000 := by decide

/-- **Scope of the word computation**: on `u32` words, `(n * p) / q` is the floor conversion
when the product does not wrap, for a divisor `0 < q`. (The proof does not use `0 < q`: Lean's
`x / 0 = 0` makes the equation hold for `q = 0` too, where a `u32` division in Rust panics, so
that case is left out of the statement.) -/
theorem convU32_floor (n p q : Nat) (_hq : 0 < q) (hq32 : q < 2 ^ 32) (h : n * p < 2 ^ 32) :
    ((BitVec.ofNat 32 n * BitVec.ofNat 32 p) / BitVec.ofNat 32 q).toNat =
      (convRound .floor n p q).toNat := by
  have hmul : (BitVec.ofNat 32 n * BitVec.ofNat 32 p).toNat = n * p := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod,
      Nat.mod_eq_of_lt h]
  rw [BitVec.toNat_udiv, hmul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq32]
  simp only [convRound, divRound]
  have e : (n : Int) * (p : Int) / (q : Int) = ((n * p / q : Nat) : Int) := by
    first
      | rw [Int.natCast_ediv, Int.natCast_mul]
      | rw [Int.ofNat_ediv, Int.natCast_mul]
      | rfl
  rw [e]
  try (first | rfl | omega | simp)

/-- Outside that scope the word computation is wrong: 5 000 000 µm to nm (`p = 1000`). -/
theorem convU32_overflow :
    ((BitVec.ofNat 32 5000000 * BitVec.ofNat 32 1000) / BitVec.ofNat 32 1).toNat ≠
      (convRound .floor 5000000 1000 1).toNat := by decide

end Dimensioned
