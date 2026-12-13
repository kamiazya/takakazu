/-!
# Rounding an integer quotient

Every rounding of fixed-point arithmetic is the rounding of an integer quotient `a / d` with
`d > 0`: encoding a rational `a / d` with `f` fractional bits rounds `a · 2^f / d`, and
rescaling a value with `f` fractional bits to `g < f` rounds `n / 2^(f - g)`. `divRound m a d`
is that quotient rounded by the mode `m`:

* `floor`: toward −∞ (`Int.ediv`, which is the floor for `d > 0`);
* `trunc`: toward zero;
* `nearestEven`: to the nearest integer, ties to the even one.

`divRound_err` bounds the error of every mode by one statement: `2 · |a − q · d| ≤ h · d`
with `h = m.halves`, which is `1` for `nearestEven` (half a unit) and `2` for the directed
modes (one unit). Dividing by `d`, `|a / d − q| ≤ h / 2`.

The module uses Lean core only. A search of Lean core (v4.19.0) found integer division with
these roundings (`Int.ediv`, `Int.tdiv`) but no round-to-nearest-even quotient and no rational
type with order lemmas (a rational type is in Batteries and mathlib), so statements about
rationals are written with the denominators multiplied out.
-/

namespace FixedPoint

/-- A rounding mode. -/
inductive Mode where
  /-- Toward −∞. -/
  | floor
  /-- Toward zero. -/
  | trunc
  /-- To the nearest integer, ties to the even one. -/
  | nearestEven
  deriving Repr, DecidableEq

/-- The error bound of a mode in halves of a unit: `1` for `nearestEven`, `2` for the directed
modes. -/
def Mode.halves : Mode → Nat
  | .nearestEven => 1
  | _ => 2

/-- `a / d` rounded by the mode, for `d > 0` (for `d = 0` the value is `0` or `a`'s quotient by
`0`, which no theorem uses). -/
def divRound (m : Mode) (a : Int) (d : Nat) : Int :=
  match m with
  | .floor => a / d
  | .trunc => if 0 ≤ a then a / d else -((-a) / d)
  | .nearestEven =>
    if (d : Int) < 2 * (a % d) ∨ (2 * (a % d) = d ∧ a / d % 2 = 1) then a / d + 1 else a / d

/-- Floor division by a positive `d`: `a = q · d + r` with `0 ≤ r < d`. -/
theorem ediv_spec (a : Int) {d : Nat} (hd : 0 < d) :
    a = a / d * d + a % d ∧ 0 ≤ a % d ∧ a % d < d := by
  have h1 := Int.ediv_mul_add_emod a d
  have h2 := Int.emod_nonneg a (b := d) (by omega)
  have h3 := Int.emod_lt_of_pos a (b := d) (by omega)
  omega

/-- `floor` is the floor: `q · d ≤ a < (q + 1) · d`. -/
theorem divRound_floor_spec (a : Int) {d : Nat} (hd : 0 < d) :
    divRound .floor a d * d ≤ a ∧ a < divRound .floor a d * d + d := by
  have := ediv_spec a hd
  simp only [divRound]
  omega

/-- `trunc` rounds toward zero: the result has the sign of `a` (or is zero) and its magnitude
is at most that of `a`, and it is within one unit. -/
theorem divRound_trunc_spec (a : Int) {d : Nat} (hd : 0 < d) :
    (0 ≤ a → 0 ≤ divRound .trunc a d * d ∧ divRound .trunc a d * d ≤ a) ∧
      (a < 0 → a ≤ divRound .trunc a d * d ∧ divRound .trunc a d * d ≤ 0) := by
  have h1 := ediv_spec a hd
  have h2 := ediv_spec (-a) hd
  simp only [divRound]
  constructor
  · intro ha
    rw [if_pos ha]
    have := Int.mul_nonneg (Int.ediv_nonneg ha (Int.ofNat_zero_le d)) (Int.ofNat_zero_le d)
    constructor <;> omega
  · intro ha
    rw [if_neg (by omega), Int.neg_mul]
    have := Int.mul_nonneg (Int.ediv_nonneg (a := -a) (by omega) (Int.ofNat_zero_le d))
      (Int.ofNat_zero_le d)
    constructor <;> omega

/-- The error of every mode: `2 · |a − q · d| ≤ h · d`, that is, `|a / d − q|` is at most half a
unit for `nearestEven` and one unit for `floor` and `trunc`. -/
theorem divRound_err (m : Mode) (a : Int) {d : Nat} (hd : 0 < d) :
    2 * (a - divRound m a d * d).natAbs ≤ m.halves * d := by
  have h1 := ediv_spec a hd
  cases m with
  | floor => simp only [divRound, Mode.halves]; omega
  | trunc =>
    have h2 := ediv_spec (-a) hd
    simp only [divRound, Mode.halves]
    split
    · omega
    · rw [Int.neg_mul]; omega
  | nearestEven =>
    simp only [divRound, Mode.halves]
    split
    · rw [Int.add_mul, Int.one_mul]; omega
    · omega

/-- The directed modes are within one unit, strictly: `|a − q · d| < d`. -/
theorem divRound_err_lt (m : Mode) (a : Int) {d : Nat} (hd : 0 < d) :
    (a - divRound m a d * d).natAbs < d := by
  have h1 := ediv_spec a hd
  cases m with
  | floor => simp only [divRound]; omega
  | trunc =>
    have h2 := ediv_spec (-a) hd
    simp only [divRound]
    split
    · omega
    · rw [Int.neg_mul]; omega
  | nearestEven =>
    simp only [divRound]
    split
    · rw [Int.add_mul, Int.one_mul]; omega
    · omega

/-- On a tie (`a / d` exactly halfway between two integers), `nearestEven` returns the even
one. -/
theorem divRound_nearestEven_tie (a : Int) {d : Nat} (hd : 0 < d)
    (htie : 2 * (a - divRound .nearestEven a d * d) = d ∨
      2 * (a - divRound .nearestEven a d * d) = -(d : Int)) :
    divRound .nearestEven a d % 2 = 0 := by
  have h1 := ediv_spec a hd
  have h2 := Int.emod_two_eq (a / d)
  simp only [divRound] at htie ⊢
  split at htie <;> rename_i h
  · rw [if_pos h]
    rw [Int.add_mul, Int.one_mul] at htie
    have : 2 * (a % d) = d := by omega
    have h3 : a / d % 2 = 1 := by omega
    omega
  · rw [if_neg h]
    omega

/-- A multiple of `d` is divided exactly by every mode. -/
theorem divRound_exact (m : Mode) {a : Int} {d : Nat} (hd : 0 < d) (hdvd : (d : Int) ∣ a) :
    divRound m a d * d = a := by
  have h0 : a % d = 0 := Int.emod_eq_zero_of_dvd hdvd
  have h1 := ediv_spec a hd
  cases m with
  | floor => simp only [divRound]; omega
  | trunc =>
    have h2 := ediv_spec (-a) hd
    have h3 : (-a) % d = 0 := Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr hdvd)
    simp only [divRound]
    split
    · omega
    · rw [Int.neg_mul]; omega
  | nearestEven =>
    simp only [divRound]
    rw [if_neg (by omega)]
    omega

end FixedPoint
