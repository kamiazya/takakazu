import BinaryFormat.Encoding
import BinaryFormat.Ops

/-!
# The laws of a format, proven once and instantiated

`Laws F` collects the theorems of `BinaryFormat.Round`, `BinaryFormat.Encoding` and
`BinaryFormat.Ops` as one statement about a format `F`. `laws` proves it for every valid
format, from those theorems; `binary16_laws`, `binary32_laws` and `binary64_laws` are that one
proof applied to three formats, the only new fact about each being that it is valid, which the
kernel decides.
-/

namespace BinaryFormat

/-- What is proven of every valid format. Magnitudes are in units; `p / q` is the exact value
in units, and inequalities between fractions are multiplied out. -/
structure Laws (F : Format) : Prop where
  /-- Rounding gives a value of the format. -/
  round_canonical : ∀ mode neg p q, Canonical F (round F mode neg p q)
  /-- Without overflow the result is the value rounded with an unbounded exponent. -/
  round_of_not_overflows : ∀ mode neg p q, ¬ Overflows F mode neg p q →
    ∃ m e, round F mode neg p q = .fin neg m e ∧ m * 2 ^ e = roundUnits F mode neg p q
  /-- On overflow the result is the infinity or the largest finite value of the direction. -/
  round_of_overflows : ∀ mode neg p q, Overflows F mode neg p q →
    round F mode neg p q = overflow F mode neg
  /-- roundTiesToEven is within half a unit in the last place. -/
  nearest_half_ulp : ∀ neg p q, 0 < q →
    2 * (roundUnits F .nearestEven neg p q * q) ≤ 2 * p + 2 ^ ulpExp F p q * q ∧
      2 * p ≤ 2 * (roundUnits F .nearestEven neg p q * q) + 2 ^ ulpExp F p q * q
  /-- A tie under roundTiesToEven gives an even significand. -/
  nearest_tie_even : ∀ neg p q, 2 * (p % (q * 2 ^ ulpExp F p q)) = q * 2 ^ ulpExp F p q →
    roundSig F .nearestEven neg p q % 2 = 0 ∧
      ∀ s m e, round F .nearestEven neg p q = .fin s m e → m % 2 = 0
  /-- Every direction is strictly within one unit in the last place. -/
  within_ulp : ∀ mode neg p q, 0 < q →
    roundUnits F mode neg p q * q < p + 2 ^ ulpExp F p q * q ∧
      p < roundUnits F mode neg p q * q + 2 ^ ulpExp F p q * q
  /-- roundTowardZero does not increase the magnitude. -/
  towardZero_le : ∀ neg p q, roundUnits F .towardZero neg p q * q ≤ p
  /-- roundTowardNegative is at most the exact value, for either sign. -/
  towardNegative_le : ∀ p q, 0 < q →
    roundUnits F .towardNegative false p q * q ≤ p ∧
      p ≤ roundUnits F .towardNegative true p q * q
  /-- roundTowardPositive is at least the exact value, for either sign. -/
  towardPositive_ge : ∀ p q, 0 < q →
    p ≤ roundUnits F .towardPositive false p q * q ∧
      roundUnits F .towardPositive true p q * q ≤ p
  /-- A value of the format rounds to itself in every direction. -/
  round_exact : ∀ mode s m e, Canonical F (.fin s m e) → ∀ q, 0 < q →
    round F mode s (m * 2 ^ e * q) q = .fin s m e
  /-- A result is exact exactly for a value of the format. -/
  round_exact_iff : ∀ mode neg p q, 0 < q →
    ((∃ m e, round F mode neg p q = .fin neg m e ∧ m * 2 ^ e * q = p) ↔
      ∃ m e, Canonical F (.fin neg m e) ∧ m * 2 ^ e * q = p)
  /-- Rounding depends only on the value of the fraction. -/
  round_mul_right : ∀ mode neg p q a, 0 < a →
    round F mode neg (p * a) (q * a) = round F mode neg p q
  /-- Rounding is monotone in the magnitude, overflow included. -/
  round_mono : ∀ mode neg p₁ q₁ p₂ q₂, 0 < q₁ → 0 < q₂ → p₁ * q₂ ≤ p₂ * q₁ →
    (round F mode neg p₁ q₁).magLe (round F mode neg p₂ q₂)
  /-- Rounding `-x` is the negation of rounding `x` in the opposite direction. -/
  round_neg : ∀ mode neg p q, round F mode (!neg) p q = (round F mode.opp neg p q).neg
  /-- A decoded pattern is a value of the format. -/
  decode_canonical : ∀ x, Canonical F (decode F x)
  /-- A value of the format comes back from its encoding. -/
  decode_encode : ∀ v, Canonical F v → decode F (encode F v) = v
  /-- A pattern that is not a NaN comes back from its value. -/
  encode_decode : ∀ x, x < 2 ^ F.width → decode F x ≠ .nan → encode F (decode F x) = x
  /-- The operations give values of the format. -/
  ops_canonical : ∀ mode x y, Canonical F (add F mode x y) ∧ Canonical F (sub F mode x y) ∧
    Canonical F (mul F mode x y) ∧ Canonical F (div F mode x y)
  /-- A conversion from any format gives a value of the format. -/
  convert_canonical : ∀ (G : Format) mode x, Canonical F (convert G F mode x)

/-- **Every valid format satisfies the laws.** -/
theorem laws (F : Format) (hF : F.Valid) : Laws F :=
  have hprec : 1 ≤ F.prec := Nat.le_trans (by decide) hF.1
  { round_canonical := round_canonical F hprec
    round_of_not_overflows := round_of_not_overflows F hprec
    round_of_overflows := round_of_overflows F hprec
    nearest_half_ulp := roundUnits_nearest F
    nearest_tie_even := fun neg p q h => ⟨roundSig_tie_even F neg p q h,
      fun _ _ _ hr => round_tie_even F hF.1 neg p q h hr⟩
    within_ulp := roundUnits_within F
    towardZero_le := roundUnits_towardZero F
    towardNegative_le := roundUnits_towardNegative F
    towardPositive_ge := roundUnits_towardPositive F
    round_exact := fun mode _ _ _ hc q hq => round_exact F mode hc q hq
    round_exact_iff := round_exact_iff F hprec
    round_mul_right := round_mul_right F
    round_mono := fun mode neg _ _ _ _ h₁ h₂ h => round_mono F hprec mode neg h₁ h₂ h
    round_neg := round_neg F
    decode_canonical := decode_canonical F hF
    decode_encode := decode_encode F hF
    encode_decode := fun _ hx h => encode_decode F hprec hx h
    ops_canonical := fun mode x y => ⟨add_canonical F hprec mode x y,
      sub_canonical F hprec mode x y, mul_canonical F hprec mode x y,
      div_canonical F hprec mode x y⟩
    convert_canonical := fun G mode x => convert_canonical G F hprec mode x }

theorem binary16_laws : Laws binary16 := laws binary16 (by decide)

theorem binary32_laws : Laws binary32 := laws binary32 (by decide)

theorem binary64_laws : Laws binary64 := laws binary64 (by decide)

end BinaryFormat
