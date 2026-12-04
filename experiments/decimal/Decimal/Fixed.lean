import FixedPoint.Format
import Decimal.Digits

/-!
# Decimal fixed-point: scale, rounding and overflow

A decimal fixed-point format has a width `w` (the bits of the stored signed word) and a scale
`s`. A value of the format is an integer `n` with `-2^(w-1) ≤ n ≤ 2^(w-1) - 1`, which denotes
the rational `n / 10^s`. The scale is part of the format (the type), not of the value: every
value of one format has the same scale, as in SQL `NUMERIC(p, s)`.

Lean core (v4.19.0) has no rational type with order lemmas, so a statement about the values is
written with the powers of ten multiplied out: `|q / 10^s - (a / 10^s) · (b / 10^s)| ≤ ½ · 10^-s`
becomes `2 · |a · b - q · 10^s| ≤ 10^s`.

Reused from `experiments/fixed-point` (binary fixed-point): the rounded integer quotient
`FixedPoint.divRound`, which is stated for a general positive divisor and not only for `2^f`,
with its modes (`floor`, `trunc`, `nearestEven`) and theorems (`divRound_err`,
`divRound_err_lt`, `divRound_exact`, `divRound_nearestEven_tie`); and the range and the checked
overflow policy of a signed word (`FixedPoint.Format.InRange`, `fit .checked`,
`fit_checked_none`), through the binary format with no fractional bits (`Format.word`).

**Overflow** is explicit: every operation returns `Option Int`, `some` of a value of the format
or `none`, and `none` exactly when the result that the operation specifies is outside
`[-2^(w-1), 2^(w-1) - 1]` (`checked_none_iff`). Nothing wraps or saturates.

**Rounding** happens in two operations only, and each takes its mode as an argument:

* `mul` rounds the exact product, which has scale `2s`, back to scale `s`;
* `rescale` to a smaller scale rounds the quotient by a power of ten.

`add`, `sub`, `rescale` to a larger scale, `ofInt` and the conversions from and to digit lists
do not round: they are exact or fail.
-/

namespace Decimal

open FixedPoint (Mode divRound)

/-- `10^s`. -/
def pow10 (s : Nat) : Nat := 10 ^ s

theorem pow10_pos (s : Nat) : 0 < pow10 s := Nat.pow_pos (by decide)

theorem pow10_add (a b : Nat) : pow10 (a + b) = pow10 a * pow10 b := Nat.pow_add 10 a b

/-- Rounding keeps a quotient between two integers that bound it: if `l ≤ a / d ≤ h` then
`l ≤ divRound m a d ≤ h`, for every mode. This is what turns a bound on an exact result into a
representability bound on the rounded one. -/
theorem divRound_range (m : Mode) (a : Int) {d : Nat} (hd : 0 < d) {l h : Int}
    (hl : l * d ≤ a) (hh : a ≤ h * d) : l ≤ divRound m a d ∧ divRound m a d ≤ h := by
  have e := FixedPoint.divRound_err_lt m a hd
  have hd' : (0 : Int) ≤ d := Int.ofNat_zero_le d
  constructor
  · have h1 : (l - 1) * d < divRound m a d * d := by rw [Int.sub_mul, Int.one_mul]; omega
    have := Int.lt_of_mul_lt_mul_right h1 hd'
    omega
  · have h1 : divRound m a d * d < (h + 1) * d := by rw [Int.add_mul, Int.one_mul]; omega
    have := Int.lt_of_mul_lt_mul_right h1 hd'
    omega

/-- Rounding to nearest, ties to even, is symmetric: the quotient of `-a` is the negation of the
quotient of `a`. A realization may therefore round the magnitude and apply the sign afterwards
(`Decimal.decMul` does); `floor` is not symmetric (`Decimal.mul_ties`). -/
theorem divRound_nearestEven_neg (a : Int) {d : Nat} (hd : 0 < d) :
    divRound .nearestEven (-a) d = -divRound .nearestEven a d := by
  have h1 := FixedPoint.ediv_spec a hd
  have h2 := FixedPoint.ediv_spec (-a) hd
  have hs : (a / d + -a / d) * d = -(a % d + -a % d) := by rw [Int.add_mul]; omega
  have hd' : (0 : Int) ≤ d := Int.ofNat_zero_le d
  have hc : a / d + -a / d = 0 ∨ a / d + -a / d = -1 := by
    rcases Int.lt_trichotomy (a / d + -a / d) (-1) with h | h | h
    · have := Int.mul_le_mul_of_nonneg_right (show a / d + -a / d ≤ -2 by omega) hd'
      omega
    · exact Or.inr h
    · by_cases h' : 0 < a / d + -a / d
      · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a / d + -a / d by omega) hd'
        omega
      · exact Or.inl (by omega)
  simp only [divRound]
  rcases hc with hc | hc
  · rw [hc, Int.zero_mul] at hs
    split <;> split <;> omega
  · rw [hc] at hs
    split <;> split <;> omega

/-- A decimal fixed-point format: the width of the stored signed word and the scale. -/
structure Format where
  width : Nat
  scale : Nat
  deriving Repr, DecidableEq

namespace Format

/-- The stored word: a signed two's complement word of `width` bits, the binary format of
`experiments/fixed-point` with no fractional bits. -/
def word (F : Format) : FixedPoint.Format := ⟨true, F.width, 0⟩

/-- The least value of the format, `-2^(w-1)`. -/
def lo (F : Format) : Int := -(2 : Int) ^ (F.width - 1)

/-- The greatest value of the format, `2^(w-1) - 1`. -/
def hi (F : Format) : Int := (2 : Int) ^ (F.width - 1) - 1

/-- `n` is a value of the format. -/
def InRange (F : Format) (n : Int) : Prop := F.lo ≤ n ∧ n ≤ F.hi

instance (F : Format) (n : Int) : Decidable (F.InRange n) := inferInstanceAs (Decidable (_ ∧ _))

theorem inRange_word (F : Format) (n : Int) : F.InRange n ↔ F.word.InRange n := Iff.rfl

theorem lo_le_zero (F : Format) : F.lo ≤ 0 := by
  have := FixedPoint.Format.two_pow_pos' (F.width - 1)
  simp only [lo]; omega

theorem zero_le_hi (F : Format) : 0 ≤ F.hi := by
  have := FixedPoint.Format.two_pow_pos' (F.width - 1)
  simp only [hi]; omega

/-- The checked overflow policy: `n` if it is a value of the format, and `none` otherwise. -/
def checked (F : Format) (n : Int) : Option Int := F.word.fit .checked n

/-- Overflow is detected exactly: `checked` fails exactly outside the range. -/
theorem checked_none_iff (F : Format) (n : Int) : F.checked n = none ↔ ¬F.InRange n :=
  FixedPoint.Format.fit_checked_none F.word

/-- A checked result is the value itself, and is in the range. -/
theorem checked_some_iff (F : Format) (n v : Int) :
    F.checked n = some v ↔ F.InRange n ∧ v = n := by
  simp only [checked, FixedPoint.Format.fit, InRange]
  constructor
  · intro h
    split at h
    · rename_i hr
      simp only [Option.some.injEq] at h
      exact ⟨hr, h.symm⟩
    · contradiction
  · rintro ⟨hr, rfl⟩
    exact if_pos hr

theorem checked_of_inRange (F : Format) {n : Int} (h : F.InRange n) : F.checked n = some n :=
  (F.checked_some_iff n n).mpr ⟨h, rfl⟩

/-! ## Addition and subtraction: exact or fail -/

/-- The sum. Both operands and the result have the scale `s`, so the integer sum is the sum of
the values: `(a + b) / 10^s = a / 10^s + b / 10^s`. -/
def add (F : Format) (a b : Int) : Option Int := F.checked (a + b)

/-- The difference, as `add`. -/
def sub (F : Format) (a b : Int) : Option Int := F.checked (a - b)

/-- The sum is exact whenever the true sum is representable, `-2^(w-1) ≤ a + b ≤ 2^(w-1) - 1`. -/
theorem add_exact (F : Format) {a b : Int} (h : F.InRange (a + b)) : F.add a b = some (a + b) :=
  F.checked_of_inRange h

/-- Addition fails exactly when the true sum is not representable. -/
theorem add_none_iff (F : Format) (a b : Int) : F.add a b = none ↔ ¬F.InRange (a + b) :=
  F.checked_none_iff _

/-- A result of addition is the true sum: there is no rounding. -/
theorem add_some (F : Format) {a b v : Int} (h : F.add a b = some v) :
    v = a + b ∧ F.InRange v := by
  obtain ⟨hr, rfl⟩ := (F.checked_some_iff _ _).mp h
  exact ⟨rfl, hr⟩

theorem sub_exact (F : Format) {a b : Int} (h : F.InRange (a - b)) : F.sub a b = some (a - b) :=
  F.checked_of_inRange h

theorem sub_none_iff (F : Format) (a b : Int) : F.sub a b = none ↔ ¬F.InRange (a - b) :=
  F.checked_none_iff _

theorem sub_some (F : Format) {a b v : Int} (h : F.sub a b = some v) :
    v = a - b ∧ F.InRange v := by
  obtain ⟨hr, rfl⟩ := (F.checked_some_iff _ _).mp h
  exact ⟨rfl, hr⟩

/-! ## Multiplication: one rounding -/

/-- The product: the exact product `a · b` has the scale `2s`; it is divided by `10^s` with the
rounding `m`, and the rounded quotient is checked against the range. -/
def mul (F : Format) (m : Mode) (a b : Int) : Option Int :=
  F.checked (divRound m (a * b) (pow10 F.scale))

/-- A product is correctly rounded: it is `divRound m (a · b) 10^s`, a value of the format, and
`|q / 10^s - (a / 10^s) · (b / 10^s)|` is at most `½ · 10^-s` for `nearestEven` and `10^-s` for
`floor` and `trunc`, written `2 · |a · b - q · 10^s| ≤ h · 10^s`. For every pair of operands,
with no condition on them. -/
theorem mul_some (F : Format) (m : Mode) {a b q : Int} (h : F.mul m a b = some q) :
    q = divRound m (a * b) (pow10 F.scale) ∧ F.InRange q ∧
      2 * (a * b - q * pow10 F.scale).natAbs ≤ m.halves * pow10 F.scale := by
  obtain ⟨hr, rfl⟩ := (F.checked_some_iff _ _).mp h
  exact ⟨rfl, hr, FixedPoint.divRound_err m _ (pow10_pos _)⟩

/-- Multiplication fails exactly when the rounded product is not representable. -/
theorem mul_none_iff (F : Format) (m : Mode) (a b : Int) :
    F.mul m a b = none ↔ ¬F.InRange (divRound m (a * b) (pow10 F.scale)) :=
  F.checked_none_iff _

/-- The representability bound of the product: if the exact product is within the range,
`-2^(w-1) · 10^s ≤ a · b ≤ (2^(w-1) - 1) · 10^s`, the multiplication succeeds, with every
mode. -/
theorem mul_of_bound (F : Format) (m : Mode) {a b : Int}
    (hl : F.lo * pow10 F.scale ≤ a * b) (hh : a * b ≤ F.hi * pow10 F.scale) :
    F.mul m a b = some (divRound m (a * b) (pow10 F.scale)) :=
  F.checked_of_inRange (divRound_range m _ (pow10_pos _) hl hh)

/-- A product that needs no rounding (`10^s` divides `a · b`) is exact, with every mode. -/
theorem mul_exact (F : Format) (m : Mode) {a b q : Int} (h : F.mul m a b = some q)
    (hdvd : (pow10 F.scale : Int) ∣ a * b) : q * pow10 F.scale = a * b := by
  rw [(F.mul_some m h).1]
  exact FixedPoint.divRound_exact m (pow10_pos _) hdvd

/-- On a tie (the exact product halfway between two values), `nearestEven` returns the even
one. -/
theorem mul_tie_even (F : Format) {a b q : Int} (h : F.mul .nearestEven a b = some q)
    (htie : 2 * (a * b - q * pow10 F.scale) = pow10 F.scale ∨
      2 * (a * b - q * pow10 F.scale) = -(pow10 F.scale : Int)) : q % 2 = 0 := by
  rw [(F.mul_some _ h).1] at htie ⊢
  exact FixedPoint.divRound_nearestEven_tie _ (pow10_pos _) htie

/-! ## Rescaling between scales -/

/-- The value `n` of scale `s` as a value of the format `G`: multiplied by `10^(s' - s)` when
the scale grows (exact), divided by `10^(s - s')` with the rounding `m` when it shrinks. -/
def rescale (s : Nat) (G : Format) (m : Mode) (n : Int) : Option Int :=
  if s ≤ G.scale then G.checked (n * pow10 (G.scale - s))
  else G.checked (divRound m n (pow10 (s - G.scale)))

/-- Rescaling to a larger scale is exact, `v / 10^s' = n / 10^s`, written
`v · 10^s = n · 10^s'`; the mode is not used. -/
theorem rescale_up (s : Nat) (G : Format) (m : Mode) {n v : Int} (hs : s ≤ G.scale)
    (h : rescale s G m n = some v) :
    v = n * pow10 (G.scale - s) ∧ G.InRange v ∧ v * pow10 s = n * pow10 G.scale := by
  rw [rescale, if_pos hs] at h
  obtain ⟨hr, rfl⟩ := (G.checked_some_iff _ _).mp h
  refine ⟨rfl, hr, ?_⟩
  have hp : pow10 G.scale = pow10 (G.scale - s) * pow10 s := by
    rw [← pow10_add, Nat.sub_add_cancel hs]
  rw [hp, Int.natCast_mul, Int.mul_assoc]

/-- Rescaling to a larger scale fails exactly when `n · 10^(s' - s)` is not representable. -/
theorem rescale_up_none_iff (s : Nat) (G : Format) (m : Mode) (n : Int) (hs : s ≤ G.scale) :
    rescale s G m n = none ↔ ¬G.InRange (n * pow10 (G.scale - s)) := by
  rw [rescale, if_pos hs]; exact G.checked_none_iff _

/-- Rescaling to a smaller scale rounds once: `|v / 10^s' - n / 10^s|` is at most `½ · 10^-s'`
for `nearestEven` and `10^-s'` for the directed modes, written with `d = 10^(s - s')` as
`2 · |n - v · d| ≤ h · d`. -/
theorem rescale_down (s : Nat) (G : Format) (m : Mode) {n v : Int} (hs : G.scale < s)
    (h : rescale s G m n = some v) :
    v = divRound m n (pow10 (s - G.scale)) ∧ G.InRange v ∧
      2 * (n - v * pow10 (s - G.scale)).natAbs ≤ m.halves * pow10 (s - G.scale) := by
  rw [rescale, if_neg (by omega)] at h
  obtain ⟨hr, rfl⟩ := (G.checked_some_iff _ _).mp h
  exact ⟨rfl, hr, FixedPoint.divRound_err m _ (pow10_pos _)⟩

/-- Rescaling a value of the range of `G` to a smaller scale never fails: the rounded quotient
is no larger in magnitude than `n`. -/
theorem rescale_down_total (s : Nat) (G : Format) (m : Mode) {n : Int} (hs : G.scale < s)
    (hn : G.InRange n) : rescale s G m n = some (divRound m n (pow10 (s - G.scale))) := by
  rw [rescale, if_neg (by omega)]
  apply G.checked_of_inRange
  have hd := pow10_pos (s - G.scale)
  have hlo := G.lo_le_zero
  have hhi := G.zero_le_hi
  have h1 : G.lo * (pow10 (s - G.scale) : Int) ≤ G.lo * 1 :=
    Int.mul_le_mul_of_nonpos_left hlo (by omega)
  have h2 : G.hi * 1 ≤ G.hi * (pow10 (s - G.scale) : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hhi
  exact divRound_range m n hd (by have := hn.1; omega) (by have := hn.2; omega)

/-! ## Conversions from integers and from and to digit lists: exact or fail -/

/-- The integer `i` as a value of the format: `i · 10^s`. -/
def ofInt (F : Format) (i : Int) : Option Int := F.checked (i * pow10 F.scale)

/-- The conversion from an integer is exact, `v / 10^s = i`, and fails exactly when
`i · 10^s` is not representable. -/
theorem ofInt_some (F : Format) {i v : Int} (h : F.ofInt i = some v) :
    v = i * pow10 F.scale ∧ F.InRange v := by
  obtain ⟨hr, rfl⟩ := (F.checked_some_iff _ _).mp h
  exact ⟨rfl, hr⟩

theorem ofInt_none_iff (F : Format) (i : Int) :
    F.ofInt i = none ↔ ¬F.InRange (i * pow10 F.scale) := F.checked_none_iff _

/-- The signed number of a sign and a digit list (least significant digit first). -/
def numeralValue (neg : Bool) (ds : List Nat) : Int :=
  if neg then -(ofDigits ds : Int) else ofDigits ds

/-- The decimal numeral `±d_k ... d_s . d_(s-1) ... d_0` as a value of the format: the digits
are read as an integer, and the decimal point is `s` digits from the right. -/
def ofNumeral (F : Format) (neg : Bool) (ds : List Nat) : Option Int :=
  F.checked (numeralValue neg ds)

/-- The numeral of a value: its sign and the digits of its magnitude. -/
def toNumeral (n : Int) : Bool × List Nat := (decide (n < 0), digits n.natAbs)

/-- Reading the numeral of `n` gives `n`. -/
theorem numeralValue_toNumeral (n : Int) :
    numeralValue (toNumeral n).1 (toNumeral n).2 = n := by
  simp only [numeralValue, toNumeral, ofDigits_digits]
  by_cases h : n < 0
  · simp only [h, decide_true, if_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega

/-- Printing a value of the format and reading the numeral back gives the same value. -/
theorem ofNumeral_toNumeral (F : Format) {n : Int} (h : F.InRange n) :
    F.ofNumeral (toNumeral n).1 (toNumeral n).2 = some n := by
  rw [ofNumeral, numeralValue_toNumeral]
  exact F.checked_of_inRange h

/-- Every numeral of at most `k` digits with `10^k ≤ 2^(w-1)` is read exactly: the value is
the number written, with no rounding. For `w = 32`, `k = 9`. -/
theorem ofNumeral_exact (F : Format) (neg : Bool) (ds : List Nat) (hd : ∀ d ∈ ds, d < 10)
    (hk : (10 : Int) ^ ds.length ≤ 2 ^ (F.width - 1)) :
    F.ofNumeral neg ds = some (numeralValue neg ds) := by
  apply F.checked_of_inRange
  have h1 : ((ofDigits ds : Nat) : Int) < 10 ^ ds.length := by
    have := ofDigits_lt ds hd
    have h2 : ((10 ^ ds.length : Nat) : Int) = 10 ^ ds.length := by rw [Int.natCast_pow]; rfl
    omega
  simp only [InRange, lo, hi, numeralValue]
  split <;> constructor <;> omega

end Format

end Decimal
