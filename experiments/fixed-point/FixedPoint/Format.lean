import FixedPoint.Round

/-!
# Fixed-point formats: interpretation, overflow policies, add, multiply and rescale

A format has a signedness, a width `w` (the number of bits of the stored word) and a number `f`
of fractional bits. A value of the format is an integer `n` in its range, which denotes the
rational `n · 2^-f`:

* signed: `-2^(w-1) ≤ n ≤ 2^(w-1) - 1`, stored as the `w`-bit two's complement word of `n`;
* unsigned: `0 ≤ n ≤ 2^w - 1`, stored as the `w`-bit binary word of `n`.

The integer bits of a format are `w - f` (unsigned) or `w - 1 - f` (signed); they can be
negative, and the format is written `Q(int).(f)` in the README. A statement about the rational
values is written with the powers of two multiplied out: `|n · 2^-f - a / d| ≤ e` becomes
`|n · d - a · 2^f| ≤ e · d · 2^f`.

Overflow policies (after `experiments/overflow-policy`, which proves them for the 32-bit sum):
`wrapping` reduces modulo `2^w` into the range (what the stored word holds,
`decode_word`), `saturating` clamps to the nearest end of the range, and `checked` fails
(`none`) outside the range. Inside the range all three return the value (`fit_of_inRange`).

The operations: `add` and `sub` on one format are exact when the result is in range
(`add_exact`, `sub_exact`); `mul` forms the exact product, which has `2f` fractional bits and
fits in a format of width `2w` (`mul_wide`), and rounds it back to `f` fractional bits by a
mode, with an error of at most one rounding at the result's scale (`mul_err`); `rescale`
converts between formats, exactly when the target has at least as many fractional and integer
bits (`rescale_widen`), and with one rounding when it has fewer fractional bits
(`rescale_narrow`).
-/

namespace FixedPoint

/-- A binary fixed-point format: signedness, width of the stored word, fractional bits. -/
structure Format where
  signed : Bool
  width : Nat
  frac : Nat
  deriving Repr, DecidableEq

/-- How a value outside the range of a format is handled. -/
inductive Overflow where
  /-- Reduce modulo `2^w` into the range, as the stored word does. -/
  | wrapping
  /-- Clamp to the nearest end of the range. -/
  | saturating
  /-- Fail. -/
  | checked
  deriving Repr, DecidableEq

namespace Format

/-- The least value of the format. -/
def lo (F : Format) : Int := if F.signed then -(2 : Int) ^ (F.width - 1) else 0

/-- The greatest value of the format. -/
def hi (F : Format) : Int := if F.signed then (2 : Int) ^ (F.width - 1) - 1 else (2 : Int) ^ F.width - 1

/-- `n` is a value of the format. -/
def InRange (F : Format) (n : Int) : Prop := F.lo ≤ n ∧ n ≤ F.hi

instance (F : Format) (n : Int) : Decidable (F.InRange n) := inferInstanceAs (Decidable (_ ∧ _))

/-- The stored word of `n`: its `w`-bit two's complement word (or binary word, for an unsigned
`n`). -/
def word (F : Format) (n : Int) : BitVec F.width := BitVec.ofInt F.width n

/-- The value that a stored word holds. -/
def decode (F : Format) (b : BitVec F.width) : Int := if F.signed then b.toInt else b.toNat

/-- `n` reduced modulo `2^w` into the range. -/
def wrap (F : Format) (n : Int) : Int :=
  if F.signed then n.bmod (2 ^ F.width) else n % ((2 ^ F.width : Nat) : Int)

/-- `n` clamped to the range. -/
def saturate (F : Format) (n : Int) : Int := if n < F.lo then F.lo else if F.hi < n then F.hi else n

/-- `n` as a value of the format, under an overflow policy. -/
def fit (F : Format) : Overflow → Int → Option Int
  | .wrapping, n => some (F.wrap n)
  | .saturating, n => some (F.saturate n)
  | .checked, n => if F.lo ≤ n ∧ n ≤ F.hi then some n else none

theorem cast_two_pow (k : Nat) : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by
  rw [Int.natCast_pow]; rfl

theorem two_pow_pos' (k : Nat) : 0 < (2 : Int) ^ k := by
  rw [← cast_two_pow]; have := Nat.two_pow_pos k; omega

theorem two_pow_add' (a b : Nat) : (2 : Int) ^ (a + b) = 2 ^ a * 2 ^ b := by
  rw [← cast_two_pow, ← cast_two_pow, ← cast_two_pow, Nat.pow_add, Int.natCast_mul]

theorem two_pow_le' {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  rw [← cast_two_pow, ← cast_two_pow]; exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) h)

theorem two_pow_pred {w : Nat} (hw : 0 < w) : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
  have : w = (w - 1) + 1 := by omega
  rw [this, Int.pow_succ, Nat.add_sub_cancel, Int.mul_comm]

theorem lo_le_hi (F : Format) (hw : 0 < F.width) : F.lo ≤ F.hi := by
  have h1 := two_pow_pos' (F.width - 1)
  have h2 := two_pow_pred hw
  simp only [lo, hi]
  split <;> omega

/-! ## Interpretation: the stored word -/

/-- The stored word holds `n` reduced modulo `2^w` into the range: `n` itself in the range
(`decode_word_of_inRange`), and the wrapped value outside it. -/
theorem decode_word (F : Format) (n : Int) : F.decode (F.word n) = F.wrap n := by
  simp only [decode, word, wrap]
  split
  · exact BitVec.toInt_ofInt n
  · rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg]
    exact Int.emod_nonneg _ (by have := Nat.two_pow_pos F.width; omega)

/-- `wrap` is `n` modulo `2^w`: they differ by a multiple of `2^w`. -/
theorem wrap_congr (F : Format) (n : Int) : (F.wrap n - n) % (2 : Int) ^ F.width = 0 := by
  rw [← cast_two_pow]
  simp only [wrap]
  split
  · rw [Int.sub_emod, Int.bmod_emod, Int.sub_self, Int.zero_emod]
  · rw [Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]

/-- A wrapped value is in the range. -/
theorem wrap_inRange (F : Format) (hw : 0 < F.width) (n : Int) : F.InRange (F.wrap n) := by
  have hp := two_pow_pred hw
  have h0 := Nat.two_pow_pos F.width
  simp only [InRange, lo, hi, wrap]
  split
  · have h1 := Int.le_bmod (x := n) h0
    have h2 := Int.bmod_lt (x := n) h0
    have hn : 2 ^ F.width = 2 * 2 ^ (F.width - 1) := by
      have : F.width = (F.width - 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.add_sub_cancel, Nat.mul_comm]
    generalize n.bmod (2 ^ F.width) = B at h1 h2 ⊢
    rw [hn, Int.natCast_mul, cast_two_pow] at h1 h2
    constructor <;> omega
  · have h1 := Int.emod_nonneg n (b := ((2 ^ F.width : Nat) : Int)) (by omega)
    have h2 := Int.emod_lt_of_pos n (b := ((2 ^ F.width : Nat) : Int)) (by omega)
    rw [cast_two_pow] at h1 h2 ⊢
    constructor <;> omega

/-- Inside the range, wrapping changes nothing. -/
theorem wrap_of_inRange (F : Format) (hw : 0 < F.width) {n : Int} (h : F.InRange n) :
    F.wrap n = n := by
  have hp := two_pow_pred hw
  simp only [InRange, lo, hi, wrap] at h ⊢
  split at h
  · rw [if_pos (by assumption)]
    rw [← BitVec.toInt_ofInt]
    exact BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  · rw [if_neg (by assumption)]
    rw [cast_two_pow]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Every stored word holds a value of the range. -/
theorem decode_inRange (F : Format) (hw : 0 < F.width) (b : BitVec F.width) :
    F.InRange (F.decode b) := by
  have : F.decode b = F.wrap (F.decode b) := by
    rw [← decode_word]
    simp only [decode, word]
    split
    · rw [BitVec.ofInt_toInt]
    · rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [this]
  exact wrap_inRange F hw _

/-- The stored word of a value of the range holds that value. -/
theorem decode_word_of_inRange (F : Format) (hw : 0 < F.width) {n : Int} (h : F.InRange n) :
    F.decode (F.word n) = n := by
  rw [decode_word, wrap_of_inRange F hw h]

/-! ## Encoding a rational -/

/-- The integer of the format nearest to the rational `a / d` by the mode: `a · 2^f / d`
rounded. The range is not checked here (`fit` does it). -/
def encode (F : Format) (m : Mode) (a : Int) (d : Nat) : Int := divRound m (a * (2 ^ F.frac : Nat)) d

/-- The encoding error: `|n · 2^-f - a / d|` is at most `2^-(f+1)` for `nearestEven` and
`2^-f` for the directed modes, written `2 · |n · d - a · 2^f| ≤ h · d`. -/
theorem encode_err (F : Format) (m : Mode) (a : Int) {d : Nat} (hd : 0 < d) :
    2 * (F.encode m a d * d - a * (2 ^ F.frac : Nat)).natAbs ≤ m.halves * d := by
  have := divRound_err m (a * (2 ^ F.frac : Nat)) hd
  simp only [encode]
  omega

/-- A value of the format is encoded exactly: the rational `n · 2^-f` (`a = n`, `d = 2^f`) is
encoded as `n` by every mode. With `decode_word_of_inRange`, decoding and encoding are inverse
on the range. -/
theorem encode_exact (F : Format) (m : Mode) (n : Int) : F.encode m n (2 ^ F.frac) = n := by
  have hp : 0 < 2 ^ F.frac := Nat.two_pow_pos F.frac
  have h := divRound_exact m hp (a := n * (2 ^ F.frac : Nat)) (Int.dvd_mul_left _ _)
  simp only [encode]
  exact Int.eq_of_mul_eq_mul_right (by omega) h

/-! ## Overflow policies -/

/-- Every policy returns a value of the range unchanged. -/
theorem fit_of_inRange (F : Format) (hw : 0 < F.width) (p : Overflow) {n : Int}
    (h : F.InRange n) : F.fit p n = some n := by
  cases p with
  | wrapping => simp only [fit, wrap_of_inRange F hw h]
  | saturating =>
    simp only [InRange] at h
    simp only [fit, saturate]
    rw [if_neg (by omega), if_neg (by omega)]
  | checked => simp only [fit]; rw [if_pos (show F.lo ≤ n ∧ n ≤ F.hi from h)]

/-- Every policy returns a value of the range, or fails. -/
theorem fit_inRange (F : Format) (hw : 0 < F.width) (p : Overflow) {n v : Int}
    (h : F.fit p n = some v) : F.InRange v := by
  have hle := lo_le_hi F hw
  cases p with
  | wrapping => simp only [fit, Option.some.injEq] at h; rw [← h]; exact wrap_inRange F hw n
  | saturating =>
    simp only [fit, saturate, Option.some.injEq] at h
    simp only [InRange]
    split at h
    · omega
    · split at h <;> omega
  | checked =>
    simp only [fit] at h
    split at h
    · simp only [Option.some.injEq] at h; rw [← h]; assumption
    · contradiction

/-- `checked` fails exactly outside the range. -/
theorem fit_checked_none (F : Format) {n : Int} : F.fit .checked n = none ↔ ¬F.InRange n := by
  simp only [fit, InRange]
  split <;> simp_all

/-- `saturating` returns the nearer end of the range outside it. -/
theorem fit_saturating_out (F : Format) (hw : 0 < F.width) (n : Int) :
    (F.hi < n → F.fit .saturating n = some F.hi) ∧ (n < F.lo → F.fit .saturating n = some F.lo) := by
  have hle := lo_le_hi F hw
  simp only [fit, saturate]
  constructor
  · intro h; rw [if_neg (by omega), if_pos h]
  · intro h; rw [if_pos h]

/-- `wrapping` returns `n` plus a multiple of `2^w`. -/
theorem fit_wrapping_congr (F : Format) (n : Int) :
    ∃ v, F.fit .wrapping n = some v ∧ (v - n) % (2 : Int) ^ F.width = 0 :=
  ⟨F.wrap n, rfl, wrap_congr F n⟩

/-! ## Add and subtract -/

/-- The sum of two values of the format, under a policy. Both operands and the result have `f`
fractional bits, so the integer sum is the sum of the values: `(x + y) · 2^-f = x · 2^-f +
y · 2^-f`. -/
def add (F : Format) (p : Overflow) (x y : Int) : Option Int := F.fit p (x + y)

/-- The difference, as `add`. -/
def sub (F : Format) (p : Overflow) (x y : Int) : Option Int := F.fit p (x - y)

/-- The sum is exact when it is in range, under every policy. -/
theorem add_exact (F : Format) (hw : 0 < F.width) (p : Overflow) {x y : Int}
    (h : F.InRange (x + y)) : F.add p x y = some (x + y) := fit_of_inRange F hw p h

/-- The difference is exact when it is in range, under every policy. -/
theorem sub_exact (F : Format) (hw : 0 < F.width) (p : Overflow) {x y : Int}
    (h : F.InRange (x - y)) : F.sub p x y = some (x - y) := fit_of_inRange F hw p h

/-- Out of range, `checked` fails and `saturating` returns an end of the range. -/
theorem add_overflow (F : Format) (hw : 0 < F.width) {x y : Int} (h : ¬F.InRange (x + y)) :
    F.add .checked x y = none ∧
      (F.add .saturating x y = some F.hi ∨ F.add .saturating x y = some F.lo) := by
  refine ⟨(fit_checked_none F).2 h, ?_⟩
  have := fit_saturating_out F hw (x + y)
  simp only [InRange] at h
  simp only [add]
  by_cases h1 : F.hi < x + y
  · exact Or.inl (this.1 h1)
  · exact Or.inr (this.2 (by omega))

/-! ## Multiply -/

/-- The format of the exact product of two values of `F`: width `2w`, `2f` fractional bits, the
same signedness. -/
def double (F : Format) : Format := { F with width := 2 * F.width, frac := 2 * F.frac }

/-- The product of two values of the format, rounded by the mode back to `f` fractional bits,
under a policy: the integer product `x · y`, which denotes `x · y · 2^-2f`, divided by `2^f`. -/
def mul (F : Format) (m : Mode) (p : Overflow) (x y : Int) : Option Int :=
  F.fit p (divRound m (x * y) (2 ^ F.frac))

theorem natAbs_le_of_inRange_signed {F : Format} (hs : F.signed = true) {n : Int}
    (h : F.InRange n) : n.natAbs ≤ 2 ^ (F.width - 1) := by
  simp only [InRange, lo, hi, hs, if_true] at h
  have := cast_two_pow (F.width - 1)
  omega

/-- The intermediate: the exact product of two values of `F` is a value of `F.double`
(width `2w`; for a 32-bit format, a 64-bit product). -/
theorem mul_wide (F : Format) (hw : 0 < F.width) {x y : Int} (hx : F.InRange x)
    (hy : F.InRange y) : F.double.InRange (x * y) := by
  have hpw : 0 < 2 * F.width := by omega
  have hp := two_pow_pred hpw
  have hc : 2 * F.width - 1 = (F.width - 1) + (F.width - 1) + 1 := by omega
  cases hs : F.signed with
  | true =>
    have ax := natAbs_le_of_inRange_signed hs hx
    have ay := natAbs_le_of_inRange_signed hs hy
    have hxy : (x * y).natAbs ≤ 2 ^ (F.width - 1) * 2 ^ (F.width - 1) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul ax ay
    rw [← Nat.pow_add] at hxy
    have h1 := cast_two_pow ((F.width - 1) + (F.width - 1))
    have h2 : (2 : Int) ^ (2 * F.width - 1) = 2 * 2 ^ ((F.width - 1) + (F.width - 1)) := by
      rw [hc, Int.pow_succ, Int.mul_comm]
    have h3 := two_pow_pos' ((F.width - 1) + (F.width - 1))
    simp only [InRange, lo, hi, double, hs, if_true]
    generalize x * y = P at hxy ⊢
    constructor <;> omega
  | false =>
    simp only [InRange, lo, hi, hs, Bool.false_eq_true, if_false] at hx hy
    simp only [InRange, lo, hi, double, hs, Bool.false_eq_true, if_false]
    have hM := two_pow_pos' F.width
    have h2 : (2 : Int) ^ (2 * F.width) = 2 ^ F.width * 2 ^ F.width := by
      rw [show 2 * F.width = F.width + F.width by omega, two_pow_add']
    have h3 : x * y ≤ (2 ^ F.width - 1) * (2 ^ F.width - 1) :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h4 : (2 ^ F.width - 1) * (2 ^ F.width - 1) ≤ (2 : Int) ^ F.width * 2 ^ F.width - 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
      omega
    have h5 := Int.mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ y by omega)
    generalize x * y = P at h3 h5 ⊢
    generalize (2 : Int) ^ F.width * 2 ^ F.width = Q at h2 h4 ⊢
    rw [h2]
    constructor <;> omega

/-- The product with rescaling: when the rounded product is in range, every policy returns it,
and its error is one rounding at the result's scale: `|z · 2^-f - (x · 2^-f) · (y · 2^-f)|` is
at most `2^-(f+1)` for `nearestEven` and `2^-f` for the directed modes, written
`2 · |x · y - z · 2^f| ≤ h · 2^f`. -/
theorem mul_err (F : Format) (hw : 0 < F.width) (m : Mode) (p : Overflow) (x y : Int)
    (h : F.InRange (divRound m (x * y) (2 ^ F.frac))) :
    ∃ z, F.mul m p x y = some z ∧ 2 * (x * y - z * (2 ^ F.frac : Nat)).natAbs ≤ m.halves * 2 ^ F.frac :=
  ⟨_, fit_of_inRange F hw p h, divRound_err m (x * y) (Nat.two_pow_pos F.frac)⟩

/-! ## Rescale -/

/-- `n` of the format `src` converted to the format `dst`: multiplied by `2^(g - f)` when `dst`
has `g ≥ f` fractional bits, and divided by `2^(f - g)`, rounded by the mode, when it has fewer;
then fitted to `dst` by the policy. -/
def rescale (src dst : Format) (m : Mode) (p : Overflow) (n : Int) : Option Int :=
  dst.fit p (if src.frac ≤ dst.frac then n * (2 ^ (dst.frac - src.frac) : Nat)
    else divRound m n (2 ^ (src.frac - dst.frac)))

/-- `dst` holds every value of `src` exactly: at least as many fractional bits and as many
integer bits, and signed if `src` is (an unsigned `src` needs one more bit in a signed `dst`). -/
def widens (src dst : Format) : Bool :=
  decide (0 < src.width) && decide (src.frac ≤ dst.frac) &&
    match src.signed, dst.signed with
    | true, true | false, false => decide (src.width + (dst.frac - src.frac) ≤ dst.width)
    | false, true => decide (src.width + (dst.frac - src.frac) + 1 ≤ dst.width)
    | true, false => false

/-- Widening is exact: the value `n · 2^(g - f)` of `dst` denotes the same rational as `n` of
`src` (`n · 2^(g-f) · 2^f = n · 2^g`), it is in range, and every policy returns it. -/
theorem rescale_widen (src dst : Format) (m : Mode) (p : Overflow) (h : widens src dst = true)
    {n : Int} (hn : src.InRange n) :
    rescale src dst m p n = some (n * (2 ^ (dst.frac - src.frac) : Nat)) ∧
      n * (2 ^ (dst.frac - src.frac) : Nat) * (2 ^ src.frac : Nat) = n * (2 ^ dst.frac : Nat) := by
  simp only [widens, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw, hf⟩, hs⟩ := h
  have hdw : 0 < dst.width := by
    revert hs; cases src.signed <;> cases dst.signed <;> simp <;> omega
  have hval : n * (2 ^ (dst.frac - src.frac) : Nat) * (2 ^ src.frac : Nat) = n * (2 ^ dst.frac : Nat) := by
    rw [Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add, Nat.sub_add_cancel hf]
  refine ⟨?_, hval⟩
  simp only [rescale, if_pos hf]
  apply fit_of_inRange dst hdw p
  -- the range: n · 2^k with the bounds of src multiplied by 2^k
  have hk := cast_two_pow (dst.frac - src.frac)
  rw [hk]
  have hK := two_pow_pos' (dst.frac - src.frac)
  have hdp := two_pow_pred hdw
  simp only [InRange, lo, hi] at hn ⊢
  revert hs hn
  cases src.signed <;> cases dst.signed <;>
    simp only [if_true, Bool.false_eq_true, if_false, decide_eq_true_eq] <;> intro hn hs
  · -- unsigned to unsigned
    have h1 : (2 : Int) ^ src.width * 2 ^ (dst.frac - src.frac) ≤ 2 ^ dst.width := by
      rw [← two_pow_add']; exact two_pow_le' hs
    have h2 := Int.mul_le_mul_of_nonneg_right (show n ≤ 2 ^ src.width - 1 by omega) (Int.le_of_lt hK)
    rw [Int.sub_mul, Int.one_mul] at h2
    have h3 := Int.mul_nonneg (show 0 ≤ n by omega) (Int.le_of_lt hK)
    constructor <;> omega
  · -- unsigned to signed
    have h1 : (2 : Int) ^ src.width * 2 ^ (dst.frac - src.frac) ≤ 2 ^ (dst.width - 1) := by
      rw [← two_pow_add']; exact two_pow_le' (by omega)
    have h2 := Int.mul_le_mul_of_nonneg_right (show n ≤ 2 ^ src.width - 1 by omega) (Int.le_of_lt hK)
    rw [Int.sub_mul, Int.one_mul] at h2
    have h3 := Int.mul_nonneg (show 0 ≤ n by omega) (Int.le_of_lt hK)
    have h4 := two_pow_pos' (dst.width - 1)
    constructor <;> omega
  · -- signed to unsigned is not a widening
    simp at hs
  · -- signed to signed
    have h1 : (2 : Int) ^ (src.width - 1) * 2 ^ (dst.frac - src.frac) ≤ 2 ^ (dst.width - 1) := by
      rw [← two_pow_add']; exact two_pow_le' (by omega)
    have h2 := Int.mul_le_mul_of_nonneg_right (show n ≤ 2 ^ (src.width - 1) - 1 by omega)
      (Int.le_of_lt hK)
    rw [Int.sub_mul, Int.one_mul] at h2
    have h3 := Int.mul_le_mul_of_nonneg_right (show -2 ^ (src.width - 1) ≤ n by omega)
      (Int.le_of_lt hK)
    rw [Int.neg_mul] at h3
    constructor <;> omega

/-- Narrowing the fractional bits rounds once: with `k = f - g`, the result `z` of `dst`
satisfies `|z · 2^-g - n · 2^-f| ≤ h / 2 · 2^-g`, written `2 · |n - z · 2^k| ≤ h · 2^k`, when
the rounded value is in range; every policy returns it. -/
theorem rescale_narrow (src dst : Format) (hw : 0 < dst.width) (m : Mode) (p : Overflow)
    (hlt : dst.frac < src.frac) {n : Int}
    (h : dst.InRange (divRound m n (2 ^ (src.frac - dst.frac)))) :
    ∃ z, rescale src dst m p n = some z ∧
      2 * (n - z * (2 ^ (src.frac - dst.frac) : Nat)).natAbs ≤ m.halves * 2 ^ (src.frac - dst.frac) := by
  refine ⟨_, ?_, divRound_err m n (Nat.two_pow_pos _)⟩
  simp only [rescale, if_neg (Nat.not_le.mpr hlt)]
  exact fit_of_inRange dst hw p h

end Format

end FixedPoint
