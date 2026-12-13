import Mathlib.Tactic
import Evidentc.Target.Binary32

/-!
# The standard model of rounding for `Evidentc.Binary32` over ℝ

`Evidentc.Binary32` (in the shared library, Lean core only) defines IEEE 754 binary32 on
bit patterns, with round-to-nearest-even `Binary32.ofRat`. This file reads its finite values
as real numbers (`toReal`) and proves the standard model of floating point arithmetic for it:
if the exact result `t` of an operation lies in `[2^-126, 2^127)` in magnitude (no underflow
to subnormals, no overflow), the rounded result is `t · (1 + δ)` with `|δ| ≤ u = 2^-24`
(`ofRat_rel`), and it is exactly `t` when `t` is representable with that exponent
(`ofRat_exact`). The per-operation forms are `mul_rel`, `div_rel`, `add_rel`, `sub_rel` and
`ofDecimal_rel`.

The range `[2^-126, 2^127)` is the one that the composition in `Binary32Real.Expr` uses.
`Binary32Real.Full` extends the model to every finite result: the top binade
`[2^127, 2^128 - 2^103)` keeps the relative bound, and a subnormal result gets an absolute
error term of at most `2^-150`.

Searched before writing (AGENTS.md): Lean core v4.19.0 has the `Nat.log2` lemmas used below
(`Nat.le_log2`, `Nat.log2_lt`, `Nat.log2_self_le`, `Nat.lt_log2_self`) and the `Nat.testBit`
lemmas used for negation (`Nat.testBit_two_pow_mul_add`, `Nat.testBit_two_pow`,
`BitVec.toNat_xor`). mathlib v4.19.0 (grep for `IEEE`, `roundoff`, `unit roundoff`,
`machine epsilon`, `relative error`, `rounding error`, `ulp`, `roundNearest`, `subnormal`,
`denormal`, `standard model`) has no unit roundoff and no standard model;
`Mathlib/Data/FP/Basic.lean` has unsafe operations only, and `Mathlib/Algebra/Order/Round.lean`
rounds to integers. Batteries has nothing on rounding error. The names follow the usual
textbook ones (Higham, *Accuracy and Stability of Numerical Algorithms*, § 2.2: `u` and
`fl(x op y) = (x op y)(1 + δ)`).

This file depends on mathlib; the shared library does not.
-/

set_option exponentiation.threshold 512

-- `^` on `ℝ` is `npowRec` (the `npow` of `Real.commRing`), and Mathlib's `Real.lt` and
-- `Real.mul` (Mathlib/Basic/Real/Basic.lean) are no longer irreducible: each is a `match` on its
-- arguments. Putting a type such as `x < 2 ^ 149` in weak head normal form, which the
-- elaborator does to the type of every term it elaborates (`fTypeIsForall` in
-- Lean/Elab/App.lean) and the `constructorNameAsVariable` linter to the type of every named
-- local, would unfold `2 ^ 149` one multiplication at a time, past the maximum recursion depth.
-- No proof here unfolds `npowRec`.
attribute [local irreducible] npowRec

namespace Binary32Real

open Evidentc Evidentc.Binary32

/-- The unit roundoff of binary32 with round-to-nearest, `2^-24`. -/
noncomputable def u : ℝ := 1 / 2 ^ 24

/-- The real value of a finite binary32 value: its signed magnitude in units of `2^-149`. -/
noncomputable def toReal (x : BitVec 32) : ℝ := (signedUnits x : ℝ) / 2 ^ 149

/-- The real number `r` is in the range of the standard model: `2^-126 ≤ |r| < 2^127`. -/
def InRange (r : ℝ) : Prop := 1 / 2 ^ 126 ≤ |r| ∧ |r| < 2 ^ 127

theorem u_pos : 0 < u := by unfold u; positivity

theorem u_lt : u < 1 / 1000 := by unfold u; norm_num

/-! ## Rounding of a magnitude -/

/-- The rounded magnitude bits `roundMag p q` of `t = p / q` units with `2^23 ≤ t < 2^276`
are `s · 2^23 + m` with `2^23 ≤ m ≤ 2^24` and `s ≤ 252`, and `m · 2^s` is within half a
spacing `2^s` of `t`, where `2^(23 + s) ≤ t`. When `q · 2^s` divides `p`, `m · 2^s = t`. -/
theorem roundMag_spec (p q : ℕ) (hq : 0 < q) (hlo : 2 ^ 23 * q ≤ p) (hhi : p < 2 ^ 276 * q) :
    ∃ s m : ℕ, roundMag p q = s * 2 ^ 23 + m ∧ 2 ^ 23 ≤ m ∧ m ≤ 2 ^ 24 ∧ s ≤ 252 ∧
      2 * |((m * (q * 2 ^ s) : ℕ) : ℤ) - p| ≤ q * 2 ^ s ∧ 2 ^ 23 * (q * 2 ^ s) ≤ p ∧
      (q * 2 ^ s ∣ p → m * (q * 2 ^ s) = p) := by
  set N := p / q with hN
  have hN1 : 2 ^ 23 ≤ N := (Nat.le_div_iff_mul_le hq).2 hlo
  have hN2 : N < 2 ^ 276 := (Nat.div_lt_iff_lt_mul hq).2 hhi
  have hN0 : N ≠ 0 := by omega
  set L := N.log2 with hL
  have hL1 : 23 ≤ L := (Nat.le_log2 hN0).2 hN1
  have hL2 : L < 276 := (Nat.log2_lt hN0).2 hN2
  have hLlo : 2 ^ L ≤ N := Nat.log2_self_le hN0
  have hLhi : N < 2 ^ (L + 1) := Nat.lt_log2_self
  set s := L - 23 with hs
  have hLs : L = s + 23 := by omega
  set d := q * 2 ^ s with hd
  have hd0 : 0 < d := by positivity
  have hm0 : p / d = N / 2 ^ s := by rw [hd, hN, Nat.div_div_eq_div_mul]
  have h2s : 0 < 2 ^ s := by positivity
  have hm1 : 2 ^ 23 ≤ p / d := by
    rw [hm0]; apply (Nat.le_div_iff_mul_le h2s).2
    rw [← pow_add, add_comm, ← hLs]; exact hLlo
  have hm2 : p / d < 2 ^ 24 := by
    rw [hm0]; apply (Nat.div_lt_iff_lt_mul h2s).2
    rw [← pow_add, show 24 + s = L + 1 by omega]; exact hLhi
  have hpd := Nat.div_add_mod p d
  have hr := Nat.mod_lt p hd0
  refine ⟨s, if d < 2 * (p % d) ∨ (2 * (p % d) = d ∧ p / d % 2 = 1) then p / d + 1 else p / d,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [roundMag, log2_eq]
    rw [← hN, ← hL, ← hs, ← hd]
    apply min_eq_left
    have : s ≤ 252 := by omega
    split_ifs <;> simp only [infMag] <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · omega
  · have hdZ : ((q : ℤ) * 2 ^ s) = ((d : ℕ) : ℤ) := by rw [hd]; push_cast; ring
    rw [hdZ]
    generalize p / d = m₀ at hpd ⊢
    generalize p % d = r at hpd hr ⊢
    have hpdZ : (p : ℤ) = d * m₀ + r := by exact_mod_cast hpd.symm
    have hrZ : (r : ℤ) < d := by exact_mod_cast hr
    split_ifs with h
    · have e : (((m₀ + 1) * d : ℕ) : ℤ) - p = d - r := by push_cast; rw [hpdZ]; ring
      rw [e]
      rcases abs_cases ((d : ℤ) - r) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
    · have e : ((m₀ * d : ℕ) : ℤ) - p = -(r : ℤ) := by push_cast; rw [hpdZ]; ring
      rw [e, abs_neg, abs_of_nonneg (by positivity)]
      omega
  · calc 2 ^ 23 * d ≤ p / d * d := Nat.mul_le_mul_right _ hm1
      _ ≤ p := Nat.div_mul_le_self p d
  · intro hdvd
    have hr0 : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hn : ¬(d < 2 * (p % d) ∨ (2 * (p % d) = d ∧ p / d % 2 = 1)) := by omega
    rw [if_neg hn]
    exact Nat.div_mul_cancel hdvd

/-! ## The encoding of a rounded magnitude -/

theorem signed_toNat (neg : Bool) (mag : ℕ) (h : mag < 2 ^ 31) :
    (signed neg mag).toNat = if neg then 2 ^ 31 + mag else mag := by
  unfold signed
  split <;> simp only [BitVec.toNat_ofNat] <;> omega

/-- The bits `s · 2^23 + m` with `2^23 ≤ m ≤ 2^24` and `s ≤ 252`, with a sign, are a finite,
nonzero value of magnitude `m · 2^s` units with that sign. -/
theorem signed_spec (neg : Bool) (s m : ℕ) (hs : s ≤ 252) (hm1 : 2 ^ 23 ≤ m) (hm2 : m ≤ 2 ^ 24) :
    units (signed neg (s * 2 ^ 23 + m)) = m * 2 ^ s ∧ signBit (signed neg (s * 2 ^ 23 + m)) = neg ∧
      isFinite (signed neg (s * 2 ^ 23 + m)) = true ∧
      isZero (signed neg (s * 2 ^ 23 + m)) = false := by
  have ht := signed_toNat neg (s * 2 ^ 23 + m) (by omega)
  have hE : expField (signed neg (s * 2 ^ 23 + m)) = (s * 2 ^ 23 + m) / 2 ^ 23 := by
    unfold expField; rw [ht]; split <;> omega
  have hF : fracField (signed neg (s * 2 ^ 23 + m)) = (s * 2 ^ 23 + m) % 2 ^ 23 := by
    unfold fracField; rw [ht]; split <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold units
    rw [hE, hF]
    rcases Nat.lt_or_ge m (2 ^ 24) with h | h
    · have e1 : (s * 2 ^ 23 + m) / 2 ^ 23 = s + 1 := by omega
      have e2 : (s * 2 ^ 23 + m) % 2 ^ 23 = m - 2 ^ 23 := by omega
      rw [e1, e2, if_neg (by omega), show 2 ^ 23 + (m - 2 ^ 23) = m by omega]
      simp
    · have hm : m = 2 ^ 24 := by omega
      subst hm
      have e1 : (s * 2 ^ 23 + 2 ^ 24) / 2 ^ 23 = s + 2 := by omega
      have e2 : (s * 2 ^ 23 + 2 ^ 24) % 2 ^ 23 = 0 := by omega
      rw [e1, e2, if_neg (by omega), show s + 2 - 1 = s + 1 by omega, pow_succ]
      ring
  · unfold signBit; rw [ht]; split <;> simp_all
    omega
  · simp only [isFinite, hE, bne_iff_ne, ne_eq]; omega
  · unfold isZero; rw [ht]; split <;> simp <;> omega

/-! ## The standard model for `ofRat` -/

/-- `p / q` units, read as a real number, in the range of the standard model. -/
theorem range_nat (p q : ℕ) (hq : 0 < q) (h : InRange ((p : ℝ) / q / 2 ^ 149)) :
    2 ^ 23 * q ≤ p ∧ p < 2 ^ 276 * q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : 0 ≤ (p : ℝ) / q / 2 ^ 149 := by positivity
  -- Besides `npowRec` being irreducible here (see the top of the file), the proof elaborates no
  -- term of type `|r| < 2 ^ 127` and names no local of that type: `h.1` (a `≤`, which unfolds to
  -- an `Or`) is used, `h` is passed whole, and `key` states the bound with variable exponents.
  have h1 := h.1
  rw [abs_of_nonneg hpos] at h1
  constructor
  · have : (2 : ℝ) ^ 23 * q ≤ p := by
      rw [div_div, le_div_iff₀ (by positivity)] at h1
      have e : (1 : ℝ) / 2 ^ 126 * (q * 2 ^ 149) = 2 ^ 23 * q := by ring
      linarith
    exact_mod_cast this
  · -- `2 ^ 276` is above `exponentiation.threshold` (256), so no tactic may evaluate it:
    -- bound `p` by `2 ^ 127 * 2 ^ 149 * q` and fold the powers with `pow_add`.
    have key : ∀ a b : ℕ,
        (1 / 2 ^ 126 ≤ |(p : ℝ) / q / 2 ^ b| ∧ |(p : ℝ) / q / 2 ^ b| < 2 ^ a) →
          p < 2 ^ a * 2 ^ b * q := by
      intro a b hab
      obtain ⟨-, hab⟩ := hab
      have h0 : (0 : ℝ) ≤ (p : ℝ) / q / 2 ^ b := by positivity
      rw [abs_of_nonneg h0, div_div, div_lt_iff₀ (mul_pos hq' (by positivity))] at hab
      have e : ((2 ^ a * 2 ^ b * q : ℕ) : ℝ) = 2 ^ a * (q * 2 ^ b) := by push_cast; ring
      exact Nat.cast_lt.1 (hab.trans_eq e.symm)
    -- `h : InRange _` unfolds to the hypothesis of `key` at `a = 127`, `b = 149`, term for term.
    calc p < 2 ^ 127 * 2 ^ 149 * q := key 127 149 h
      _ = 2 ^ 276 * q := by rw [← pow_add]

/-- The sign `±1` of a bit. -/
noncomputable def sgn (neg : Bool) : ℝ := if neg then -1 else 1

theorem toReal_eq (x : BitVec 32) : toReal x = sgn (signBit x) * (units x / 2 ^ 149) := by
  unfold toReal signedUnits sgn
  split <;> push_cast <;> ring

theorem abs_toReal (x : BitVec 32) : |toReal x| = units x / 2 ^ 149 := by
  rw [toReal_eq]
  unfold sgn
  split <;> simp [abs_div]

/-- **The standard model** for round-to-nearest-even: if `t = ±p / q` units lies in
`[2^-126, 2^127)` in magnitude, `ofRat` gives a finite nonzero value `t · (1 + δ)` with
`|δ| ≤ u`. -/
theorem ofRat_rel (neg : Bool) (p q : ℕ) (hq : 0 < q) (h : InRange ((p : ℝ) / q / 2 ^ 149)) :
    isFinite (ofRat neg p q) = true ∧ isZero (ofRat neg p q) = false ∧
      ∃ δ : ℝ, |δ| ≤ u ∧ toReal (ofRat neg p q) = sgn neg * ((p : ℝ) / q / 2 ^ 149) * (1 + δ) := by
  obtain ⟨hlo, hhi⟩ := range_nat p q hq h
  obtain ⟨s, m, hr, hm1, hm2, hs, herr, hbig, -⟩ := roundMag_spec p q hq hlo hhi
  have hz : ofRat neg p q = signed neg (s * 2 ^ 23 + m) := by rw [ofRat, hr]
  obtain ⟨hu, hsb, hfin, hzero⟩ := signed_spec neg s m hs hm1 hm2
  rw [hz]
  refine ⟨hfin, hzero, ?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set t : ℝ := (p : ℝ) / q with ht
  have hbigR : (2 : ℝ) ^ 23 * (q * 2 ^ s) ≤ p := by exact_mod_cast hbig
  have htpos : (2 : ℝ) ^ 23 * 2 ^ s ≤ t := by
    rw [ht, le_div_iff₀ hq']; linarith
  have tpos : 0 < t := lt_of_lt_of_le (by positivity) htpos
  have herrR : 2 * |(m : ℝ) * (q * 2 ^ s) - p| ≤ q * 2 ^ s := by
    have := (Int.cast_le (R := ℝ)).2 herr
    push_cast at this
    exact this
  have hdiff : |(m : ℝ) * 2 ^ s - t| ≤ 2 ^ s / 2 := by
    have e : (m : ℝ) * 2 ^ s - t = ((m : ℝ) * (q * 2 ^ s) - p) / q := by
      rw [ht]; field_simp
    rw [e, abs_div, abs_of_pos hq', div_le_iff₀ hq']
    linarith
  refine ⟨((m : ℝ) * 2 ^ s - t) / t, ?_, ?_⟩
  · rw [abs_div, abs_of_pos tpos, div_le_iff₀ tpos]
    calc |(m : ℝ) * 2 ^ s - t| ≤ 2 ^ s / 2 := hdiff
      _ = u * (2 ^ 23 * 2 ^ s) := by unfold u; ring
      _ ≤ u * t := mul_le_mul_of_nonneg_left htpos u_pos.le
  · rw [toReal_eq, hsb, hu]
    field_simp
    push_cast
    ring

/-- An exact `ofRat`: when `q · 2^149` divides `p` and `2^23 · q ≤ p < 2^173 · q`, so that the
value `p / q / 2^149` is an integer in `[1, 2^24)`, the result is `±p / q` units exactly. -/
theorem ofRat_exact (neg : Bool) (p q : ℕ) (hq : 0 < q) (hlo : 2 ^ 23 * q ≤ p)
    (hlt : p < 2 ^ 173 * q) (hdvd : q * 2 ^ 149 ∣ p) :
    isFinite (ofRat neg p q) = true ∧ isZero (ofRat neg p q) = false ∧
      toReal (ofRat neg p q) = sgn neg * ((p : ℝ) / q / 2 ^ 149) := by
  have hhi : p < 2 ^ 276 * q := lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨s, m, hr, hm1, hm2, hs, -, hbig, hex⟩ := roundMag_spec p q hq hlo hhi
  have hs149 : s ≤ 149 := by
    by_contra hc
    have : 2 ^ 173 ≤ 2 ^ 23 * 2 ^ s := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 173 * q ≤ 2 ^ 23 * (q * 2 ^ s) := by nlinarith
    omega
  have hd : q * 2 ^ s ∣ p :=
    dvd_trans (Nat.mul_dvd_mul_left q (Nat.pow_dvd_pow 2 hs149)) hdvd
  have hmp := hex hd
  have hz : ofRat neg p q = signed neg (s * 2 ^ 23 + m) := by rw [ofRat, hr]
  obtain ⟨hu, hsb, hfin, hzero⟩ := signed_spec neg s m hs hm1 hm2
  rw [hz]
  refine ⟨hfin, hzero, ?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hmpR : (m : ℝ) * (q * 2 ^ s) = p := by exact_mod_cast hmp
  rw [toReal_eq, hsb, hu, ← hmpR]
  field_simp
  push_cast
  ring

/-! ## The standard model per operation -/

theorem abs_sgn_mul (b : Bool) (v : ℝ) : |sgn b * v| = |v| := by
  unfold sgn; split <;> simp

theorem inRange_sgn_mul {b : Bool} {v : ℝ} (h : InRange (sgn b * v)) : InRange v := by
  unfold InRange at *; rwa [abs_sgn_mul] at h

theorem InRange.ne_zero {v : ℝ} (h : InRange v) : v ≠ 0 := by
  intro hv; have := h.1; rw [hv, abs_zero] at this; norm_num at this

/-- A finite value with nonzero magnitude is not a zero. -/
theorem isZero_eq_false (x : BitVec 32) (h : units x ≠ 0) : isZero x = false := by
  have hx := x.isLt
  unfold units expField fracField at h
  unfold isZero
  by_contra hc
  simp only [Bool.not_eq_false, beq_iff_eq] at hc
  apply h
  have : x.toNat = 0 ∨ x.toNat = 2 ^ 31 := by omega
  rcases this with h0 | h0 <;> rw [h0] <;> norm_num

theorem units_ne_zero_of_toReal (x : BitVec 32) (h : toReal x ≠ 0) : units x ≠ 0 := by
  intro hu; apply h; rw [toReal_eq, hu]; simp

/-- **The standard model for `*`**: for finite `x`, `y` whose exact product is in
`[2^-126, 2^127)` in magnitude, `Binary32.mul x y` is finite, nonzero, and equal to
`x · y · (1 + δ)` with `|δ| ≤ u`. -/
theorem mul_rel (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : InRange (toReal x * toReal y)) :
    isFinite (mul x y) = true ∧ isZero (mul x y) = false ∧
      ∃ δ : ℝ, |δ| ≤ u ∧ toReal (mul x y) = toReal x * toReal y * (1 + δ) := by
  have e : mul x y = ofRat (signBit x != signBit y) (units x * units y) (2 ^ 149) := by
    simp [mul, mulWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
      not_isInf_of_isFinite hx, not_isInf_of_isFinite hy]
  have hv : toReal x * toReal y = sgn (signBit x != signBit y) *
      (((units x * units y : ℕ) : ℝ) / ((2 ^ 149 : ℕ) : ℝ) / 2 ^ 149) := by
    rw [toReal_eq, toReal_eq]; unfold sgn
    cases signBit x <;> cases signBit y <;> simp <;> ring
  rw [hv] at h ⊢
  rw [e]
  exact ofRat_rel _ _ _ (by positivity) (inRange_sgn_mul h)

/-- **The standard model for `/`**: for finite `x`, `y` whose exact quotient is in
`[2^-126, 2^127)` in magnitude (so `y ≠ 0`), `Binary32.div x y` is finite, nonzero, and
equal to `x / y · (1 + δ)` with `|δ| ≤ u`. -/
theorem div_rel (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : InRange (toReal x / toReal y)) :
    isFinite (div x y) = true ∧ isZero (div x y) = false ∧
      ∃ δ : ℝ, |δ| ≤ u ∧ toReal (div x y) = toReal x / toReal y * (1 + δ) := by
  have hy0 : toReal y ≠ 0 := by
    intro h0; apply h.ne_zero; rw [h0, div_zero]
  have huy := units_ne_zero_of_toReal y hy0
  have e : div x y = ofRat (signBit x != signBit y) (units x * 2 ^ 149) (units y) := by
    simp [div, divWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
      not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, isZero_eq_false y huy]
  have huyR : (units y : ℝ) ≠ 0 := by exact_mod_cast huy
  have hv : toReal x / toReal y = sgn (signBit x != signBit y) *
      (((units x * 2 ^ 149 : ℕ) : ℝ) / (units y : ℝ) / 2 ^ 149) := by
    rw [toReal_eq, toReal_eq]; unfold sgn
    cases signBit x <;> cases signBit y <;> simp <;> field_simp <;> ring_nf
    all_goals simp [huyR]
  rw [hv] at h ⊢
  rw [e]
  exact ofRat_rel _ _ _ (Nat.pos_of_ne_zero huy) (inRange_sgn_mul h)

/-- **The standard model for `+`**: for finite `x`, `y` whose exact sum is in
`[2^-126, 2^127)` in magnitude, `Binary32.add x y` is finite, nonzero, and equal to
`(x + y) · (1 + δ)` with `|δ| ≤ u`. -/
theorem add_rel (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : InRange (toReal x + toReal y)) :
    isFinite (add x y) = true ∧ isZero (add x y) = false ∧
      ∃ δ : ℝ, |δ| ≤ u ∧ toReal (add x y) = (toReal x + toReal y) * (1 + δ) := by
  set S := signedUnits x + signedUnits y with hS
  have hsum : toReal x + toReal y = (S : ℝ) / 2 ^ 149 := by
    unfold toReal; rw [hS]; push_cast; ring
  have hS0 : S ≠ 0 := by
    intro h0; apply h.ne_zero; rw [hsum, h0]; simp
  have e : add x y = ofRat (decide (S < 0)) S.natAbs 1 := by
    simp only [add, addWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
      not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, Bool.false_or, Bool.false_eq_true,
      if_false, roundSum, ← hS, if_neg hS0]
  have hv : toReal x + toReal y = sgn (decide (S < 0)) *
      (((S.natAbs : ℕ) : ℝ) / ((1 : ℕ) : ℝ) / 2 ^ 149) := by
    rw [hsum, Nat.cast_natAbs]; unfold sgn
    by_cases hneg : S < 0
    · simp [hneg, abs_of_neg hneg]; ring
    · simp [hneg, abs_of_nonneg (not_lt.1 hneg)]
  rw [hv] at h ⊢
  rw [e]
  exact ofRat_rel _ _ _ (by norm_num) (inRange_sgn_mul h)

/-- **The standard model for a decimal literal**: if `m / 10^e` is in `[2^-126, 2^127)`,
`Binary32.ofDecimal m e` is finite, nonzero, and equal to `m / 10^e · (1 + δ)`, `|δ| ≤ u`. -/
theorem ofDecimal_rel (m e : ℕ) (h : InRange ((m : ℝ) / 10 ^ e)) :
    isFinite (ofDecimal m e) = true ∧ isZero (ofDecimal m e) = false ∧
      ∃ δ : ℝ, |δ| ≤ u ∧ toReal (ofDecimal m e) = (m : ℝ) / 10 ^ e * (1 + δ) := by
  have hv : (m : ℝ) / 10 ^ e = sgn false * (((m * 2 ^ 149 : ℕ) : ℝ) / ((10 ^ e : ℕ) : ℝ) / 2 ^ 149) := by
    unfold sgn; simp; field_simp; ring
  rw [hv] at h ⊢
  exact ofRat_rel false _ _ (by positivity) (inRange_sgn_mul h)

/-- **An exact decimal literal**: if `m / 10^e` is an integer in `[1, 2^24)`,
`Binary32.ofDecimal m e` is exactly `m / 10^e`. -/
theorem ofDecimal_exact (m e : ℕ) (hdvd : 10 ^ e ∣ m) (h1 : 10 ^ e ≤ m) (h2 : m < 2 ^ 24 * 10 ^ e) :
    isFinite (ofDecimal m e) = true ∧ isZero (ofDecimal m e) = false ∧
      toReal (ofDecimal m e) = (m : ℝ) / 10 ^ e := by
  have hq : 0 < 10 ^ e := by positivity
  obtain ⟨hf, hz, hv⟩ := ofRat_exact false (m * 2 ^ 149) (10 ^ e) hq
    (by nlinarith [Nat.one_le_two_pow (n := 149)])
    (by rw [show 2 ^ 173 * 10 ^ e = 2 ^ 24 * 10 ^ e * 2 ^ 149 by ring]
        exact Nat.mul_lt_mul_of_pos_right h2 (by positivity))
    (Nat.mul_dvd_mul_right hdvd _)
  refine ⟨hf, hz, ?_⟩
  unfold ofDecimal ofDecimalWith
  rw [hv]; unfold sgn; simp; field_simp; ring

/-! ## Negation and subtraction -/

theorem neg_toNat (x : BitVec 32) : (neg x).toNat = (x.toNat + 2 ^ 31) % 2 ^ 32 := by
  unfold neg
  rw [BitVec.toNat_xor]
  have hx := x.isLt
  obtain ⟨b, a, ha, hb, hxe⟩ : ∃ b a, a < 2 ^ 31 ∧ b < 2 ∧ x.toNat = 2 ^ 31 * b + a :=
    ⟨x.toNat / 2 ^ 31, x.toNat % 2 ^ 31, Nat.mod_lt _ (by norm_num), by omega, by omega⟩
  have hr : (x.toNat + 2 ^ 31) % 2 ^ 32 = 2 ^ 31 * (1 - b) + a := by omega
  rw [hr, hxe]
  apply Nat.eq_of_testBit_eq
  intro i
  have hc : BitVec.toNat (2147483648 : BitVec 32) = 2 ^ 31 := by decide
  rw [hc, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow]
  split
  · have : ¬ 31 = i := by omega
    simp [this]
  · rcases Nat.lt_or_ge 31 i with h | h
    · have : i - 31 ≠ 0 := by omega
      have h31 : ¬ 31 = i := by omega
      interval_cases b <;> simp [Nat.testBit, this, h31, Nat.shiftRight_eq_div_pow] <;>
        rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow this)]
    · have : i = 31 := by omega
      subst this; interval_cases b <;> simp

theorem expField_neg (x : BitVec 32) : expField (neg x) = expField x := by
  have := x.isLt; unfold expField; rw [neg_toNat]; omega

theorem fracField_neg (x : BitVec 32) : fracField (neg x) = fracField x := by
  have := x.isLt; unfold fracField; rw [neg_toNat]; omega

theorem signBit_neg (x : BitVec 32) : signBit (neg x) = !signBit x := by
  have := x.isLt; unfold signBit; rw [neg_toNat]
  by_cases h : 2 ^ 31 ≤ x.toNat
  · have : ¬ 2 ^ 31 ≤ (x.toNat + 2 ^ 31) % 2 ^ 32 := by omega
    rw [decide_eq_true h, decide_eq_false this]; rfl
  · have : 2 ^ 31 ≤ (x.toNat + 2 ^ 31) % 2 ^ 32 := by omega
    rw [decide_eq_false h, decide_eq_true this]; rfl

theorem isFinite_neg (x : BitVec 32) : isFinite (neg x) = isFinite x := by
  simp only [isFinite, expField_neg]

theorem toReal_neg (x : BitVec 32) : toReal (neg x) = -toReal x := by
  unfold toReal signedUnits units
  rw [signBit_neg, expField_neg, fracField_neg]
  cases signBit x <;> simp <;> ring

/-- **The standard model for `-`**: for finite `x`, `y` whose exact difference is in
`[2^-126, 2^127)` in magnitude, `Binary32.sub x y` is finite, nonzero, and equal to
`(x - y) · (1 + δ)` with `|δ| ≤ u`. Subtraction is addition of the negation, so this is
`add_rel` for `x + (-y)`. A relative bound on an expression with a subtraction does not
follow, because `x - y` may cancel. -/
theorem sub_rel (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : InRange (toReal x - toReal y)) :
    isFinite (sub x y) = true ∧ isZero (sub x y) = false ∧
      ∃ δ : ℝ, |δ| ≤ u ∧ toReal (sub x y) = (toReal x - toReal y) * (1 + δ) := by
  have e : sub x y = add x (neg y) := rfl
  have hn : toReal x - toReal y = toReal x + toReal (neg y) := by rw [toReal_neg]; ring
  rw [e, hn]
  rw [hn] at h
  exact add_rel x (neg y) hx (by rw [isFinite_neg]; exact hy) h

end Binary32Real
