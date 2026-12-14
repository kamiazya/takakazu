import Binary32Real.Basic

/-!
# The standard model over the whole finite range

`Binary32Real.Basic` proves the standard model for results in `[2^-126, 2^127)`. This file
covers every result that does not overflow: the model with underflow (Higham, *Accuracy and
Stability of Numerical Algorithms*, § 2.1, the model with `fl(x op y) = (x op y)(1 + δ) + η`):
if the exact result `t` has `|t| < 2^128 - 2^103` (`overflowThreshold`), the rounded
result `z` is finite and `z = t · (1 + δ) + η` with `|δ| ≤ u = 2^-24` and `|η| ≤ 2^-150`,
where `η = 0` when `|t| ≥ 2^-126` (a normal result, including the top binade
`[2^127, 2^128)`) and `δ = 0` when `|t| < 2^-126` (a subnormal or zero result, whose
spacing is `2^-149`) (`Rounded`, `ofRat_err`). The per-operation forms are `mul_err`,
`div_err`, `add_err`, `sub_err` and `ofDecimal_err`. `Rounded.rel` gives back the relative
form for a normal result, and `Rounded.abs_sub_le` the bound `|z - t| ≤ u · |t| + 2^-150`.

`2^128 - 2^103` is the overflow threshold of round-to-nearest-even: the largest finite value
is `(2^24 - 1) · 2^104`, the midpoint between it and `2^128` is `2^128 - 2^103`, and a tie
there rounds to the even `2^128`, which overflows (IEEE 754 § 7.4). Above the threshold the
result is `±∞`, which no relative or absolute bound covers.

Searched before writing (AGENTS.md): as for `Binary32Real.Basic`; mathlib v4.19.0 has no
`subnormal`, `denormal`, `underflow` model or `flush to zero`.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace Binary32Real

open Evidentc Evidentc.Binary32

/-- The overflow threshold of binary32 with round-to-nearest-even, `2^128 - 2^103`: a
result below it in magnitude is finite. -/
noncomputable def overflowThreshold : ℝ := 2 ^ 128 - 2 ^ 103

/-- `z` is `t` rounded under the standard model with underflow: `z = t · (1 + δ) + η` with
`|δ| ≤ u` and `|η| ≤ 2^-150`, `η = 0` for a normal `t` (`|t| ≥ 2^-126`) and `δ = 0` for a
subnormal or zero `t`. -/
def Rounded (t z : ℝ) : Prop :=
  ∃ δ η : ℝ, |δ| ≤ u ∧ |η| ≤ 1 / 2 ^ 150 ∧ (1 / 2 ^ 126 ≤ |t| → η = 0) ∧
    (|t| < 1 / 2 ^ 126 → δ = 0) ∧ z = t * (1 + δ) + η

/-- A normal result has relative error at most `u`, in the top binade too. -/
theorem Rounded.rel {t z : ℝ} (h : Rounded t z) (ht : 1 / 2 ^ 126 ≤ |t|) :
    ∃ δ : ℝ, |δ| ≤ u ∧ z = t * (1 + δ) := by
  obtain ⟨δ, η, hδ, -, hη, -, hz⟩ := h
  exact ⟨δ, hδ, by rw [hz, hη ht, add_zero]⟩

/-- A subnormal or zero result has absolute error at most `2^-150`. -/
theorem Rounded.abs_of_lt {t z : ℝ} (h : Rounded t z) (ht : |t| < 1 / 2 ^ 126) :
    |z - t| ≤ 1 / 2 ^ 150 := by
  obtain ⟨δ, η, -, hη, -, hδ, hz⟩ := h
  rw [hz, hδ ht]; simpa using hη

/-- Every result: `|z - t| ≤ u · |t| + 2^-150`. -/
theorem Rounded.abs_sub_le {t z : ℝ} (h : Rounded t z) : |z - t| ≤ u * |t| + 1 / 2 ^ 150 := by
  obtain ⟨δ, η, hδ, hη, -, -, hz⟩ := h
  rw [hz, show t * (1 + δ) + η - t = t * δ + η by ring]
  calc |t * δ + η| ≤ |t * δ| + |η| := abs_add_le _ _
    _ ≤ u * |t| + 1 / 2 ^ 150 := by
      rw [abs_mul, mul_comm]
      exact add_le_add (mul_le_mul_of_nonneg_right hδ (abs_nonneg t)) hη

theorem Rounded.sgn_mul {b : Bool} {t z : ℝ} (h : Rounded t z) : Rounded (sgn b * t) (sgn b * z) := by
  obtain ⟨δ, η, hδ, hη, h1, h2, hz⟩ := h
  refine ⟨δ, sgn b * η, hδ, ?_, ?_, ?_, ?_⟩
  · rw [abs_sgn_mul]; exact hη
  · intro ht; rw [abs_sgn_mul] at ht; rw [h1 ht, mul_zero]
  · intro ht; rw [abs_sgn_mul] at ht; exact h2 ht
  · rw [hz]; ring

/-! ## Rounding of a magnitude below the overflow threshold -/

/-- The rounded magnitude bits `roundMag p q` of `t = p / q` units below the overflow
threshold (`2 · t < (2^25 - 1) · 2^253`) are `s · 2^23 + m` with `m ≤ 2^24`, `s ≤ 253`,
`m < 2^24` when `s = 253`, and `2^23 ≤ m` when `0 < s`; `m · 2^s` is within half a spacing
`2^s` of `t`. When `2^23 ≤ t`, `2^(23 + s) ≤ t`; when `t < 2^23`, `s = 0`. -/
theorem roundMag_full (p q : ℕ) (hq : 0 < q) (hhi : 2 * p < (2 ^ 25 - 1) * (q * 2 ^ 253)) :
    ∃ s m : ℕ, roundMag p q = s * 2 ^ 23 + m ∧ m ≤ 2 ^ 24 ∧ s ≤ 253 ∧ (s = 253 → m < 2 ^ 24) ∧
      (0 < s → 2 ^ 23 ≤ m) ∧ 2 * |((m * (q * 2 ^ s) : ℕ) : ℤ) - p| ≤ q * 2 ^ s ∧
      (2 ^ 23 * q ≤ p → 2 ^ 23 * (q * 2 ^ s) ≤ p) ∧ (p < 2 ^ 23 * q → s = 0) := by
  set N := p / q with hN
  have hN2 : N < 2 ^ 277 := by
    apply (Nat.div_lt_iff_lt_mul hq).2
    have : (2 ^ 25 - 1) * (q * 2 ^ 253) < 2 * (2 ^ 277 * q) := by
      have : (2 ^ 25 - 1) * (q * 2 ^ 253) = (2 ^ 278 - 2 ^ 253) * q := by
        rw [Nat.sub_mul, Nat.sub_mul]; ring_nf
      rw [this, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by norm_num) hq
    omega
  set L := N.log2 with hL
  set s := L - 23 with hs
  set d := q * 2 ^ s with hd
  have hd0 : 0 < d := by positivity
  have h2s : 0 < 2 ^ s := by positivity
  have hm0 : p / d = N / 2 ^ s := by rw [hd, hN, Nat.div_div_eq_div_mul]
  -- The two cases: `N < 2^24` (then `s = 0`) and `2^24 ≤ N` (then `2^(23+s) ≤ N < 2^(24+s)`).
  have hcase : (N < 2 ^ 24 ∧ s = 0) ∨
      (1 ≤ s ∧ s ≤ 253 ∧ 2 ^ (s + 23) ≤ N ∧ N < 2 ^ (s + 24)) := by
    rcases Nat.lt_or_ge N (2 ^ 24) with h | h
    · left
      refine ⟨h, ?_⟩
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [hs, hL, h0, Nat.log2_zero]
      · have : L < 24 := (Nat.log2_lt h0.ne').2 h
        omega
    · right
      have hN0 : N ≠ 0 := by omega
      have hL1 : 24 ≤ L := (Nat.le_log2 hN0).2 h
      have hL2 : L < 277 := (Nat.log2_lt hN0).2 hN2
      have hLlo : 2 ^ L ≤ N := Nat.log2_self_le hN0
      have hLhi : N < 2 ^ (L + 1) := Nat.lt_log2_self
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [show s + 23 = L by omega]; exact hLlo
      · rw [show s + 24 = L + 1 by omega]; exact hLhi
  have hm2 : p / d < 2 ^ 24 := by
    rw [hm0]
    rcases hcase with ⟨h, h0⟩ | ⟨_, _, _, h⟩
    · rw [h0, pow_zero, Nat.div_one]; exact h
    · apply (Nat.div_lt_iff_lt_mul h2s).2
      rw [← pow_add, add_comm]; exact h
  have hm1 : 0 < s → 2 ^ 23 ≤ p / d := by
    intro hs0
    rw [hm0]
    rcases hcase with ⟨_, h0⟩ | ⟨_, _, h, _⟩
    · omega
    · apply (Nat.le_div_iff_mul_le h2s).2
      rw [← pow_add, add_comm]; exact h
  have hs253 : s ≤ 253 := by rcases hcase with ⟨_, h0⟩ | ⟨_, h, _, _⟩ <;> omega
  have hpd := Nat.div_add_mod p d
  have hr := Nat.mod_lt p hd0
  set m₀ := p / d with hm₀
  set r := p % d with hr₀
  -- At the top exponent, the rounded significand stays below `2^24`.
  have htop : s = 253 → m₀ < 2 ^ 24 - 1 ∨ (m₀ = 2 ^ 24 - 1 ∧ 2 * r < d) := by
    intro h253
    have hd' : d = q * 2 ^ 253 := by rw [hd, h253]
    have key : 2 * (d * m₀ + r) < (2 ^ 25 - 1) * d := by rw [hpd, hd']; exact hhi
    rcases Nat.lt_or_ge m₀ (2 ^ 24 - 1) with h | h
    · left; exact h
    · right
      have he : m₀ = 2 ^ 24 - 1 := by omega
      refine ⟨he, ?_⟩
      rw [he] at key
      norm_num at key
      omega
  refine ⟨s, if d < 2 * r ∨ (2 * r = d ∧ m₀ % 2 = 1) then m₀ + 1 else m₀,
    ?_, ?_, hs253, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [roundMag, log2_eq]
    rw [← hN, ← hL, ← hs, ← hd, ← hm₀, ← hr₀]
    apply min_eq_left
    split_ifs <;> simp only [infMag] <;> omega
  · split_ifs <;> omega
  · intro h253
    rcases htop h253 with h | ⟨h, h'⟩ <;> split_ifs <;> omega
  · intro hs0; have := hm1 hs0; split_ifs <;> omega
  · have hdZ : ((q : ℤ) * 2 ^ s) = ((d : ℕ) : ℤ) := by rw [hd]; push_cast; ring
    rw [hdZ]
    have hpdZ : (p : ℤ) = d * m₀ + r := by exact_mod_cast hpd.symm
    have hrZ : (r : ℤ) < d := by exact_mod_cast hr
    split_ifs with h
    · have e : (((m₀ + 1) * d : ℕ) : ℤ) - p = d - r := by push_cast; rw [hpdZ]; ring
      rw [e]
      rcases abs_cases ((d : ℤ) - r) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
    · have e : ((m₀ * d : ℕ) : ℤ) - p = -(r : ℤ) := by push_cast; rw [hpdZ]; ring
      rw [e, abs_neg, abs_of_nonneg (by positivity)]
      omega
  · intro hp
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, pow_zero, mul_one]; exact hp
    · calc 2 ^ 23 * d ≤ m₀ * d := Nat.mul_le_mul_right _ (hm1 h0)
        _ ≤ p := Nat.div_mul_le_self p d
  · intro hp
    have : N < 2 ^ 23 := (Nat.div_lt_iff_lt_mul hq).2 hp
    rcases hcase with ⟨_, h0⟩ | ⟨_, _, h, _⟩
    · exact h0
    · have : 2 ^ 23 ≤ 2 ^ (s + 23) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

/-! ## The encoding of a rounded magnitude -/

/-- The bits `s · 2^23 + m` with `m ≤ 2^24`, `s ≤ 253`, `m < 2^24` when `s = 253` and
`2^23 ≤ m` when `0 < s`, with a sign, are a finite value of magnitude `m · 2^s` units with
that sign (a subnormal or zero when `s = 0` and `m < 2^23`). -/
theorem signed_full (neg : Bool) (s m : ℕ) (hm : m ≤ 2 ^ 24) (hs : s ≤ 253)
    (htop : s = 253 → m < 2 ^ 24) (hlo : 0 < s → 2 ^ 23 ≤ m) :
    units (signed neg (s * 2 ^ 23 + m)) = m * 2 ^ s ∧ signBit (signed neg (s * 2 ^ 23 + m)) = neg ∧
      isFinite (signed neg (s * 2 ^ 23 + m)) = true := by
  have hlt : s * 2 ^ 23 + m < 255 * 2 ^ 23 := by
    rcases Nat.lt_or_ge s 253 with h | h
    · omega
    · have := htop (by omega); omega
  have ht := signed_toNat neg (s * 2 ^ 23 + m) (by omega)
  have hE : expField (signed neg (s * 2 ^ 23 + m)) = (s * 2 ^ 23 + m) / 2 ^ 23 := by
    unfold expField; rw [ht]; split <;> omega
  have hF : fracField (signed neg (s * 2 ^ 23 + m)) = (s * 2 ^ 23 + m) % 2 ^ 23 := by
    unfold fracField; rw [ht]; split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · unfold units
    rw [hE, hF]
    rcases Nat.lt_or_ge m (2 ^ 23) with h | h
    · have hs0 : s = 0 := by
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · exact h0
        · have := hlo h0; omega
      subst hs0
      have e1 : (0 * 2 ^ 23 + m) / 2 ^ 23 = 0 := by omega
      have e2 : (0 * 2 ^ 23 + m) % 2 ^ 23 = m := by omega
      rw [e1, e2]; simp
    · rcases Nat.lt_or_ge m (2 ^ 24) with h' | h'
      · have e1 : (s * 2 ^ 23 + m) / 2 ^ 23 = s + 1 := by omega
        have e2 : (s * 2 ^ 23 + m) % 2 ^ 23 = m - 2 ^ 23 := by omega
        rw [e1, e2, if_neg (by omega), show 2 ^ 23 + (m - 2 ^ 23) = m by omega]
        simp
      · have hm' : m = 2 ^ 24 := by omega
        subst hm'
        have e1 : (s * 2 ^ 23 + 2 ^ 24) / 2 ^ 23 = s + 2 := by omega
        have e2 : (s * 2 ^ 23 + 2 ^ 24) % 2 ^ 23 = 0 := by omega
        rw [e1, e2, if_neg (by omega), show s + 2 - 1 = s + 1 by omega, pow_succ]
        ring
  · unfold signBit; rw [ht]; split <;> simp_all
    omega
  · simp only [isFinite, hE, bne_iff_ne, ne_eq]; omega

/-! ## The standard model with underflow for `ofRat` -/

/-- `p / q` units, read as a real number, below the overflow threshold. -/
theorem below_overflow_nat (p q : ℕ) (hq : 0 < q)
    (h : (p : ℝ) / q / 2 ^ 149 < overflowThreshold) :
    2 * p < (2 ^ 25 - 1) * (q * 2 ^ 253) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold overflowThreshold at h
  rw [div_div, div_lt_iff₀ (by positivity)] at h
  have : (2 : ℝ) * p < (2 ^ 25 - 1) * (q * 2 ^ 253) := by nlinarith
  have e : ((2 ^ 25 - 1 : ℕ) : ℝ) = 2 ^ 25 - 1 := by norm_num
  have : ((2 * p : ℕ) : ℝ) < (((2 ^ 25 - 1) * (q * 2 ^ 253) : ℕ) : ℝ) := by
    push_cast [e]; linarith
  exact_mod_cast this

/-- **The standard model with underflow**: if `t = ±p / q` units is below the overflow
threshold in magnitude, `ofRat` gives a finite value that is `t` rounded (`Rounded`). -/
theorem ofRat_err (neg : Bool) (p q : ℕ) (hq : 0 < q)
    (h : (p : ℝ) / q / 2 ^ 149 < overflowThreshold) :
    isFinite (ofRat neg p q) = true ∧
      Rounded (sgn neg * ((p : ℝ) / q / 2 ^ 149)) (toReal (ofRat neg p q)) := by
  obtain ⟨s, m, hr, hm, hs, htop, hlo, herr, hbig, hsmall⟩ :=
    roundMag_full p q hq (below_overflow_nat p q hq h)
  have hz : ofRat neg p q = signed neg (s * 2 ^ 23 + m) := by rw [ofRat, hr]
  obtain ⟨hu, hsb, hfin⟩ := signed_full neg s m hm hs htop hlo
  rw [hz]
  refine ⟨hfin, ?_⟩
  have hval : toReal (signed neg (s * 2 ^ 23 + m)) = sgn neg * ((m : ℝ) * 2 ^ s / 2 ^ 149) := by
    rw [toReal_eq, hsb, hu]; push_cast; ring
  rw [hval]
  apply Rounded.sgn_mul
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set t : ℝ := (p : ℝ) / q with ht
  have t0 : 0 ≤ t := by positivity
  have herrR : 2 * |(m : ℝ) * (q * 2 ^ s) - p| ≤ q * 2 ^ s := by
    have := (Int.cast_le (R := ℝ)).2 herr
    push_cast at this
    exact this
  have hdiff : |(m : ℝ) * 2 ^ s - t| ≤ 2 ^ s / 2 := by
    have e : (m : ℝ) * 2 ^ s - t = ((m : ℝ) * (q * 2 ^ s) - p) / q := by
      rw [ht]; field_simp; try ring
    rw [e, abs_div, abs_of_pos hq', div_le_iff₀ hq']
    linarith
  have habs : |t / 2 ^ 149| = t / 2 ^ 149 := abs_of_nonneg (by positivity)
  rcases Nat.lt_or_ge p (2 ^ 23 * q) with hp | hp
  · -- a subnormal or zero result: `s = 0`, absolute error at most half a unit
    have hs0 := hsmall hp
    subst hs0
    have htlt : t < 2 ^ 23 := by
      rw [ht, div_lt_iff₀ hq']; exact_mod_cast hp
    refine ⟨0, ((m : ℝ) * 2 ^ (0 : ℕ) - t) / 2 ^ 149, by simp [u_pos.le], ?_, ?_, fun _ => rfl, ?_⟩
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149)]
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ (2 : ℝ) ^ 0 / 2 := hdiff
        _ = 1 / 2 ^ 150 * 2 ^ 149 := by norm_num
    · intro hn
      rw [habs] at hn
      exfalso
      have : t / 2 ^ 149 < 1 / 2 ^ 126 := by
        rw [div_lt_iff₀ (by positivity)]
        calc t < 2 ^ 23 := htlt
          _ = 1 / 2 ^ 126 * 2 ^ 149 := by norm_num
      linarith
    · ring
  · -- a normal result: relative error at most `u`
    have hbigR : (2 : ℝ) ^ 23 * (q * 2 ^ s) ≤ p := by exact_mod_cast hbig hp
    have htpos : (2 : ℝ) ^ 23 * 2 ^ s ≤ t := by
      rw [ht, le_div_iff₀ hq']; linarith
    have tpos : 0 < t := lt_of_lt_of_le (by positivity) htpos
    refine ⟨((m : ℝ) * 2 ^ s - t) / t, 0, ?_, by simp, fun _ => rfl, ?_, ?_⟩
    · rw [abs_div, abs_of_pos tpos, div_le_iff₀ tpos]
      calc |(m : ℝ) * 2 ^ s - t| ≤ 2 ^ s / 2 := hdiff
        _ = u * (2 ^ 23 * 2 ^ s) := by unfold u; ring
        _ ≤ u * t := mul_le_mul_of_nonneg_left htpos u_pos.le
    · intro hn
      rw [habs] at hn
      exfalso
      have : (2 : ℝ) ^ 23 ≤ t := le_trans (by
        have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
        nlinarith) htpos
      have : 1 / 2 ^ 126 ≤ t / 2 ^ 149 := by
        rw [le_div_iff₀ (by positivity)]
        calc 1 / 2 ^ 126 * 2 ^ 149 = (2 : ℝ) ^ 23 := by norm_num
          _ ≤ t := this
      linarith
    · field_simp
      ring

/-! ## Per operation -/

theorem lt_overflow_of_sgn {b : Bool} {v : ℝ} (hv : 0 ≤ v) (h : |sgn b * v| < overflowThreshold) :
    v < overflowThreshold := by
  rwa [abs_sgn_mul, abs_of_nonneg hv] at h

/-- **`*` over the whole finite range**: for finite `x`, `y` whose exact product is below the
overflow threshold in magnitude, `Binary32.mul x y` is finite and is the product rounded
(`Rounded`): relative error at most `u` for a normal product, absolute error at most
`2^-150` for a subnormal or zero product. -/
theorem mul_err (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x * toReal y| < overflowThreshold) :
    isFinite (mul x y) = true ∧ Rounded (toReal x * toReal y) (toReal (mul x y)) := by
  have e : mul x y = ofRat (signBit x != signBit y) (units x * units y) (2 ^ 149) := by
    simp [mul, mulWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
      not_isInf_of_isFinite hx, not_isInf_of_isFinite hy]
  have hv : toReal x * toReal y = sgn (signBit x != signBit y) *
      (((units x * units y : ℕ) : ℝ) / ((2 ^ 149 : ℕ) : ℝ) / 2 ^ 149) := by
    rw [toReal_eq, toReal_eq]; unfold sgn
    cases signBit x <;> cases signBit y <;> simp <;> ring
  rw [hv] at h ⊢
  rw [e]
  exact ofRat_err _ _ _ (by positivity) (lt_overflow_of_sgn (by positivity) h)

/-- **`/` over the whole finite range**: for finite `x` and finite nonzero `y` whose exact
quotient is below the overflow threshold in magnitude, `Binary32.div x y` is finite and is
the quotient rounded (`Rounded`). -/
theorem div_err (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (hy0 : toReal y ≠ 0) (h : |toReal x / toReal y| < overflowThreshold) :
    isFinite (div x y) = true ∧ Rounded (toReal x / toReal y) (toReal (div x y)) := by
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
  exact ofRat_err _ _ _ (Nat.pos_of_ne_zero huy) (lt_overflow_of_sgn (by positivity) h)

theorem toReal_zero (b : Bool) : toReal (zero b) = 0 := by
  obtain ⟨hu, -, -⟩ := signed_full b 0 0 (by norm_num) (by norm_num) (by omega) (by omega)
  have : zero b = signed b (0 * 2 ^ 23 + 0) := rfl
  rw [this, toReal_eq, hu]; simp

theorem isFinite_zero (b : Bool) : isFinite (zero b) = true :=
  (signed_full b 0 0 (by norm_num) (by norm_num) (by omega) (by omega)).2.2

/-- **`+` over the whole finite range**: for finite `x`, `y` whose exact sum is below the
overflow threshold in magnitude, `Binary32.add x y` is finite and is the sum rounded
(`Rounded`); an exact zero sum gives a zero. -/
theorem add_err (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x + toReal y| < overflowThreshold) :
    isFinite (add x y) = true ∧ Rounded (toReal x + toReal y) (toReal (add x y)) := by
  set S := signedUnits x + signedUnits y with hS
  have hsum : toReal x + toReal y = (S : ℝ) / 2 ^ 149 := by
    unfold toReal; rw [hS]; push_cast; ring
  by_cases hS0 : S = 0
  · have e : add x y = zero (signBit x && signBit y) := by
      simp only [add, addWith, not_isNaN_of_isFinite hx, not_isNaN_of_isFinite hy,
        not_isInf_of_isFinite hx, not_isInf_of_isFinite hy, Bool.false_or, Bool.false_eq_true,
        if_false, roundSum, ← hS, if_pos hS0]
    rw [e, hsum, hS0]
    refine ⟨isFinite_zero _, 0, 0, by simp [u_pos.le], by simp, fun _ => rfl, fun _ => rfl, ?_⟩
    rw [toReal_zero]; simp
  · have e : add x y = ofRat (decide (S < 0)) S.natAbs 1 := by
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
    exact ofRat_err _ _ _ (by norm_num) (lt_overflow_of_sgn (by positivity) h)

/-- **`-` over the whole finite range**: for finite `x`, `y` whose exact difference is below
the overflow threshold in magnitude, `Binary32.sub x y` is finite and is the difference
rounded (`Rounded`). -/
theorem sub_err (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x - toReal y| < overflowThreshold) :
    isFinite (sub x y) = true ∧ Rounded (toReal x - toReal y) (toReal (sub x y)) := by
  have e : sub x y = add x (neg y) := rfl
  have hn : toReal x - toReal y = toReal x + toReal (neg y) := by rw [toReal_neg]; ring
  rw [e, hn]
  rw [hn] at h
  exact add_err x (neg y) hx (by rw [isFinite_neg]; exact hy) h

/-- **A decimal literal over the whole finite range**: if `m / 10^e` is below the overflow
threshold, `Binary32.ofDecimal m e` is finite and is `m / 10^e` rounded (`Rounded`). -/
theorem ofDecimal_err (m e : ℕ) (h : (m : ℝ) / 10 ^ e < overflowThreshold) :
    isFinite (ofDecimal m e) = true ∧ Rounded ((m : ℝ) / 10 ^ e) (toReal (ofDecimal m e)) := by
  have hv : (m : ℝ) / 10 ^ e = sgn false * (((m * 2 ^ 149 : ℕ) : ℝ) / ((10 ^ e : ℕ) : ℝ) / 2 ^ 149) := by
    unfold sgn; simp; field_simp; ring
  have h' : |(m : ℝ) / 10 ^ e| < overflowThreshold := by
    rw [abs_of_nonneg (by positivity)]; exact h
  rw [hv] at h' ⊢
  exact ofRat_err false _ _ (by positivity) (lt_overflow_of_sgn (by positivity) h')

end Binary32Real
