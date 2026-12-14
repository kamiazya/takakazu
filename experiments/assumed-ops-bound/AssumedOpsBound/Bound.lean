import Binary32Real.Exp
import Binary32Real.Convert
import AssumedOps.Channel

/-!
# The stated bounds of `exp` against `Real.exp`, and the channel's composed error bound

The contracts of `exp` are stated on the domain `D` (`InDomain`): finite `x` with `|x| ≤ 87`,
where `e^x` and its neighbourhood are normal. Outside `D` they permit every result, a NaN
included: **the contract says nothing outside the domain**, and every bound below carries the
hypotheses that keep the call's argument in `D`.

* `expContract c`: on `D`, a permitted result `z` is finite with `|z - e^x| ≤ c(x)·u·e^x`,
  `u = 2^-24`.
* `rustExp = expContract 2` (at most 1 ULP of `e^x`, `2^-23·e^x`): the bound this experiment
  states for Rust's `f32::exp` on x86_64 Linux, where it is a call of the C library's `expf`.
  Rust's documentation states no precision for `f32::exp`; this is an assumption.
* `wgslExp = expContract (2·(3 + 2|x|))`: WGSL's `3 + 2·|x|` ULP (WGSL § 15.7.4.1, § 17.5.23),
  read with a ULP of at most `2^-23·e^x`; an assumption about WGSL implementations.

Theorems:

* `rustExp_sub_wgslExp`: `rustExp` permits at most what `wgslExp` permits.
* `poly_meets_wgslExp` (non-vacuity): for every `x ∈ D`, the library's proven `exp` program
  (`Evidentc.Ir.Exp.value Binary32.rne x`, bound `Binary32Real.exp_f32_error`) returns a
  result that `wgslExp` permits.
* `three_not_wgslExp`, `three_not_rustExp` (exclusion): `3.0` is not a permitted `exp(1.0)`.
* **H4** `channel_error_rust`, `channel_error_wgsl`: on the model's domain (`paper`, `wash` in
  `[2^-8, 1]`, `v`, `k ≥ 0` finite with `v·k ≤ 16`), every result that `Channel.program`
  permits under `rustExp` is finite and within `21·u` relative of `paper·wash·e^(-v·k)`, and
  under `wgslExp` within `89·u`. These are bounds in the IR's semantics (`Binary32.rne`), with
  the call under the contract.

`exactRat_grid` and `units_grid` are copied from `ExpF32.SinCosBound` of `experiments/exp-f32`,
so that this package does not require that one (whose other proofs it does not need); they give
the exactness of `0.0 - a`.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace AssumedOps.Bound

open Evidentc Evidentc.Binary32 Binary32Real Evidentc.Assumed AssumedOps

/-- The domain of the contracts of `exp`: finite `x` with `|x| ≤ 87`. -/
def InDomain (x : BitVec 32) : Prop := isFinite x = true ∧ |toReal x| ≤ 87

/-- The contract of `exp` with the relative bound `c(x)·u` on `InDomain`; every other call,
and every call outside the domain, may return anything. -/
noncomputable def expContract (c : ℝ → ℝ) : Contract (BitVec 32) where
  allowed op xs z := op = expOp → ∀ x, xs = [x] → InDomain x →
    isFinite z = true ∧ |toReal z - Real.exp (toReal x)| ≤ c (toReal x) * u * Real.exp (toReal x)

/-- The bound stated for Rust's `f32::exp` on x86_64 Linux: 1 ULP, `2·u` relative. -/
noncomputable def rustExp : Contract (BitVec 32) := expContract fun _ => 2

/-- WGSL's `3 + 2·|x|` ULP, `2·(3 + 2·|x|)·u` relative. -/
noncomputable def wgslExp : Contract (BitVec 32) := expContract fun x => 2 * (3 + 2 * |x|)

/-- A contract with a smaller bound permits less. -/
theorem expContract_sub {c d : ℝ → ℝ} (h : ∀ x, |x| ≤ 87 → c x ≤ d x) :
    (expContract c).Sub (expContract d) := by
  intro op xs z hz hop x hx hd
  obtain ⟨hf, hb⟩ := hz hop x hx hd
  refine ⟨hf, hb.trans ?_⟩
  have h1 := h _ hd.2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 u_pos.le) (Real.exp_pos _).le

theorem rustExp_sub_wgslExp : rustExp.Sub wgslExp :=
  expContract_sub fun x _ => by have := abs_nonneg x; linarith

/-- **Non-vacuity.** On the domain, the library's proven `exp` program returns a result that
the WGSL contract permits: the contract has a realization that is proven, not assumed. -/
theorem poly_meets_wgslExp (x : BitVec 32) (hd : InDomain x) :
    ∃ z, Ir.Exp.value Binary32.rne x = some z ∧ wgslExp.allowed expOp [x] z := by
  obtain ⟨z, hz, hf, hb⟩ := exp_f32_error x hd.1 hd.2
  rw [Ir.Exp.program_eval] at hz
  refine ⟨z, hz, fun _ x' hx' _ => ?_⟩
  cases hx'
  refine ⟨hf, hb.trans ?_⟩
  have := abs_nonneg (toReal x)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (6 : ℝ) ≤ 2 * (3 + 2 * |toReal x|) by linarith) u_pos.le) (Real.exp_pos _).le

theorem toReal_one : toReal 0x3F800000 = 1 := by
  have h1 : units 0x3F800000 = 2 ^ 149 := by rfl
  have h2 : signBit 0x3F800000 = false := by decide
  rw [toReal_eq, h1, h2]; norm_num [sgn]

theorem toReal_three : toReal 0x40400000 = 3 := by
  have h1 : units 0x40400000 = 3 * 2 ^ 149 := by rfl
  have h2 : signBit 0x40400000 = false := by decide
  rw [toReal_eq, h1, h2]; norm_num [sgn]

/-- **Exclusion.** `3.0` is not a result that the WGSL contract permits for `exp(1.0)`
(`|3 - e| > 0.28`, and the bound is `10·u·e`), so the contract is not the trivial relation. -/
theorem three_not_wgslExp : ¬ wgslExp.allowed expOp [0x3F800000] 0x40400000 := by
  intro h
  have hd : InDomain 0x3F800000 := ⟨by decide, by rw [toReal_one]; norm_num⟩
  obtain ⟨-, hb⟩ := h rfl _ rfl hd
  rw [toReal_one, toReal_three] at hb
  have he := Real.exp_one_lt_d9
  have := le_abs_self (3 - Real.exp 1)
  norm_num [u] at hb
  nlinarith

theorem three_not_rustExp : ¬ rustExp.allowed expOp [0x3F800000] 0x40400000 :=
  fun h => three_not_wgslExp (rustExp_sub_wgslExp _ _ _ h)

/-! ## Exactness of `0.0 - a` (copied from `ExpF32.SinCosBound`) -/

/-- `j·2^e` units with `j < 2^24` is a finite binary32 value: rounding gives it back. -/
theorem exactRat_grid (j e : ℕ) (hj : j < 2 ^ 24) (he : e ≤ 253) :
    exactRat (j * 2 ^ e) 1 = true := by
  have hp : j * 2 ^ e ≤ (2 ^ 24 - 1) * 2 ^ 253 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) he)
  have hhi : 2 * (j * 2 ^ e) < (2 ^ 25 - 1) * (1 * 2 ^ 253) := by norm_num at hp ⊢; omega
  obtain ⟨s, m, hr, hm, hs, htop, hlo, herr, hbig, hsmall⟩ :=
    roundMag_full (j * 2 ^ e) 1 (by norm_num) hhi
  set A : ℤ := ((m * (1 * 2 ^ s) : ℕ) : ℤ) - ((j * 2 ^ e : ℕ) : ℤ) with hA
  have hA1 : 2 * A ≤ 1 * 2 ^ s := by have := le_abs_self A; push_cast at herr ⊢; linarith
  have hA2 : -(1 * 2 ^ s) ≤ 2 * A := by have := neg_abs_le A; push_cast at herr ⊢; linarith
  have hms : m * 2 ^ s = j * 2 ^ e := by
    rcases Nat.lt_or_ge (j * 2 ^ e) (2 ^ 23) with h | h
    · have := hsmall (by simpa using h)
      subst this
      simp only [hA, pow_zero, mul_one, one_mul, Nat.cast_mul, Nat.cast_pow] at hA1 hA2 ⊢
      push_cast at hA1 hA2
      have : (m : ℤ) = ((j * 2 ^ e : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this
    · have h2 := hbig (by simpa using h)
      have hse : s ≤ e := by
        by_contra hc
        have h3 : 2 ^ 24 * 2 ^ e ≤ 2 ^ 23 * 2 ^ s :=
          calc 2 ^ 24 * 2 ^ e = 2 ^ 23 * 2 ^ (e + 1) := by ring
            _ ≤ 2 ^ 23 * 2 ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h4 : j * 2 ^ e < 2 ^ 24 * 2 ^ e := Nat.mul_lt_mul_of_pos_right hj (by positivity)
        simp only [one_mul] at h2
        omega
      obtain ⟨d, rfl⟩ : ∃ d, e = s + d := ⟨e - s, by omega⟩
      have hpos : (0 : ℤ) < 2 ^ s := by positivity
      have e1 : A = ((m : ℤ) - (j * 2 ^ d : ℕ)) * 2 ^ s := by
        rw [hA]; push_cast; ring
      rw [e1] at hA1 hA2
      have b1 : 2 * ((m : ℤ) - (j * 2 ^ d : ℕ)) ≤ 1 :=
        le_of_mul_le_mul_right (by linarith) hpos
      have b2 : -1 ≤ 2 * ((m : ℤ) - (j * 2 ^ d : ℕ)) :=
        le_of_mul_le_mul_right (by linarith) hpos
      have : (m : ℤ) = (j * 2 ^ d : ℕ) := by omega
      have : m = j * 2 ^ d := by exact_mod_cast this
      rw [this, pow_add]; ring
  have hb : s * 2 ^ 23 + m < infMag := by
    simp only [infMag]
    rcases Nat.lt_or_ge s 253 with h | h
    · omega
    · have := htop (by omega); omega
  obtain ⟨hu, -, -⟩ := signed_full false s m hm hs htop hlo
  simp only [exactRat, hr, hb, decide_true, Bool.true_and, beq_iff_eq, mul_one]
  have : signed false (s * 2 ^ 23 + m) = BitVec.ofNat 32 (s * 2 ^ 23 + m) := rfl
  rw [← this, hu, hms]

/-- The units of a finite value are `j·2^e` with `j < 2^24` and `e ≤ 253`. -/
theorem units_grid (x : BitVec 32) (hx : isFinite x = true) :
    ∃ j e : ℕ, units x = j * 2 ^ e ∧ j < 2 ^ 24 ∧ e ≤ 253 := by
  have hE : expField x ≠ 255 := by simpa [isFinite] using hx
  have hE' : expField x < 256 := by unfold expField; omega
  have hF : fracField x < 2 ^ 23 := by unfold fracField; omega
  by_cases h0 : expField x = 0
  · exact ⟨fracField x, 0, by simp [units, h0], by omega, by omega⟩
  · exact ⟨2 ^ 23 + fracField x, expField x - 1, by simp [units, h0], by omega, by omega⟩

/-- The literal `0.0`. -/
theorem zero_lit : isFinite (ofDecimal 0 1) = true ∧ toReal (ofDecimal 0 1) = 0 := by
  have h : signedUnits (ofDecimal 0 1) = 0 := by decide
  refine ⟨by decide, ?_⟩
  unfold toReal; rw [h]; norm_num

/-- `0.0 - a` is `-a` up to `2^-150`: exactly `-a` when `a ≠ 0` (`sub_exact`), and a result of
magnitude at most `2^-150`, so `±0`, when `a = 0`. -/
theorem zero_sub (a : BitVec 32) (ha : isFinite a = true) :
    isFinite (sub (ofDecimal 0 1) a) = true ∧
      |toReal (sub (ofDecimal 0 1) a) + toReal a| ≤ 1 / 2 ^ 150 := by
  obtain ⟨hzf, hz⟩ := zero_lit
  by_cases h0 : units a = 0
  · have hta : toReal a = 0 := by rw [toReal_eq, h0]; simp
    obtain ⟨hf, hr⟩ := sub_err _ a hzf ha (by rw [hz, hta]; norm_num [overflowThreshold])
    refine ⟨hf, ?_⟩
    have := hr.abs_sub_le
    rw [hz, hta] at this
    rw [hta]
    simpa using this
  · have hsu0 : signedUnits (ofDecimal 0 1) = 0 := by decide
    have hun : units (neg a) = units a := by
      simp only [units, expField_neg, fracField_neg]
    have hS : (signedUnits (ofDecimal 0 1) + signedUnits (neg a)).natAbs = units a := by
      rw [hsu0, zero_add]; unfold signedUnits; rw [hun]; split <;> simp
    have hSne : signedUnits (ofDecimal 0 1) + signedUnits (neg a) ≠ 0 := by
      intro h; rw [h] at hS; exact h0 hS.symm
    obtain ⟨j, e, hu, hj, he⟩ := units_grid a ha
    have hex : subExact (ofDecimal 0 1) a = true := by
      simp only [subExact, addExact, hzf, isFinite_neg, ha, Bool.true_and, if_neg hSne, hS, hu]
      exact exactRat_grid j e hj he
    obtain ⟨hf, hv⟩ := sub_exact _ a hex
    refine ⟨hf, ?_⟩
    rw [hv, hz]; norm_num

/-! ## The composed bound of the channel -/

/-- Two relative errors compose: `|(1 + a)(1 + b) - 1| ≤ (1 + A)(1 + B) - 1`. -/
theorem err_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |(1 + a) * (1 + b) - 1| ≤ (1 + A) * (1 + B) - 1 := by
  have hA : 0 ≤ A := (abs_nonneg a).trans ha
  have hB : 0 ≤ B := (abs_nonneg b).trans hb
  rw [show (1 + a) * (1 + b) - 1 = a + b + a * b by ring,
    show (1 + A) * (1 + B) - 1 = A + B + A * B by ring]
  calc |a + b + a * b| ≤ |a| + |b| + |a| * |b| := by
        rw [← abs_mul]; exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ A + B + A * B := by gcongr

/-- `|e^s - 1| ≤ |s| + |s|²` for `|s| ≤ 1` (`Real.exp_bound` with two terms). -/
theorem exp_sub_one {s : ℝ} (hs : |s| ≤ 1) : |Real.exp s - 1| ≤ |s| + |s| ^ 2 := by
  have h := Real.exp_bound hs (n := 2) (by norm_num)
  simp [Finset.sum_range_succ] at h
  calc |Real.exp s - 1| = |(Real.exp s - (1 + s)) + s| := by ring_nf
    _ ≤ |Real.exp s - (1 + s)| + |s| := abs_add_le _ _
    _ ≤ |s| ^ 2 * (3 / 4) + |s| := by
        gcongr
        convert h using 2 <;> norm_num
    _ ≤ |s| + |s| ^ 2 := by nlinarith [sq_nonneg |s|]

/-- The argument: `y = 0.0 - fl(v·k)` is within `16.00001·u` of `-v·k`. -/
theorem arg_close {X A Y : ℝ} (hX : X ≤ 16) (hA : |A - X| ≤ u * X + 1 / 2 ^ 150)
    (hY : |Y + A| ≤ 1 / 2 ^ 150) : |Y + X| ≤ 1600001 / 100000 * u := by
  have h1 : |Y + X| ≤ |Y + A| + |A - X| := by
    rw [show Y + X = (Y + A) - (A - X) by ring]; exact abs_sub _ _
  have h2 : u * X ≤ 16 * u := by have := u_pos; nlinarith
  have h3 : (2 : ℝ) / 2 ^ 150 ≤ 1 / 100000 * u := by unfold u; norm_num
  linarith

/-- The factor `e^(y + v·k) = 1 + σ`, with `|σ| ≤ 16.0001·u`. -/
theorem sigma_le {s : ℝ} (hs : |s| ≤ 1600001 / 100000 * u) :
    |Real.exp s - 1| ≤ 160001 / 10000 * u := by
  have hs1 : |s| ≤ 1 := hs.trans (by unfold u; norm_num)
  have h := exp_sub_one hs1
  have h2 : |s| ^ 2 ≤ (1600001 / 100000 * u) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h3 : (1600001 / 100000 * u) ^ 2 ≤ 9 / 100000 * u := by unfold u; norm_num
  linarith

/-- The relative error `θ` of the call. -/
theorem theta_le {E z c cm : ℝ} (hE : 0 < E) (hz : |z - E| ≤ c * u * E) (hc : c ≤ cm) :
    |z / E - 1| ≤ cm * u := by
  have : z / E - 1 = (z - E) / E := by field_simp
  rw [this, abs_div, abs_of_pos hE, div_le_iff₀ hE]
  exact hz.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc u_pos.le) hE.le)

/-- The last product is in the normal range. -/
theorem prod_inRange {PW E δ θ : ℝ} (hPW1 : 1 / 2 ^ 16 ≤ PW) (hPW2 : PW ≤ 1)
    (hE1 : 1 / 2 ^ 25 ≤ E) (hE2 : E ≤ 2 ^ 25) (hδ : |δ| ≤ 1 / 1000) (hθ : |θ| ≤ 1 / 1000) :
    InRange (PW * (1 + δ) * (E * (1 + θ))) := by
  obtain ⟨hδ1, hδ2⟩ := abs_le.1 hδ
  obtain ⟨hθ1, hθ2⟩ := abs_le.1 hθ
  have a1 : 1 / 2 ^ 17 ≤ PW * (1 + δ) := by nlinarith
  have a2 : PW * (1 + δ) ≤ 2 := by nlinarith
  have b1 : 1 / 2 ^ 26 ≤ E * (1 + θ) := by nlinarith
  have b2 : E * (1 + θ) ≤ 2 ^ 26 := by nlinarith
  have lo : 1 / 2 ^ 126 ≤ PW * (1 + δ) * (E * (1 + θ)) :=
    calc (1 : ℝ) / 2 ^ 126 ≤ (1 / 2 ^ 17) * (1 / 2 ^ 26) := by norm_num
      _ ≤ _ := mul_le_mul a1 b1 (by norm_num) (by linarith)
  have hi : PW * (1 + δ) * (E * (1 + θ)) < 2 ^ 127 :=
    calc PW * (1 + δ) * (E * (1 + θ)) ≤ 2 * 2 ^ 26 := mul_le_mul a2 b2 (by linarith) (by norm_num)
      _ < 2 ^ 127 := by norm_num
  have hpos : 0 < PW * (1 + δ) * (E * (1 + θ)) := lt_of_lt_of_le (by norm_num) lo
  exact ⟨by rw [abs_of_pos hpos]; exact lo, by rw [abs_of_pos hpos]; exact hi⟩

/-- `e^x` on `|x| ≤ 16.001` is between `2^-25` and `2^25`. -/
theorem exp_range {x : ℝ} (hx : |x| ≤ 16001 / 1000) :
    1 / 2 ^ 25 ≤ Real.exp x ∧ Real.exp x ≤ 2 ^ 25 := by
  have hup : Real.exp 17 ≤ 2 ^ 25 := by
    have := Real.exp_one_lt_d9
    calc Real.exp 17 = Real.exp 1 ^ 17 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 17 := pow_le_pow_left₀ (Real.exp_pos _).le this.le 17
      _ ≤ 2 ^ 25 := by norm_num
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  constructor
  · have : Real.exp (-17) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
    have h3 : 1 / 2 ^ 25 ≤ Real.exp (-17) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hup
    linarith
  · exact (Real.exp_le_exp.2 (by linarith)).trans hup

/-- The four relative errors of the channel. -/
theorem four_err {δ2 σ θ δ3 cm : ℝ} (h2 : |δ2| ≤ u) (hσ : |σ| ≤ 160001 / 10000 * u)
    (hθ : |θ| ≤ cm * u) (h3 : |δ3| ≤ u) :
    |(1 + δ2) * (1 + σ) * (1 + θ) * (1 + δ3) - 1| ≤
      (1 + u) ^ 2 * (1 + 160001 / 10000 * u) * (1 + cm * u) - 1 := by
  have e1 := err_mul h2 hσ
  have e2 := err_mul e1 hθ
  have e3 := err_mul e2 h3
  simp only [add_sub_cancel] at e3
  calc |(1 + δ2) * (1 + σ) * (1 + θ) * (1 + δ3) - 1| ≤ _ := e3
    _ = (1 + u) ^ 2 * (1 + 160001 / 10000 * u) * (1 + cm * u) - 1 := by ring

/-- **The composed bound, for a contract of `exp` with a bound at most `cm·u` on `|x| ≤ 16.001`.**
On the model's domain, every result that the channel permits under `expContract c` is finite and
within `((1 + u)²(1 + 16.0001·u)(1 + cm·u) - 1)` relative of `paper·wash·e^(-v·k)`. -/
theorem channel_error (c : ℝ → ℝ) (cm : ℝ) (hc : ∀ x, |x| ≤ 16001 / 1000 → c x ≤ cm)
    (hcm : cm ≤ 1000) (paper wash v k z : BitVec 32)
    (hp : isFinite paper = true) (hw : isFinite wash = true) (hv : isFinite v = true)
    (hk : isFinite k = true)
    (hp1 : 1 / 2 ^ 8 ≤ toReal paper) (hp2 : toReal paper ≤ 1)
    (hw1 : 1 / 2 ^ 8 ≤ toReal wash) (hw2 : toReal wash ≤ 1)
    (hv0 : 0 ≤ toReal v) (hk0 : 0 ≤ toReal k) (hvk : toReal v * toReal k ≤ 16)
    (hz : Channel.program.Permits Binary32.rne (expContract c) [.inr paper, .inr wash, .inr v, .inr k] z) :
    isFinite z = true ∧
      |toReal z - toReal paper * toReal wash * Real.exp (-(toReal v * toReal k))| ≤
        ((1 + u) ^ 2 * (1 + 160001 / 10000 * u) * (1 + cm * u) - 1) *
          (toReal paper * toReal wash * Real.exp (-(toReal v * toReal k))) := by
  rw [Channel.program_permits] at hz
  obtain ⟨e, hal, rfl⟩ := hz
  have hX0 : 0 ≤ toReal v * toReal k := mul_nonneg hv0 hk0
  -- `a = v * k`, rounded.
  obtain ⟨haf, har⟩ := mul_err v k hv hk (by
    rw [abs_of_nonneg hX0]; unfold overflowThreshold; linarith)
  have haX := har.abs_sub_le
  rw [abs_of_nonneg hX0] at haX
  -- `y = 0.0 - a`, exact up to `2^-150`, so within `16.00001·u` of `-v·k`.
  obtain ⟨hyf, hya⟩ := zero_sub _ haf
  have hs := arg_close hvk haX hya
  generalize hY : toReal (Binary32.sub (ofDecimal 0 1) (Binary32.mul v k)) = Y at hs hya
  have hYb : |Y| ≤ 16001 / 1000 := by
    have h1 := abs_sub_abs_le_abs_sub Y (-(toReal v * toReal k))
    rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hX0] at h1
    have : 1600001 / 100000 * u ≤ 1 / 1000 := by unfold u; norm_num
    linarith
  have hdom : InDomain (Binary32.sub (ofDecimal 0 1) (Binary32.mul v k)) :=
    ⟨hyf, by rw [hY]; linarith⟩
  -- The call.
  obtain ⟨hef, heb⟩ := hal rfl _ rfl hdom
  replace heb : |toReal e - Real.exp Y| ≤ c Y * u * Real.exp Y := by rw [← hY]; exact heb
  have hEpos := Real.exp_pos Y
  have hθ := theta_le hEpos heb (hc Y hYb)
  have he_eq : toReal e = Real.exp Y * (1 + (toReal e / Real.exp Y - 1)) := by field_simp; ring
  generalize toReal e / Real.exp Y - 1 = θ at hθ he_eq
  -- `e^y = e^(-v·k)·(1 + σ)`.
  have hσ := sigma_le hs
  have hEσ : Real.exp Y = Real.exp (-(toReal v * toReal k)) * (1 + (Real.exp (Y + toReal v * toReal k) - 1)) := by
    rw [add_sub_cancel, ← Real.exp_add]; ring_nf
  generalize Real.exp (Y + toReal v * toReal k) - 1 = σ at hσ hEσ
  -- `pw = paper * wash`, normal.
  have hPW1 : 1 / 2 ^ 16 ≤ toReal paper * toReal wash :=
    calc (1 : ℝ) / 2 ^ 16 = (1 / 2 ^ 8) * (1 / 2 ^ 8) := by norm_num
      _ ≤ _ := mul_le_mul hp1 hw1 (by norm_num) (by linarith)
  have hPW2 : toReal paper * toReal wash ≤ 1 := mul_le_one₀ hp2 (by linarith) hw2
  obtain ⟨hpwf, -, δ2, hδ2, hpw⟩ := mul_rel paper wash hp hw
    ⟨by rw [abs_of_pos (by linarith)]; linarith, by rw [abs_of_pos (by linarith)]; linarith⟩
  -- `z = pw * e`, normal.
  have hcmu : cm * u ≤ 1 / 1000 := by
    have : cm * u ≤ 1000 * u := mul_le_mul_of_nonneg_right hcm u_pos.le
    have : (1000 : ℝ) * u ≤ 1 / 1000 := by unfold u; norm_num
    linarith
  have hu' : u ≤ 1 / 1000 := by unfold u; norm_num
  obtain ⟨hE1, hE2⟩ := exp_range hYb
  have hrange := prod_inRange hPW1 hPW2 hE1 hE2 (hδ2.trans hu') (hθ.trans hcmu)
  rw [← hpw, ← he_eq] at hrange
  obtain ⟨hzf, -, δ3, hδ3, hzv⟩ := mul_rel _ e hpwf hef hrange
  refine ⟨hzf, ?_⟩
  show |toReal (Binary32.mul (Binary32.mul paper wash) e) - _| ≤ _
  -- The relative error.
  have hRpos : 0 < toReal paper * toReal wash * Real.exp (-(toReal v * toReal k)) :=
    mul_pos (by linarith) (Real.exp_pos _)
  have hz_eq : toReal (Binary32.mul (Binary32.mul paper wash) e) =
      toReal paper * toReal wash * Real.exp (-(toReal v * toReal k)) *
        ((1 + δ2) * (1 + σ) * (1 + θ) * (1 + δ3)) := by
    rw [hzv, hpw, he_eq, hEσ]; ring
  rw [hz_eq, ← mul_sub_one, abs_mul, abs_of_pos hRpos, mul_comm]
  exact mul_le_mul_of_nonneg_right (four_err hδ2 hσ hθ hδ3) hRpos.le


/-- **H4 under the Rust contract.** Within `21·u` relative. -/
theorem channel_error_rust (paper wash v k z : BitVec 32)
    (hp : isFinite paper = true) (hw : isFinite wash = true) (hv : isFinite v = true)
    (hk : isFinite k = true)
    (hp1 : 1 / 2 ^ 8 ≤ toReal paper) (hp2 : toReal paper ≤ 1)
    (hw1 : 1 / 2 ^ 8 ≤ toReal wash) (hw2 : toReal wash ≤ 1)
    (hv0 : 0 ≤ toReal v) (hk0 : 0 ≤ toReal k) (hvk : toReal v * toReal k ≤ 16)
    (hz : Channel.program.Permits Binary32.rne rustExp [.inr paper, .inr wash, .inr v, .inr k] z) :
    isFinite z = true ∧
      |toReal z - toReal paper * toReal wash * Real.exp (-(toReal v * toReal k))| ≤
        21 * u * (toReal paper * toReal wash * Real.exp (-(toReal v * toReal k))) := by
  obtain ⟨hf, hb⟩ := channel_error (fun _ => 2) 2 (fun _ _ => le_rfl) (by norm_num) paper wash v k z
    hp hw hv hk hp1 hp2 hw1 hw2 hv0 hk0 hvk hz
  refine ⟨hf, hb.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (by linarith)
    (by linarith)) (Real.exp_pos _).le))⟩
  unfold u; norm_num

/-- **H4 under the WGSL contract.** Within `89·u` relative. -/
theorem channel_error_wgsl (paper wash v k z : BitVec 32)
    (hp : isFinite paper = true) (hw : isFinite wash = true) (hv : isFinite v = true)
    (hk : isFinite k = true)
    (hp1 : 1 / 2 ^ 8 ≤ toReal paper) (hp2 : toReal paper ≤ 1)
    (hw1 : 1 / 2 ^ 8 ≤ toReal wash) (hw2 : toReal wash ≤ 1)
    (hv0 : 0 ≤ toReal v) (hk0 : 0 ≤ toReal k) (hvk : toReal v * toReal k ≤ 16)
    (hz : Channel.program.Permits Binary32.rne wgslExp [.inr paper, .inr wash, .inr v, .inr k] z) :
    isFinite z = true ∧
      |toReal z - toReal paper * toReal wash * Real.exp (-(toReal v * toReal k))| ≤
        89 * u * (toReal paper * toReal wash * Real.exp (-(toReal v * toReal k))) := by
  obtain ⟨hf, hb⟩ := channel_error (fun x => 2 * (3 + 2 * |x|)) (70004 / 1000)
    (fun x hx => by linarith) (by norm_num) paper wash v k z
    hp hw hv hk hp1 hp2 hw1 hw2 hv0 hk0 hvk hz
  refine ⟨hf, hb.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (by linarith)
    (by linarith)) (Real.exp_pos _).le))⟩
  unfold u; norm_num

end AssumedOps.Bound
