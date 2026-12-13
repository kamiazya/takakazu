import AssumedOpsBound.Bound
import ExpRealizationChoice.Controls

/-!
# The bound layer: the table's numbers against `Real.exp`

* **H2** `poly_channel_error`: on the model domain `M` (`InM`), the channel with the library's
  `exp` program inlined has a value in the IR's semantics (`Binary32.rne`), and it is finite and
  within `25·u` relative of `paper·wash·e^(−v·k)`. From `Binary32Real.exp_f32_error` (the
  program within `6·u`), `AssumedOps.Bound.channel_error` with `cm = 6`, and H1
  (`poly_iff_permits`).
* **H3** `table_sound`: every Rust row of `table` with a bound `n` meets it: every result of its
  Rust AST under the Rust contract of `exp` (`AssumedOps.Bound.rustExp`) on `M` is finite and
  within `n·u`. For `native` from `AssumedOps.Bound.channel_error_rust` and the lowering theorem
  `AProgram.toRust_results_iff`; for `polynomial` from H2 and the same lowering theorem (the
  program has no call, so the contract does not matter).
* **H4, the bound half** `select_sound_bound`: what `select` chooses for a requirement `n` on
  Rust meets `n·u` in that sense.
* **Control 5, the too-tight row** `native1_not_rowSound`: the native row stated at `1·u`
  does not meet its bound: at `paper = wash = 1`, `v = k = 0` the Rust contract permits
  `exp(0) = 1 + 2^-23`, which is `2·u` from `e^0`.

These are bounds in the AST's semantics; that the AST is what rustc builds and that Rust's
arithmetic is binary32 round-to-nearest-even are the assumptions `target_semantics_faithful` and
`rust_f32_is_ieee_binary32`, which the rows' derived claims carry.
-/

set_option exponentiation.threshold 512

namespace ExpRealizationChoice.Bound

open Evidentc Evidentc.Binary32 Binary32Real Evidentc.Assumed AssumedOps AssumedOps.Bound ExpRealizationChoice

/-- The model domain `M`. -/
def InM (paper wash v k : BitVec 32) : Prop :=
  isFinite paper = true ∧ isFinite wash = true ∧ isFinite v = true ∧ isFinite k = true ∧
    1 / 2 ^ 8 ≤ toReal paper ∧ toReal paper ≤ 1 ∧ 1 / 2 ^ 8 ≤ toReal wash ∧ toReal wash ≤ 1 ∧
    0 ≤ toReal v ∧ 0 ≤ toReal k ∧ toReal v * toReal k ≤ 16

/-- The reference `paper·wash·e^(−v·k)`, the inputs taken as exact. -/
noncomputable def ref (paper wash v k : BitVec 32) : ℝ :=
  toReal paper * toReal wash * Real.exp (-(toReal v * toReal k))

/-- `z` is finite and within `n·u` relative of the reference. -/
def Within (n : ℝ) (paper wash v k z : BitVec 32) : Prop :=
  isFinite z = true ∧ |toReal z - ref paper wash v k| ≤ n * u * ref paper wash v k

/-- The contract of the inlined program permits at most what the contract of `6·u` permits. -/
theorem expProgram_sub : (expProgramContract Binary32.rne).Sub (expContract fun _ => 6) := by
  rintro op xs y ⟨rfl, x, rfl, hv⟩ - x' hx' hd
  cases hx'
  obtain ⟨z, hz, hf, hb⟩ := exp_f32_error x hd.1 hd.2
  rw [Ir.Exp.program_eval, hv] at hz
  cases hz
  exact ⟨hf, hb⟩

/-- On `M`, the argument `y = 0.0 - v * k` of the call is in the domain of `exp`. -/
theorem arg_inDomain {v k : BitVec 32} (hv : isFinite v = true) (hk : isFinite k = true)
    (hv0 : 0 ≤ toReal v) (hk0 : 0 ≤ toReal k) (hvk : toReal v * toReal k ≤ 16) :
    InDomain (yVal Binary32.rne v k) := by
  have hX0 : 0 ≤ toReal v * toReal k := mul_nonneg hv0 hk0
  obtain ⟨haf, har⟩ := mul_err v k hv hk (by
    rw [abs_of_nonneg hX0]; unfold overflowThreshold; linarith)
  have haX := har.abs_sub_le
  rw [abs_of_nonneg hX0] at haX
  obtain ⟨hyf, hya⟩ := zero_sub _ haf
  have hs := arg_close hvk haX hya
  refine ⟨hyf, ?_⟩
  show |toReal (Binary32.sub (ofDecimal 0 1) (Binary32.mul v k))| ≤ 87
  have h1 := abs_sub_abs_le_abs_sub (toReal (Binary32.sub (ofDecimal 0 1) (Binary32.mul v k)))
    (-(toReal v * toReal k))
  rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hX0] at h1
  have : 1600001 / 100000 * u ≤ 1 / 1000 := by unfold u; norm_num
  linarith

/-- **H2.** On `M`, the inlined channel has a value, and every value it has is finite and within
`25·u` of the reference. -/
theorem poly_channel_error (paper wash v k : BitVec 32) (hM : InM paper wash v k) :
    (∃ z, Channel.polyProgram.eval [.inr paper, .inr wash, .inr v, .inr k] = some z) ∧
      ∀ z, Channel.polyProgram.eval [.inr paper, .inr wash, .inr v, .inr k] = some z →
        Within 25 paper wash v k z := by
  obtain ⟨hp, hw, hv, hk, hp1, hp2, hw1, hw2, hv0, hk0, hvk⟩ := hM
  refine ⟨?_, fun z hz => ?_⟩
  · obtain ⟨e, he, -⟩ := exp_f32_error _ (arg_inDomain hv hk hv0 hk0 hvk).1
      (arg_inDomain hv hk hv0 hk0 hvk).2
    rw [Ir.Exp.program_eval] at he
    refine ⟨Binary32.mul (Binary32.mul paper wash) e, ?_⟩
    rw [Ir.F32Program.eval, polyProgram_evalWith, he]
    rfl
  · have hperm := (poly_iff_permits Binary32.rne _ z).1 hz
    have hperm6 := permits_mono Binary32.rne expProgram_sub _ _ _ hperm
    obtain ⟨hf, hb⟩ := channel_error (fun _ => 6) 6 (fun _ _ => le_rfl) (by norm_num)
      paper wash v k z hp hw hv hk hp1 hp2 hw1 hw2 hv0 hk0 hvk hperm6
    refine ⟨hf, hb.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
    · unfold u; norm_num
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le

/-- A row meets its bound on Rust: every result of its Rust AST under `rustExp`, on `M`, is
within the bound. -/
def RowSound (c : Candidate) : Prop :=
  ∀ n, c.bound = some n → ∀ paper wash v k z, InM paper wash v k →
    (c.program.toRust "beer_lambert").Results Binary32.rne rustExp
      [.inr paper, .inr wash, .inr v, .inr k] z → Within n paper wash v k z

theorem rustNative_sound : RowSound rustNative := by
  intro n hn paper wash v k z hM hz
  cases hn
  have hp := (AProgram.toRust_results_iff Binary32.rne rustExp "beer_lambert" _
    Channel.program_checked _ z).1 hz
  obtain ⟨hp', hw, hv, hk, hp1, hp2, hw1, hw2, hv0, hk0, hvk⟩ := hM
  exact channel_error_rust paper wash v k z hp' hw hv hk hp1 hp2 hw1 hw2 hv0 hk0 hvk hp

theorem rustPoly_sound : RowSound rustPoly := by
  intro n hn paper wash v k z hM hz
  cases hn
  have hc : (AProgram.ofCore Channel.polyProgram).checked = true := by
    rw [AProgram.checked_ofCore]; exact Channel.polyProgram_checked
  have hp := (AProgram.toRust_results_iff Binary32.rne rustExp "beer_lambert" _ hc _ z).1 hz
  rw [permits_ofCore] at hp
  exact (poly_channel_error paper wash v k hM).2 z hp

/-- **H3.** Every Rust row of the table meets its bound. -/
theorem table_sound : ∀ c ∈ table, c.target = .rust → RowSound c := by
  intro c hc ht
  simp only [table, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact rustNative_sound
  · exact rustPoly_sound
  · cases ht
  · cases ht

/-- **H4, the bound half.** What `select` chooses for a requirement `n` on Rust meets `n·u` on
`M`: every result of its Rust AST under the Rust contract of `exp`. -/
theorem select_sound_bound {n : Nat} {tr : Trust} {ch : Choice}
    (h : select table claims ⟨.rust, .requirement n tr⟩ = .ok ch)
    (paper wash v k z : BitVec 32) (hM : InM paper wash v k)
    (hz : (ch.cand.program.toRust "beer_lambert").Results Binary32.rne rustExp
      [.inr paper, .inr wash, .inr v, .inr k] z) :
    Within n paper wash v k z := by
  obtain ⟨hm, ht, ha, -⟩ := select_sound h
  obtain ⟨m, hb, hmn⟩ := admissible_bound ha
  obtain ⟨hf, hw⟩ := table_sound _ hm ht m hb paper wash v k z hM hz
  refine ⟨hf, hw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) u_pos.le) ?_)⟩
  obtain ⟨-, -, -, -, hp1, -, hw1, -, -, -, -⟩ := hM
  unfold ref
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le

/-! ## Control 5: a row stated too tight -/

/-- The native row stated at `1·u`. -/
def rustNative1 : Candidate := { rustNative with bound := some 1 }

theorem toReal_one' : toReal 0x3F800000 = 1 := toReal_one

theorem toReal_zero : toReal 0x00000000 = 0 := by
  unfold toReal; rw [show signedUnits 0x00000000 = 0 by decide]; norm_num

theorem toReal_next : toReal 0x3F800001 = 1 + 2 * u := by
  have h1 : units 0x3F800001 = 2 ^ 149 + 2 ^ 126 := by rfl
  have h2 : signBit 0x3F800001 = false := by decide
  rw [toReal_eq, h1, h2]; unfold u; norm_num [sgn]

/-- **Control 5.** The native row stated at `1·u` does not meet its bound: at `paper = wash = 1`
and `v = k = 0`, the Rust contract permits `exp(0) = 1 + 2^-23`, and the channel returns it,
`2·u` from the reference `1`. -/
theorem native1_not_rowSound : ¬ RowSound rustNative1 := by
  intro h
  have hy : yVal Binary32.rne 0x00000000 0x00000000 = 0x00000000 := by decide +kernel
  have hz : Binary32.rne.mul (Binary32.rne.mul 0x3F800000 0x3F800000) 0x3F800001 = 0x3F800001 := by
    decide +kernel
  have hal : rustExp.allowed expOp [yVal Binary32.rne 0x00000000 0x00000000] 0x3F800001 := by
    rw [hy]
    intro _ x hx hd
    cases hx
    refine ⟨by decide +kernel, ?_⟩
    rw [toReal_zero, toReal_next, Real.exp_zero]
    have := u_pos
    beta_reduce
    rw [abs_of_pos (by linarith)]; linarith
  have hperm : Channel.program.Permits Binary32.rne rustExp
      [.inr 0x3F800000, .inr 0x3F800000, .inr 0x00000000, .inr 0x00000000] 0x3F800001 := by
    rw [Channel.program_permits]
    refine ⟨0x3F800001, ?_, hz.symm⟩
    rw [← yVal]
    exact hal
  have hres := (AProgram.toRust_results_iff Binary32.rne rustExp "beer_lambert" _
    Channel.program_checked _ _).2 hperm
  have hM : InM 0x3F800000 0x3F800000 0x00000000 0x00000000 := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    simp only [toReal_one', toReal_zero]; norm_num
  obtain ⟨-, hb⟩ := h 1 rfl _ _ _ _ _ hM hres
  simp only [ref, toReal_one', toReal_zero, toReal_next] at hb
  norm_num at hb
  have := u_pos
  rw [abs_of_pos (by linarith)] at hb
  linarith

end ExpRealizationChoice.Bound
