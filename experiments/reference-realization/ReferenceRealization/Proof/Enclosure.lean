import ReferenceRealization.Enclosure
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The enclosures contain `e^x`

Over ℝ, with mathlib's `Real.exp`: every enclosure that `expEnclose` returns contains `e^x`
(`expEnclose_sound`), for every dyadic `x` and every number of squarings, terms and bits; in
particular `enclose` (`enclose_sound`). The series step rests on mathlib's `Real.exp_bound`,
the squaring step on `Real.exp_add`; the rest is exact arithmetic on integers, read over ℝ by
`Q.val` and `D.val`.
-/

namespace ReferenceRealization

open Finset

/-- A rational number over ℝ. -/
noncomputable def Q.val (q : Q) : ℝ := q.num / q.den

/-- A dyadic number over ℝ. -/
noncomputable def D.val (d : D) : ℝ := d.man * (2 : ℝ) ^ d.exp

/-- A positive denominator. -/
def Q.Pos (q : Q) : Prop := 0 < q.den

namespace Q

theorem one_pos : Q.one.Pos := Nat.one_pos
theorem zero_pos : Q.zero.Pos := Nat.one_pos
theorem one_val : Q.one.val = 1 := by simp [Q.val, Q.one]
theorem zero_val : Q.zero.val = 0 := by simp [Q.val, Q.zero]

theorem den_ne {q : Q} (h : q.Pos) : (q.den : ℝ) ≠ 0 := by
  have : q.den ≠ 0 := Nat.pos_iff_ne_zero.mp h
  exact_mod_cast this

theorem add_pos {a b : Q} (ha : a.Pos) (hb : b.Pos) : (a.add b).Pos := Nat.mul_pos ha hb
theorem neg_pos {a : Q} (ha : a.Pos) : a.neg.Pos := ha
theorem sub_pos {a b : Q} (ha : a.Pos) (hb : b.Pos) : (a.sub b).Pos := add_pos ha (neg_pos hb)
theorem mul_pos {a b : Q} (ha : a.Pos) (hb : b.Pos) : (a.mul b).Pos := Nat.mul_pos ha hb
theorem divNat_pos {a : Q} {n : Nat} (ha : a.Pos) (hn : 0 < n) : (a.divNat n).Pos :=
  Nat.mul_pos ha hn
theorem abs_pos {a : Q} (ha : a.Pos) : a.abs.Pos := ha

theorem add_val {a b : Q} (ha : a.Pos) (hb : b.Pos) : (a.add b).val = a.val + b.val := by
  have h1 := den_ne ha
  have h2 := den_ne hb
  simp only [Q.val, Q.add]
  push_cast
  field_simp

theorem neg_val (a : Q) : a.neg.val = -a.val := by
  simp only [Q.val, Q.neg]
  push_cast
  ring

theorem sub_val {a b : Q} (ha : a.Pos) (hb : b.Pos) : (a.sub b).val = a.val - b.val := by
  rw [Q.sub, add_val ha (neg_pos hb), neg_val]
  ring

theorem mul_val {a b : Q} (ha : a.Pos) (hb : b.Pos) : (a.mul b).val = a.val * b.val := by
  have h1 := den_ne ha
  have h2 := den_ne hb
  simp only [Q.val, Q.mul]
  push_cast
  field_simp

theorem divNat_val {a : Q} {n : Nat} (ha : a.Pos) (hn : 0 < n) :
    (a.divNat n).val = a.val / n := by
  have h1 := den_ne ha
  have h2 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  simp only [Q.val, Q.divNat]
  push_cast
  field_simp

theorem abs_val {a : Q} (ha : a.Pos) : a.abs.val = |a.val| := by
  have h : (0 : ℝ) < a.den := by exact_mod_cast ha
  simp only [Q.val, Q.abs, abs_div, abs_of_pos h]
  push_cast
  rfl

theorem pow_pos {a : Q} (ha : a.Pos) : ∀ n, (a.pow n).Pos
  | 0 => one_pos
  | n + 1 => mul_pos (pow_pos ha n) ha

theorem pow_val {a : Q} (ha : a.Pos) : ∀ n, (a.pow n).val = a.val ^ n
  | 0 => by simp [Q.pow, one_val]
  | n + 1 => by rw [Q.pow, mul_val (pow_pos ha n) ha, pow_val ha n, pow_succ]

theorem le_val {a b : Q} (ha : a.Pos) (hb : b.Pos) (h : a.le b = true) : a.val ≤ b.val := by
  have h1 : (0 : ℝ) < a.den := by exact_mod_cast ha
  have h2 : (0 : ℝ) < b.den := by exact_mod_cast hb
  simp only [Q.le, decide_eq_true_eq] at h
  have h' : (a.num : ℝ) * b.den ≤ b.num * a.den := by exact_mod_cast h
  simp only [Q.val]
  rw [div_le_div_iff₀ h1 h2]
  exact h'

end Q

theorem fact_eq : ∀ n, fact n = n.factorial
  | 0 => rfl
  | n + 1 => by rw [fact, fact_eq n, Nat.factorial_succ]

theorem taylorTerms_spec (y : Q) (hy : y.Pos) : ∀ n,
    (taylorTerms y n).1.Pos ∧ (taylorTerms y n).2.Pos ∧
      (taylorTerms y n).1.val = ∑ i ∈ range n, y.val ^ i / i.factorial ∧
      (taylorTerms y n).2.val = y.val ^ n / n.factorial
  | 0 => by
    refine ⟨Q.zero_pos, Q.one_pos, ?_, ?_⟩ <;> simp [taylorTerms, Q.zero_val, Q.one_val]
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := taylorTerms_spec y hy n
    have hm := Q.mul_pos h2 hy
    refine ⟨Q.add_pos h1 h2, Q.divNat_pos hm (Nat.succ_pos n), ?_, ?_⟩
    · simp only [taylorTerms]
      rw [Q.add_val h1 h2, h3, h4, sum_range_succ]
    · simp only [taylorTerms]
      rw [Q.divNat_val hm (Nat.succ_pos n), Q.mul_val h2 hy, h4, Nat.factorial_succ]
      have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      push_cast
      field_simp
      ring

theorem taylor_spec (y : Q) (hy : y.Pos) (n : Nat) :
    (taylor y n).Pos ∧ (taylor y n).val = ∑ i ∈ range n, y.val ^ i / i.factorial := by
  obtain ⟨h1, -, h3, -⟩ := taylorTerms_spec y hy n
  exact ⟨h1, h3⟩

theorem remainder_spec (y : Q) (hy : y.Pos) {n : Nat} (hn : 0 < n) :
    (remainder y n).Pos ∧
      (remainder y n).val = |y.val| ^ n * (n.succ / (n.factorial * n)) := by
  have hp := Q.pow_pos (Q.abs_pos hy) n
  have hc : (⟨((n + 1 : Nat) : Int), 1⟩ : Q).Pos := Nat.one_pos
  have hf : 0 < fact n * n := Nat.mul_pos (by rw [fact_eq]; exact Nat.factorial_pos n) hn
  refine ⟨Q.divNat_pos (Q.mul_pos hp hc) hf, ?_⟩
  simp only [remainder]
  rw [Q.divNat_val (Q.mul_pos hp hc) hf, Q.mul_val hp hc, Q.pow_val (Q.abs_pos hy),
    Q.abs_val hy, fact_eq]
  simp only [Q.val]
  push_cast
  ring

/-! ## Dyadic numbers and the directed roundings -/

theorem D.toQ_pos (d : D) : d.toQ.Pos := by
  unfold D.toQ Q.Pos
  split
  · exact Nat.one_pos
  · exact Nat.two_pow_pos _

theorem D.toQ_val (d : D) : d.toQ.val = d.val := by
  unfold D.toQ D.val Q.val
  split
  · next k h => rw [h]; push_cast; simp
  · next k h =>
    rw [h, zpow_negSucc]
    push_cast
    rw [div_eq_mul_inv]

theorem floorDiv_le (a : Int) {d : Nat} (hd : 0 < d) : (floorDiv a d : ℝ) * d ≤ a := by
  have hd' : (d : Int) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hd
  have := Int.ediv_mul_le a hd'
  unfold floorDiv
  exact_mod_cast this

theorem le_ceilDiv (a : Int) {d : Nat} (hd : 0 < d) : (a : ℝ) ≤ ceilDiv a d * d := by
  have h := floorDiv_le (-a) hd
  unfold ceilDiv
  unfold floorDiv at h
  push_cast at h ⊢
  linarith

theorem floorDiv_nonneg {a : Int} (ha : 0 ≤ a) (d : Nat) : 0 ≤ floorDiv a d :=
  Int.ediv_nonneg ha (Int.natCast_nonneg d)

theorem two_pow_pos (p : Nat) : 0 < 2 ^ p := Nat.two_pow_pos p

theorem Q.down_le {q : Q} (hq : q.Pos) (p : Nat) : (q.down p).val ≤ q.val := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast hq
  have h := floorDiv_le (q.num * 2 ^ p) hq
  simp only [Q.down, D.val, Q.val]
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hd]
  push_cast at h
  linarith

theorem Q.le_up {q : Q} (hq : q.Pos) (p : Nat) : q.val ≤ (q.up p).val := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast hq
  have h := le_ceilDiv (q.num * 2 ^ p) hq
  simp only [Q.up, D.val, Q.val]
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ hd (by positivity)]
  push_cast at h
  linarith

theorem zpow_add_nat (e : Int) (s : Nat) : (2 : ℝ) ^ (e + s) = 2 ^ e * 2 ^ s := by
  rw [zpow_add₀ (by norm_num), zpow_natCast]

theorem D.down_le (d : D) (p : Nat) : (d.down p).val ≤ d.val := by
  have h := floorDiv_le d.man (two_pow_pos (d.shiftFor p))
  have he : (0 : ℝ) < 2 ^ d.exp := zpow_pos (by norm_num) _
  simp only [D.down, D.val]
  push_cast at h ⊢
  rw [zpow_add_nat]
  nlinarith

theorem D.le_up (d : D) (p : Nat) : d.val ≤ (d.up p).val := by
  have h := le_ceilDiv d.man (two_pow_pos (d.shiftFor p))
  have he : (0 : ℝ) < 2 ^ d.exp := zpow_pos (by norm_num) _
  simp only [D.up, D.val]
  push_cast at h ⊢
  rw [zpow_add_nat]
  nlinarith

theorem D.val_nonneg {d : D} (h : 0 ≤ d.man) : 0 ≤ d.val := by
  unfold D.val
  have : (0 : ℝ) ≤ d.man := by exact_mod_cast h
  exact mul_nonneg this (zpow_pos (by norm_num) _).le

theorem D.sq_val (d : D) : d.sq.val = d.val ^ 2 := by
  simp only [D.sq, D.val]
  rw [two_mul, zpow_add₀ (by norm_num)]
  push_cast
  ring

theorem D.sq_down_nonneg (d : D) (p : Nat) : 0 ≤ (d.sq.down p).val :=
  D.val_nonneg (floorDiv_nonneg (mul_self_nonneg d.man) _)

/-- `k` outward squarings of an enclosure of `e^z` enclose `e^(2^k · z)`. -/
theorem squares_sound (p : Nat) : ∀ (k : Nat) (lo hi : D) (z : ℝ), 0 ≤ lo.val →
    lo.val ≤ Real.exp z → Real.exp z ≤ hi.val →
    (squares p k lo hi).1.val ≤ Real.exp (2 ^ k * z) ∧
      Real.exp (2 ^ k * z) ≤ (squares p k lo hi).2.val
  | 0, lo, hi, z, _, h1, h2 => by simpa [squares] using ⟨h1, h2⟩
  | k + 1, lo, hi, z, h0, h1, h2 => by
    have hsq : Real.exp z ^ 2 = Real.exp (2 * z) := by
      rw [sq, ← Real.exp_add, two_mul]
    have hlo : (lo.sq.down p).val ≤ Real.exp (2 * z) := by
      calc (lo.sq.down p).val ≤ lo.sq.val := D.down_le _ p
        _ = lo.val ^ 2 := D.sq_val lo
        _ ≤ Real.exp z ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = _ := hsq
    have hhi : Real.exp (2 * z) ≤ (hi.sq.up p).val := by
      calc Real.exp (2 * z) = Real.exp z ^ 2 := hsq.symm
        _ ≤ hi.val ^ 2 := pow_le_pow_left₀ (Real.exp_pos z).le h2 2
        _ = hi.sq.val := (D.sq_val hi).symm
        _ ≤ _ := D.le_up _ p
    have := squares_sound p k (lo.sq.down p) (hi.sq.up p) (2 * z) (D.sq_down_nonneg lo p) hlo hhi
    rw [show (2 : ℝ) ^ (k + 1) * z = 2 ^ k * (2 * z) by ring]
    simpa [squares] using this

theorem scaleDown_val (x : D) (m : Nat) : 2 ^ m * (scaleDown x m).val = x.val := by
  simp only [scaleDown, D.val]
  rw [zpow_sub₀ (by norm_num), zpow_natCast]
  field_simp

/-- Every enclosure from `expEnclose` contains `e^x`: for every dyadic `x`, number of squarings
`m`, number of terms `n` and precision `p`. -/
theorem expEnclose_sound {x : D} {m n p : Nat} {lo hi : D}
    (h : expEnclose x m n p = some (lo, hi)) :
    lo.val ≤ Real.exp x.val ∧ Real.exp x.val ≤ hi.val := by
  unfold expEnclose expEncloseWith at h
  generalize hy : (scaleDown x m).toQ = y at h
  have hyP : y.Pos := hy ▸ D.toQ_pos _
  have hyv : y.val = (scaleDown x m).val := hy ▸ D.toQ_val _
  by_cases hc : (y.abs.le Q.one && decide (0 < n)) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hc1, hn⟩ := hc
    have habs : |y.val| ≤ 1 := by
      have := Q.le_val (Q.abs_pos hyP) Q.one_pos hc1
      rwa [Q.abs_val hyP, Q.one_val] at this
    obtain ⟨hsP, hsv⟩ := taylor_spec y hyP n
    obtain ⟨hrP, hrv⟩ := remainder_spec y hyP hn
    have hb := Real.exp_bound habs hn
    rw [← hsv, ← hrv] at hb
    have hb' := abs_le.mp hb
    -- The ends before squaring.
    have hlo0 : ((taylor y n).sub (remainder y n) |>.down p).val ≤ Real.exp y.val := by
      have := Q.down_le (Q.sub_pos hsP hrP) p
      rw [Q.sub_val hsP hrP] at this
      linarith
    have hhi0 : Real.exp y.val ≤ ((taylor y n).add (remainder y n) |>.up p).val := by
      have := Q.le_up (Q.add_pos hsP hrP) p
      rw [Q.add_val hsP hrP] at this
      linarith
    simp only [Option.some.injEq] at h
    generalize hl : ((taylor y n).sub (remainder y n)).down p = l at h hlo0
    have hclamp : 0 ≤ (if l.man < 0 then (⟨0, 0⟩ : D) else l).val ∧
        (if l.man < 0 then (⟨0, 0⟩ : D) else l).val ≤ Real.exp y.val := by
      split
      · simp only [D.val]
        exact ⟨by simp, by simp [(Real.exp_pos _).le]⟩
      · next hneg => exact ⟨D.val_nonneg (by omega), hlo0⟩
    have := squares_sound p m _ _ y.val hclamp.1 hclamp.2 hhi0
    rw [h, hyv, scaleDown_val] at this
    exact this
  · rw [if_neg hc] at h
    exact absurd h (by simp)

/-- The reference enclosure contains `e^x`. -/
theorem enclose_sound {x : D} {lo hi : D} (h : enclose x = some (lo, hi)) :
    lo.val ≤ Real.exp x.val ∧ Real.exp x.val ≤ hi.val :=
  expEnclose_sound h

end ReferenceRealization
