import LimbFloat.Format
import Evidentc.Ir.U64

namespace LimbFloat

open Evidentc.Ir Evidentc.Ir.U64 FixedPoint

/-- `t` if `x < y` as unsigned integers, else `f`: the IR's `select` on `<`. -/
def ltSel (x y t f : BitVec 32) : BitVec 32 := if x.ult y then t else f

/-- `t` if `x = y`, else `f`: the IR's `select` on `==`. -/
def eqSel (x y t f : BitVec 32) : BitVec 32 := if x == y then t else f

theorem ltSel_cases (x y t f : BitVec 32) :
    (x.toNat < y.toNat ∧ ltSel x y t f = t) ∨ (y.toNat ≤ x.toNat ∧ ltSel x y t f = f) := by
  by_cases h : x.toNat < y.toNat
  · left; exact ⟨h, by simp [ltSel, BitVec.ult, h]⟩
  · right; exact ⟨by omega, by simp [ltSel, BitVec.ult, h]⟩

theorem eqSel_cases (x t f : BitVec 32) :
    (x.toNat = 0 ∧ eqSel x 0 t f = t) ∨ (x.toNat ≠ 0 ∧ eqSel x 0 t f = f) := by
  by_cases h : x = 0#32
  · left; subst h; exact ⟨rfl, by simp [eqSel]⟩
  · right; exact ⟨fun h' => h (BitVec.eq_of_toNat_eq h'), by simp [eqSel, h]⟩

theorem toNat_and_20 (x : BitVec 32) : (x &&& (0xFFFFF : BitVec 32)).toNat = x.toNat % 2 ^ 20 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 20

theorem toNat_and_11 (x : BitVec 32) : (x &&& (0x7FF : BitVec 32)).toNat = x.toNat % 2 ^ 11 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 11

theorem toNat_and_1 (x : BitVec 32) : (x &&& 1).toNat = x.toNat % 2 ^ 1 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1

theorem toNat_one32 : (1 : BitVec 32).toNat = 1 := rfl

theorem toNat_zero32 : (0 : BitVec 32).toNat = 0 := rfl

theorem toNat_shr (x : BitVec 32) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem toNat_shl (x : BitVec 32) (k : Nat) : (x <<< k).toNat = x.toNat * 2 ^ k % 2 ^ 32 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-- The 128-bit number of four words. -/
def val4 (p : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) : Nat :=
  p.1.toNat * 2 ^ 96 + p.2.1.toNat * 2 ^ 64 + p.2.2.1.toNat * 2 ^ 32 + p.2.2.2.toNat

/-- The product of two numbers of two words, `ah · 2^32 + al` and `bh · 2^32 + bl`, as four
words (upper first), by the schoolbook method: the four 64-bit partial products, each as its
lower word (`*`) and its upper word (`U64.mulHi`), added by columns with the carries `c1`, `c2`
and `c3`. The upper word is exact when `ah` and `bh` are below `2^21` (`prodWords_val`). -/
def prodWords (ah al bh bl : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let p0 := al * bl
  let t1 := mulHi al bl
  let xl := ah * bl
  let xh := mulHi ah bl
  let yl := al * bh
  let yh := mulHi al bh
  let zl := ah * bh
  let zh := mulHi ah bh
  let s1 := t1 + xl
  let c1 := ltSel s1 t1 1 0
  let p1 := s1 + yl
  let c2 := ltSel p1 s1 1 0
  let mid := xh + yh + c1 + c2
  let p2 := zl + mid
  let c3 := ltSel p2 mid 1 0
  let p3 := zh + c3
  (p3, p2, p1, p0)

theorem mul_expand (ah al bh bl : Nat) :
    (ah * 2 ^ 32 + al) * (bh * 2 ^ 32 + bl) =
      ah * bh * 2 ^ 64 + ah * bl * 2 ^ 32 + al * bh * 2 ^ 32 + al * bl := by
  have h1 : ah * 2 ^ 32 * (bh * 2 ^ 32) = ah * bh * 2 ^ 64 := by
    rw [Nat.mul_mul_mul_comm, ← Nat.pow_add]
  have h2 : ah * 2 ^ 32 * bl = ah * bl * 2 ^ 32 := Nat.mul_right_comm ..
  have h3 : al * (bh * 2 ^ 32) = al * bh * 2 ^ 32 := (Nat.mul_assoc ..).symm
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h1, h2, h3]
  omega

/-- The four words of `prodWords` hold the exact product, for upper words below `2^21`. -/
theorem prodWords_val (ah al bh bl : BitVec 32) (hah : ah.toNat < 2 ^ 21) (hbh : bh.toNat < 2 ^ 21) :
    val4 (prodWords ah al bh bl) = (ah.toNat * 2 ^ 32 + al.toNat) * (bh.toNat * 2 ^ 32 + bl.toNat) := by
  rw [mul_expand]
  have hA : al.toNat * bl.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt al.isLt bl.isLt
  have hB : ah.toNat * bl.toNat < 2 ^ 21 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hah bl.isLt
  have hC : al.toNat * bh.toNat < 2 ^ 32 * 2 ^ 21 := Nat.mul_lt_mul_of_lt_of_lt al.isLt hbh
  have hD : ah.toNat * bh.toNat < 2 ^ 21 * 2 ^ 21 := Nat.mul_lt_mul_of_lt_of_lt hah hbh
  simp only [prodWords, val4]
  obtain ⟨h1, e1⟩ | ⟨h1, e1⟩ := ltSel_cases (mulHi al bl + ah * bl) (mulHi al bl) 1 0 <;>
  obtain ⟨h2, e2⟩ | ⟨h2, e2⟩ :=
    ltSel_cases (mulHi al bl + ah * bl + al * bh) (mulHi al bl + ah * bl) 1 0 <;>
  rw [e1, e2] at * <;>
  generalize hm : mulHi ah bl + mulHi al bh + _ + _ = mid at * <;>
  obtain ⟨h3, e3⟩ | ⟨h3, e3⟩ := ltSel_cases (ah * bh + mid) mid 1 0 <;>
  rw [e3] <;>
  have hm' := congrArg BitVec.toNat hm <;>
  simp only [BitVec.toNat_add, BitVec.toNat_mul, toNat_mulHi, toNat_one32, toNat_zero32] at h1 h2 h3 hm' ⊢ <;>
  generalize al.toNat * bl.toNat = A at * <;>
  generalize ah.toNat * bl.toNat = B at * <;>
  generalize al.toNat * bh.toNat = C at * <;>
  generalize ah.toNat * bh.toNat = D at * <;>
  omega

/-! ## Normalization and rounding -/

/-- `N / D` rounded to nearest, ties to even, on natural numbers: `FixedPoint.divRound` without
the casts (`divRound_natCast`). -/
def rneNat (N D : Nat) : Nat :=
  if D < 2 * (N % D) ∨ (2 * (N % D) = D ∧ N / D % 2 = 1) then N / D + 1 else N / D

theorem divRound_natCast (N D : Nat) : divRound .nearestEven (N : Int) D = (rneNat N D : Int) := by
  have h1 : (N : Int) % (D : Int) = ((N % D : Nat) : Int) := (Int.ofNat_emod N D).symm
  have h2 : (N : Int) / (D : Int) = ((N / D : Nat) : Int) := (Int.ofNat_ediv N D).symm
  simp only [divRound, rneNat, h1, h2]
  by_cases h : D < 2 * (N % D) ∨ (2 * (N % D) = D ∧ N / D % 2 = 1)
  · rw [if_pos h, if_pos (by omega)]; rfl
  · rw [if_neg h, if_neg (by omega)]

/-- Four words holding a number `D` with `2^105 ≤ D < 2^106`, rounded to its upper 53 bits: the
quotient by `2^53` in two words (`qhi`, `qlo`), plus `1` when the remainder is above half, or
is half with an odd quotient. The bit below the quotient (bit 20 of `d1`) is the half; `sticky`
is `1` when a lower bit is set. The result is `rhi · 2^32 + rlo`, at most `2^53`. -/
def roundNorm (d3 d2 d1 d0 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let qlo := (d1 >>> 21) + (d2 <<< 11)
  let qhi := (d2 >>> 21) + (d3 <<< 11)
  let sticky := eqSel d0 0 (eqSel (d1 &&& (0xFFFFF : BitVec 32)) 0 0 1) 1
  let inc := eqSel ((d1 >>> 20) &&& 1) 0 0 (eqSel sticky 0 (qlo &&& 1) 1)
  let rlo := qlo + inc
  let c4 := ltSel rlo inc 1 0
  let rhi := qhi + c4
  (rhi, rlo)

/-- The 106-bit product in four words, normalized and rounded to 53 bits: `n` is its bit 105;
when that is `0` the number is doubled first, so that its leading bit is bit 105 in both cases.
Returns the rounded significand in two words and `n`. -/
def roundWords (p3 p2 p1 p0 : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let n := p3 >>> 9
  let d0 := eqSel n 0 (p0 <<< 1) p0
  let d1 := eqSel n 0 ((p1 <<< 1) + (p0 >>> 31)) p1
  let d2 := eqSel n 0 ((p2 <<< 1) + (p1 >>> 31)) p2
  let d3 := eqSel n 0 ((p3 <<< 1) + (p2 >>> 31)) p3
  let r := roundNorm d3 d2 d1 d0
  (r.1, r.2, n)

theorem eqSel_pos {x : BitVec 32} (h : x.toNat = 0) (t f : BitVec 32) : eqSel x 0 t f = t := by
  obtain ⟨_, e⟩ | ⟨h', _⟩ := eqSel_cases x t f
  · exact e
  · exact absurd h h'

theorem eqSel_neg {x : BitVec 32} (h : x.toNat ≠ 0) (t f : BitVec 32) : eqSel x 0 t f = f := by
  obtain ⟨h', _⟩ | ⟨_, e⟩ := eqSel_cases x t f
  · exact absurd h' h
  · exact e

theorem sticky_cases (d1 d0 : BitVec 32) :
    (d0.toNat = 0 ∧ d1.toNat % 2 ^ 20 = 0 ∧ eqSel d0 0 (eqSel (d1 &&& (0xFFFFF : BitVec 32)) 0 0 1) 1 = 0) ∨
      ((d0.toNat ≠ 0 ∨ d1.toNat % 2 ^ 20 ≠ 0) ∧ eqSel d0 0 (eqSel (d1 &&& (0xFFFFF : BitVec 32)) 0 0 1) 1 = 1) := by
  have hm := toNat_and_20 d1
  by_cases h0 : d0.toNat = 0
  · rw [eqSel_pos h0]
    by_cases h1 : (d1 &&& (0xFFFFF : BitVec 32)).toNat = 0
    · left; rw [eqSel_pos h1]; exact ⟨h0, by omega, rfl⟩
    · right; rw [eqSel_neg h1]; exact ⟨Or.inr (by omega), rfl⟩
  · right; rw [eqSel_neg h0]; exact ⟨Or.inl h0, rfl⟩

theorem inc_cases (d1 sticky qlo : BitVec 32) :
    (d1.toNat / 2 ^ 20 % 2 = 0 ∧
        (eqSel ((d1 >>> 20) &&& 1) 0 0 (eqSel sticky 0 (qlo &&& 1) 1)).toNat = 0) ∨
      (d1.toNat / 2 ^ 20 % 2 = 1 ∧ sticky.toNat = 0 ∧
        (eqSel ((d1 >>> 20) &&& 1) 0 0 (eqSel sticky 0 (qlo &&& 1) 1)).toNat = qlo.toNat % 2) ∨
      (d1.toNat / 2 ^ 20 % 2 = 1 ∧ sticky.toNat ≠ 0 ∧
        (eqSel ((d1 >>> 20) &&& 1) 0 0 (eqSel sticky 0 (qlo &&& 1) 1)).toNat = 1) := by
  have hm : ((d1 >>> 20) &&& 1).toNat = d1.toNat / 2 ^ 20 % 2 := by rw [toNat_and_1, toNat_shr]
  by_cases h0 : ((d1 >>> 20) &&& 1).toNat = 0
  · left; rw [eqSel_pos h0]; exact ⟨by omega, rfl⟩
  · right
    rw [eqSel_neg h0]
    by_cases h1 : sticky.toNat = 0
    · left; rw [eqSel_pos h1, toNat_and_1]; exact ⟨by omega, h1, rfl⟩
    · right; rw [eqSel_neg h1]; exact ⟨by omega, h1, rfl⟩

/-- `roundNorm` returns the nearest-even quotient by `2^53` of the number in its four words. -/
theorem roundNorm_val (d3 d2 d1 d0 : BitVec 32) (hlo : 2 ^ 105 ≤ val4 (d3, d2, d1, d0))
    (hhi : val4 (d3, d2, d1, d0) < 2 ^ 106) :
    (roundNorm d3 d2 d1 d0).1.toNat * 2 ^ 32 + (roundNorm d3 d2 d1 d0).2.toNat =
      rneNat (val4 (d3, d2, d1, d0)) (2 ^ 53) := by
  simp only [roundNorm, val4] at *
  generalize hqlo : (d1 >>> 21) + (d2 <<< 11) = qlo
  generalize hqhi : (d2 >>> 21) + (d3 <<< 11) = qhi
  have hqlo' := congrArg BitVec.toNat hqlo
  have hqhi' := congrArg BitVec.toNat hqhi
  simp only [BitVec.toNat_add, toNat_shr, toNat_shl] at hqlo' hqhi'
  have h0 := d0.isLt
  have h1 := d1.isLt
  have h2 := d2.isLt
  have h3 := d3.isLt
  have hq : qhi.toNat * 2 ^ 32 + qlo.toNat =
      (d3.toNat * 2 ^ 96 + d2.toNat * 2 ^ 64 + d1.toNat * 2 ^ 32 + d0.toNat) / 2 ^ 53 := by omega
  have hr : (d3.toNat * 2 ^ 96 + d2.toNat * 2 ^ 64 + d1.toNat * 2 ^ 32 + d0.toNat) % 2 ^ 53 =
      d1.toNat % 2 ^ 21 * 2 ^ 32 + d0.toNat := by omega
  have hqh : qhi.toNat < 2 ^ 21 := by omega
  have hqodd : (d3.toNat * 2 ^ 96 + d2.toNat * 2 ^ 64 + d1.toNat * 2 ^ 32 + d0.toNat) / 2 ^ 53 % 2 =
      qlo.toNat % 2 := by omega
  simp only [rneNat, hr, hqodd]
  rw [← hq]
  clear hq hr hqodd hqlo' hqhi' hqlo hqhi hlo hhi
  obtain ⟨hs0, hs1, es⟩ | ⟨hs, es⟩ := sticky_cases d1 d0 <;> rw [es] <;>
  obtain ⟨hi0, ei⟩ | ⟨hi0, hi1, ei⟩ | ⟨hi0, hi1, ei⟩ := inc_cases d1 _ qlo <;>
  generalize eqSel ((d1 >>> 20) &&& 1) 0 0 _ = inc at * <;>
  obtain ⟨hc, ec⟩ | ⟨hc, ec⟩ := ltSel_cases (qlo + inc) inc 1 0 <;>
  rw [ec] <;>
  simp only [BitVec.toNat_add, toNat_one32, toNat_zero32] at * <;>
  have hql := qlo.isLt <;>
  split <;> omega

/-- `roundWords` on the four words of a number `P` with `2^104 ≤ P < 2^106`: `n` is `1` when
`P ≥ 2^105`, and the two result words hold the nearest-even quotient of `P` by `2^(52 + n)`,
the rounding of `P` to 53 significant bits. -/
theorem roundWords_val (p3 p2 p1 p0 : BitVec 32) (hlo : 2 ^ 104 ≤ val4 (p3, p2, p1, p0))
    (hhi : val4 (p3, p2, p1, p0) < 2 ^ 106) :
    (val4 (p3, p2, p1, p0) < 2 ^ 105 ∧ (roundWords p3 p2 p1 p0).2.2.toNat = 0 ∧
        (roundWords p3 p2 p1 p0).1.toNat * 2 ^ 32 + (roundWords p3 p2 p1 p0).2.1.toNat =
          rneNat (val4 (p3, p2, p1, p0)) (2 ^ 52)) ∨
      (2 ^ 105 ≤ val4 (p3, p2, p1, p0) ∧ (roundWords p3 p2 p1 p0).2.2.toNat = 1 ∧
        (roundWords p3 p2 p1 p0).1.toNat * 2 ^ 32 + (roundWords p3 p2 p1 p0).2.1.toNat =
          rneNat (val4 (p3, p2, p1, p0)) (2 ^ 53)) := by
  have hn : (p3 >>> 9).toNat = p3.toNat / 2 ^ 9 := toNat_shr ..
  have h0 := p0.isLt
  have h1 := p1.isLt
  have h2 := p2.isLt
  have h3 := p3.isLt
  simp only [roundWords]
  by_cases hz : (p3 >>> 9).toNat = 0
  · left
    simp only [eqSel_pos hz]
    have hd : val4 ((p3 <<< 1) + (p2 >>> 31), (p2 <<< 1) + (p1 >>> 31), (p1 <<< 1) + (p0 >>> 31),
        p0 <<< 1) = 2 * val4 (p3, p2, p1, p0) := by
      simp only [val4, BitVec.toNat_add, toNat_shr, toNat_shl] at *
      omega
    have hP : val4 (p3, p2, p1, p0) < 2 ^ 105 := by simp only [val4] at *; omega
    refine ⟨hP, hz, ?_⟩
    rw [roundNorm_val _ _ _ _ (by rw [hd]; omega) (by rw [hd]; omega), hd]
    generalize val4 (p3, p2, p1, p0) = P
    simp only [rneNat]
    have e1 : 2 * P % 2 ^ 53 = 2 * (P % 2 ^ 52) := by omega
    have e2 : 2 * P / 2 ^ 53 = P / 2 ^ 52 := by omega
    rw [e1, e2]
    split <;> split <;> omega
  · right
    simp only [eqSel_neg hz]
    have hP : 2 ^ 105 ≤ val4 (p3, p2, p1, p0) := by simp only [val4] at *; omega
    refine ⟨hP, ?_, roundNorm_val _ _ _ _ hP hhi⟩
    simp only [val4] at hhi
    omega

/-! ## The multiplication on words -/

/-- The product of two binary64 bit patterns, each as its upper and lower `u32` word, as the
two words of the result. `ah` and `bh` are the upper 21 bits of the significands, with the
implicit leading bit; the significands are multiplied exactly (`prodWords`) and rounded
(`roundWords`). The upper result word is the sum of the exponent `ea + eb + n - 1024` at bit
20, the upper word `rhi` of the rounded significand, whose leading bit (bit 20) adds one to the
exponent, and the sign at bit 31. A significand that rounds up to `2^53` has `rhi = 2^21` and
`rlo = 0`, which adds two to the exponent and leaves a zero fraction, the same value. The sign
is the sum of the two sign bits shifted to bit 31, where a sum of `2` wraps to `0`. -/
def mulWords (a_hi a_lo b_hi b_lo : BitVec 32) : BitVec 32 × BitVec 32 :=
  let ah := (a_hi &&& (0xFFFFF : BitVec 32)) + (0x100000 : BitVec 32)
  let bh := (b_hi &&& (0xFFFFF : BitVec 32)) + (0x100000 : BitVec 32)
  let p := prodWords ah a_lo bh b_lo
  let r := roundWords p.1 p.2.1 p.2.2.1 p.2.2.2
  let e := ((a_hi >>> 20) &&& (0x7FF : BitVec 32)) + ((b_hi >>> 20) &&& (0x7FF : BitVec 32)) + r.2.2 + (0xFFFFFC00 : BitVec 32)
  let sign := ((a_hi >>> 31) + (b_hi >>> 31)) <<< 31
  ((e <<< 20) + r.1 + sign, r.2.1)

/-- `mulWords` on the halves of two 64-bit patterns, as a 64-bit pattern. -/
def mulBits (a b : BitVec 64) : BitVec 64 :=
  let w := mulWords (hi a) (lo a) (hi b) (lo b)
  w.1 ++ w.2

theorem toNat_hi (x : BitVec 64) : (hi x).toNat = x.toNat / 2 ^ 32 := by
  have := x.isLt
  rw [hi, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem toNat_lo (x : BitVec 64) : (lo x).toNat = x.toNat % 2 ^ 32 := by
  rw [lo, BitVec.toNat_setWidth]

/-- `roundSig` on a number of `53 + d` bits, `d > 0`. -/
theorem roundSig_eq {N d : Nat} (h1 : 2 ^ (52 + d) ≤ N) (h2 : N < 2 ^ (53 + d)) (hd : 0 < d)
    (k : Int) :
    roundSig N k =
      if rneNat N (2 ^ d) = 2 ^ 53 then (2 ^ 52, k + d + 1) else (rneNat N (2 ^ d), k + d) := by
  have h53 : 2 ^ 53 ≤ 2 ^ (52 + d) := Nat.pow_le_pow_right (by decide) (by omega)
  have hN0 : N ≠ 0 := by omega
  have ha : 52 + d ≤ N.log2 := (Nat.le_log2 hN0).2 h1
  have hb : N.log2 < 53 + d := (Nat.log2_lt hN0).2 h2
  have hl : N.log2 - 52 = d := by omega
  simp only [roundSig]
  rw [if_neg (by omega), hl, divRound_natCast, Int.toNat_ofNat]

/-- The upper result word of `mulWords`, with the lower word, as a 64-bit number: the sign, the
exponent field `ea + eb + n + c - 1023` and the fraction of the rounded significand `R`, where
`c` is `1` when `R = 2^53`. -/
theorem pack_val (a_hi b_hi rhi rlo n : BitVec 32) (c : Nat)
    (hn : n.toNat ≤ 1) (hRlo : 2 ^ 52 ≤ rhi.toNat * 2 ^ 32 + rlo.toNat)
    (hc : (c = 0 ∧ rhi.toNat * 2 ^ 32 + rlo.toNat < 2 ^ 53) ∨
      (c = 1 ∧ rhi.toNat * 2 ^ 32 + rlo.toNat = 2 ^ 53))
    (hlo : 1024 ≤ a_hi.toNat / 2 ^ 20 % 2 ^ 11 + b_hi.toNat / 2 ^ 20 % 2 ^ 11 + n.toNat + c)
    (hhi : a_hi.toNat / 2 ^ 20 % 2 ^ 11 + b_hi.toNat / 2 ^ 20 % 2 ^ 11 + n.toNat + c ≤ 3069) :
    (((((a_hi >>> 20) &&& (0x7FF : BitVec 32)) + ((b_hi >>> 20) &&& (0x7FF : BitVec 32)) + n + (0xFFFFFC00 : BitVec 32)) <<< 20) + rhi +
        (((a_hi >>> 31) + (b_hi >>> 31)) <<< 31) ++ rlo).toNat =
      (a_hi.toNat / 2 ^ 31 + b_hi.toNat / 2 ^ 31) % 2 * 2 ^ 63 +
        (a_hi.toNat / 2 ^ 20 % 2 ^ 11 + b_hi.toNat / 2 ^ 20 % 2 ^ 11 + n.toNat + c - 1023) * 2 ^ 52 +
        (rhi.toNat * 2 ^ 32 + rlo.toNat - (1 + c) * 2 ^ 52) := by
  have hk : (0xFFFFFC00 : BitVec 32).toNat = 4294966272 := rfl
  have h1 := a_hi.isLt
  have h2 := b_hi.isLt
  have h3 := rhi.isLt
  have h4 := rlo.isLt
  rw [toNat_append']
  simp only [BitVec.toNat_add, toNat_shl, toNat_shr, toNat_and_11, hk]
  have hea : a_hi.toNat / 2 ^ 20 % 2 ^ 11 < 2 ^ 11 := Nat.mod_lt _ (by decide)
  have heb : b_hi.toNat / 2 ^ 20 % 2 ^ 11 < 2 ^ 11 := Nat.mod_lt _ (by decide)
  generalize a_hi.toNat / 2 ^ 20 % 2 ^ 11 = ea at *
  generalize b_hi.toNat / 2 ^ 20 % 2 ^ 11 = eb at *
  have hsa : a_hi.toNat / 2 ^ 31 ≤ 1 := by omega
  have hsb : b_hi.toNat / 2 ^ 31 ≤ 1 := by omega
  generalize a_hi.toNat / 2 ^ 31 = sa at *
  generalize b_hi.toNat / 2 ^ 31 = sb at *
  have hE : (((ea + eb) % 2 ^ 32 + n.toNat) % 2 ^ 32 + 4294966272) % 2 ^ 32 =
      (ea + eb + n.toNat + 4294966272) % 2 ^ 32 := by omega
  have hEs : ((ea + eb + n.toNat + 4294966272) % 2 ^ 32 * 2 ^ 20 % 2 ^ 32 + rhi.toNat) % 2 ^ 32 =
      (ea + eb + n.toNat + c - 1023) * 2 ^ 20 + (rhi.toNat - (1 + c) * 2 ^ 20) := by
    obtain ⟨rfl, hR⟩ | ⟨rfl, hR⟩ := hc <;> omega
  have hS : (sa + sb) % 2 ^ 32 * 2 ^ 31 % 2 ^ 32 = (sa + sb) % 2 * 2 ^ 31 := by omega
  rw [hE, hEs, hS]
  have hrh : (1 + c) * 2 ^ 20 ≤ rhi.toNat := by obtain ⟨rfl, hR⟩ | ⟨rfl, hR⟩ := hc <;> omega
  have hex : ea + eb + n.toNat + c - 1023 ≤ 2046 := by omega
  generalize ea + eb + n.toNat + c - 1023 = E at *
  obtain ⟨rfl, hR⟩ | ⟨rfl, hR⟩ := hc <;> omega

/-- Multiplication of normal binary64 numbers on `u32` words agrees with the format: for all
normal bit patterns `a` and `b` whose rounded product has an exponent of the normal range, the
result of `mulBits` is a normal bit pattern whose value is the exact product of the values of
`a` and `b`, rounded to nearest-even to 53 significant bits (`mulSpec`). By `decode_inj`, it is
the only such bit pattern. -/
set_option maxRecDepth 4096 in
theorem mulBits_correct (a b : BitVec 64) (ha : IsNormal a) (hb : IsNormal b)
    (hr : -1074 ≤ (mulSpec (decode a) (decode b)).e ∧ (mulSpec (decode a) (decode b)).e ≤ 971) :
    IsNormal (mulBits a b) ∧ decode (mulBits a b) = mulSpec (decode a) (decode b) := by
  have hA := a.isLt
  have hB := b.isLt
  have hk : (0x100000 : BitVec 32).toNat = 1048576 := rfl
  simp only [IsNormal, expField] at ha hb
  simp only [mulBits, mulWords]
  generalize hah : (hi a &&& (0xFFFFF : BitVec 32)) + 0x100000 = ah
  generalize hbh : (hi b &&& (0xFFFFF : BitVec 32)) + 0x100000 = bh
  have hah' : ah.toNat = a.toNat / 2 ^ 32 % 2 ^ 20 + 2 ^ 20 := by
    rw [← hah, BitVec.toNat_add, toNat_and_20, toNat_hi, hk]; omega
  have hbh' : bh.toNat = b.toNat / 2 ^ 32 % 2 ^ 20 + 2 ^ 20 := by
    rw [← hbh, BitVec.toNat_add, toNat_and_20, toNat_hi, hk]; omega
  have hma : ah.toNat * 2 ^ 32 + (lo a).toNat = 2 ^ 52 + fracField a := by
    rw [hah', toNat_lo, fracField]; omega
  have hmb : bh.toNat * 2 ^ 32 + (lo b).toNat = 2 ^ 52 + fracField b := by
    rw [hbh', toNat_lo, fracField]; omega
  have hprod := prodWords_val ah (lo a) bh (lo b) (by omega) (by omega)
  rw [hma, hmb] at hprod
  have hfa : fracField a < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hfb : fracField b < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hPlo : 2 ^ 52 * 2 ^ 52 ≤ (2 ^ 52 + fracField a) * (2 ^ 52 + fracField b) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hPhi : (2 ^ 52 + fracField a) * (2 ^ 52 + fracField b) < 2 ^ 53 * 2 ^ 53 :=
    Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  generalize prodWords ah (lo a) bh (lo b) = p at hprod ⊢
  obtain ⟨p3, p2, p1, p0⟩ := p
  have hround := roundWords_val p3 p2 p1 p0 (by rw [hprod]; exact hPlo) (by rw [hprod]; exact hPhi)
  rw [hprod] at hround
  simp only []
  generalize roundWords p3 p2 p1 p0 = r at hround ⊢
  obtain ⟨rhi, rlo, n⟩ := r
  simp only [] at hround ⊢
  have hEa : (hi a).toNat / 2 ^ 20 % 2 ^ 11 = a.toNat / 2 ^ 52 % 2 ^ 11 := by rw [toNat_hi]; omega
  have hEb : (hi b).toNat / 2 ^ 20 % 2 ^ 11 = b.toNat / 2 ^ 52 % 2 ^ 11 := by rw [toNat_hi]; omega
  have hSa : (hi a).toNat / 2 ^ 31 = a.toNat / 2 ^ 63 := by rw [toNat_hi]; omega
  have hSb : (hi b).toNat / 2 ^ 31 = b.toNat / 2 ^ 63 := by rw [toNat_hi]; omega
  have hpack := pack_val (hi a) (hi b) rhi rlo n
  rw [hEa, hEb, hSa, hSb] at hpack
  generalize ((((hi a >>> 20) &&& (0x7FF : BitVec 32)) + ((hi b >>> 20) &&& (0x7FF : BitVec 32)) + n + (0xFFFFFC00 : BitVec 32)) <<< 20) + rhi +
        (((hi a >>> 31) + (hi b >>> 31)) <<< 31) ++ rlo = x at hpack ⊢
  have hX := x.isLt
  simp only [mulSpec, decode, expField, signBit] at hr ⊢
  generalize hP : (2 ^ 52 + fracField a) * (2 ^ 52 + fracField b) = P at *
  have hsign : ∀ c : Nat, x.toNat = (a.toNat / 2 ^ 63 + b.toNat / 2 ^ 63) % 2 * 2 ^ 63 + c →
      c < 2 ^ 63 → decide (2 ^ 63 ≤ x.toNat) = (decide (2 ^ 63 ≤ a.toNat) != decide (2 ^ 63 ≤ b.toNat)) := by
    intro c hx hc
    by_cases h1 : 2 ^ 63 ≤ a.toNat <;> by_cases h2 : 2 ^ 63 ≤ b.toNat <;>
      simp only [h1, h2, decide_true, decide_false, bne_self_eq_false, Bool.true_bne, Bool.false_bne,
        Bool.not_true, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  generalize hEA : a.toNat / 2 ^ 52 % 2 ^ 11 = ea at *
  generalize hEB : b.toNat / 2 ^ 52 % 2 ^ 11 = eb at *
  simp only [IsNormal, expField, fracField, Fp.mk.injEq]
  obtain ⟨hlt, hn, hR⟩ | ⟨hge, hn, hR⟩ := hround
  · rw [roundSig_eq (d := 52) hPlo hlt (by decide), ← hR] at hr ⊢
    by_cases hc : rhi.toNat * 2 ^ 32 + rlo.toNat = 2 ^ 53
    · simp only [if_pos hc] at hr ⊢
      have hp := hpack 1 (by omega) (by omega) (Or.inr ⟨rfl, hc⟩) (by omega) (by omega)
      refine ⟨by omega, hsign _ hp (by omega), by omega, by omega⟩
    · simp only [if_neg hc] at hr ⊢
      have hRle : rhi.toNat * 2 ^ 32 + rlo.toNat ≤ 2 ^ 53 := by
        rw [hR]; simp only [rneNat]; split <;> omega
      have hRge : 2 ^ 52 ≤ rhi.toNat * 2 ^ 32 + rlo.toNat := by
        rw [hR]; simp only [rneNat]; split <;> omega
      have hp := hpack 0 (by omega) hRge (Or.inl ⟨rfl, by omega⟩) (by omega) (by omega)
      refine ⟨by omega, hsign _ hp (by omega), by omega, by omega⟩
  · rw [roundSig_eq (d := 53) hge hPhi (by decide), ← hR] at hr ⊢
    by_cases hc : rhi.toNat * 2 ^ 32 + rlo.toNat = 2 ^ 53
    · simp only [if_pos hc] at hr ⊢
      have hp := hpack 1 (by omega) (by omega) (Or.inr ⟨rfl, hc⟩) (by omega) (by omega)
      refine ⟨by omega, hsign _ hp (by omega), by omega, by omega⟩
    · simp only [if_neg hc] at hr ⊢
      have hRle : rhi.toNat * 2 ^ 32 + rlo.toNat ≤ 2 ^ 53 := by
        rw [hR]; simp only [rneNat]; split <;> omega
      have hRge : 2 ^ 52 ≤ rhi.toNat * 2 ^ 32 + rlo.toNat := by
        rw [hR]; simp only [rneNat]; split <;> omega
      have hp := hpack 0 (by omega) hRge (Or.inl ⟨rfl, by omega⟩) (by omega) (by omega)
      refine ⟨by omega, hsign _ hp (by omega), by omega, by omega⟩

end LimbFloat
