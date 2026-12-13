import ExactRational.Fixed
import Evidentc.Ir.U64

/-!
# The product of two binary64 significands on `u32` words, rounded and packed

A binary64 bit pattern is two `u32` words, its upper half `hi` and its lower half `lo`
(`Evidentc.Ir.U64`). `mulWords` computes, with wrapping `+` and `*`, shifts, masks and the
selections `ltSel` and `eqSel` of `u32` words only, the two words of a product:

1. the significands with their implicit leading bit, each in two words, are multiplied exactly
   into four words by `ExactRational.mul2Words` of experiments/exact-rational
   (`ExactRational.toNat_mul2Words`);
2. the product `P`, of 105 or 106 bits, is normalized so that its leading bit is bit 105
   (`roundWords`: `n` is `1` when it already is) and rounded to its upper 53 bits, to nearest
   with ties to even (`roundNorm`, `roundNorm_val`, `roundWords_val`);
3. the sign, the exponent field and the rounded significand are packed (`pack_val`): a
   significand that rounds up to `2^53` carries into the exponent field by the addition
   itself.

This module states the result on the fields of the bit patterns as natural numbers
(`mulBits_toNat`) and mentions no floating-point model; `LimbFloat.Agree` relates it to the
model of experiments/binary-format.
-/

namespace LimbFloat

open Evidentc.Ir Evidentc.Ir.U64 ExactRational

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

/-- The number of four words, upper first, is the number of the four limbs, lower first
(`ExactRational.Limbs.toNat`). -/
theorem val4_eq (p0 p1 p2 p3 : BitVec 32) :
    Limbs.toNat [p0, p1, p2, p3] = val4 (p3, p2, p1, p0) := by
  simp only [Limbs.toNat_cons, Limbs.toNat_nil, val4]; omega

theorem toNat_two (x0 x1 : BitVec 32) : Limbs.toNat [x0, x1] = x0.toNat + 2 ^ 32 * x1.toNat := by
  simp only [Limbs.toNat_cons, Limbs.toNat_nil]; omega

/-! ## Normalization and rounding -/

/-- `N / D` rounded to nearest, ties to even, on natural numbers: the quotient, plus one when
the remainder is above half of `D`, or is half of `D` with an odd quotient. -/
def rneNat (N D : Nat) : Nat :=
  if D < 2 * (N % D) ∨ (2 * (N % D) = D ∧ N / D % 2 = 1) then N / D + 1 else N / D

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
upper and the lower word of the result. `ah` and `bh` are the upper 21 bits of the
significands, with the implicit leading bit; the significands are multiplied exactly
(`ExactRational.mul2Words`) and rounded (`roundWords`). The upper result word is the sum of
the exponent `ea + eb + n - 1024` at bit 20, the upper word `rhi` of the rounded significand,
whose leading bit (bit 20) adds one to the exponent, and the sign at bit 31. A significand that
rounds up to `2^53` has `rhi = 2^21` and `rlo = 0`, which adds two to the exponent and leaves a
zero fraction, the same value. The sign is the sum of the two sign bits shifted to bit 31,
where a sum of `2` wraps to `0`. -/
def mulWords (a_hi a_lo b_hi b_lo : BitVec 32) : BitVec 32 × BitVec 32 :=
  let ah := (a_hi &&& (0xFFFFF : BitVec 32)) + (0x100000 : BitVec 32)
  let bh := (b_hi &&& (0xFFFFF : BitVec 32)) + (0x100000 : BitVec 32)
  let p := mul2Words a_lo ah b_lo bh
  let r := roundWords (p.getD 3 0) (p.getD 2 0) (p.getD 1 0) (p.getD 0 0)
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

set_option maxRecDepth 8192 in
/-- The arithmetic of `pack_val`: an exponent field `E`, a sign `s` and the upper word `rhi` of
a significand with its leading bit (and one more unit of the exponent when `c = 1`), added in
one `u32` word above the lower word `rlo`, are the three fields of a 64-bit pattern. -/
theorem pack_nat (E s c rhi rlo : Nat) (hE1 : 1 ≤ E) (hE : E ≤ 2046) (hs : s ≤ 1)
    (h4 : rlo < 2 ^ 32) (hrh : (1 + c) * 2 ^ 20 ≤ rhi)
    (hc : (c = 0 ∧ rhi * 2 ^ 32 + rlo < 2 ^ 53) ∨ (c = 1 ∧ rhi * 2 ^ 32 + rlo = 2 ^ 53)) :
    (E * 2 ^ 20 + (rhi - (1 + c) * 2 ^ 20) + s * 2 ^ 31) % 2 ^ 32 * 2 ^ 32 + rlo =
      s * 2 ^ 63 + E * 2 ^ 52 + (rhi * 2 ^ 32 + rlo - (1 + c) * 2 ^ 52) := by
  -- In smaller steps than one `omega` over the whole goal, which exceeded the maximum recursion
  -- depth under Lean v4.36: the word is below `2^32`, so `% 2^32` drops, and the two
  -- truncated subtractions agree.
  have hX : E * 2 ^ 20 + (rhi - (1 + c) * 2 ^ 20) + s * 2 ^ 31 < 2 ^ 32 := by
    obtain ⟨rfl, hR⟩ | ⟨rfl, hR⟩ := hc <;>
      first
        | omega
        | (simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hrh hR ⊢; omega)
  have hsub : rhi * 2 ^ 32 + rlo - (1 + c) * 2 ^ 52 = (rhi - (1 + c) * 2 ^ 20) * 2 ^ 32 + rlo := by
    omega
  rw [Nat.mod_eq_of_lt hX, hsub]
  generalize rhi - (1 + c) * 2 ^ 20 = D
  omega

/-- The upper result word of `mulWords`, with the lower word, as a 64-bit number: for exponent
fields `A` and `B`, the bit `n`, the constant `K = 2^32 - 1024` and the sign `S = s · 2^31`,
the word `((A + B + n + K) << 20) + rhi + S` above `rlo` holds the sign `s`, the exponent field
`A + B + n + c - 1023` and the fraction of the rounded significand `R = rhi · 2^32 + rlo`, where
`c` is `1` when `R = 2^53`. Stated for words `A`, `B`, `K` and `S` in place of the expressions
that `mulWords` has there. -/
theorem pack_val (A B n K rhi S rlo : BitVec 32) (s c : Nat)
    (hK : K.toNat = 4294966272) (hS : S.toNat = s * 2 ^ 31) (hs : s ≤ 1)
    (hRlo : 2 ^ 52 ≤ rhi.toNat * 2 ^ 32 + rlo.toNat)
    (hc : (c = 0 ∧ rhi.toNat * 2 ^ 32 + rlo.toNat < 2 ^ 53) ∨
      (c = 1 ∧ rhi.toNat * 2 ^ 32 + rlo.toNat = 2 ^ 53))
    (hlo : 1024 ≤ A.toNat + B.toNat + n.toNat + c)
    (hhi : A.toNat + B.toNat + n.toNat + c ≤ 3069) :
    ((((A + B + n + K) <<< 20) + rhi + S) ++ rlo).toNat =
      s * 2 ^ 63 + (A.toNat + B.toNat + n.toNat + c - 1023) * 2 ^ 52 +
        (rhi.toNat * 2 ^ 32 + rlo.toNat - (1 + c) * 2 ^ 52) := by
  have h3 := rhi.isLt
  have h4 := rlo.isLt
  rw [toNat_append']
  simp only [BitVec.toNat_add, toNat_shl, hK, hS]
  generalize A.toNat = ea at *
  generalize B.toNat = eb at *
  have hE : (((ea + eb) % 2 ^ 32 + n.toNat) % 2 ^ 32 + 4294966272) % 2 ^ 32 =
      (ea + eb + n.toNat + 4294966272) % 2 ^ 32 := by omega
  have hEs : ((ea + eb + n.toNat + 4294966272) % 2 ^ 32 * 2 ^ 20 % 2 ^ 32 + rhi.toNat) % 2 ^ 32 =
      (ea + eb + n.toNat + c - 1023) * 2 ^ 20 + (rhi.toNat - (1 + c) * 2 ^ 20) := by
    obtain ⟨rfl, hR⟩ | ⟨rfl, hR⟩ := hc <;> omega
  rw [hE, hEs]
  have hrh : (1 + c) * 2 ^ 20 ≤ rhi.toNat := by obtain ⟨rfl, hR⟩ | ⟨rfl, hR⟩ := hc <;> omega
  exact pack_nat _ s c _ _ (by omega) (by omega) hs h4 hrh hc

/-! ## The result, on the fields of the bit patterns -/

/-- The exponent field of a binary64 bit pattern: bits 52 to 62. -/
def expF (x : BitVec 64) : Nat := x.toNat / 2 ^ 52 % 2 ^ 11

/-- The fraction field: bits 0 to 51. -/
def fracF (x : BitVec 64) : Nat := x.toNat % 2 ^ 52

/-- The sign bit: bit 63. -/
def sgnF (x : BitVec 64) : Nat := x.toNat / 2 ^ 63

/-- `1` when the product `P` of two significands of 53 bits has 106 bits, `0` when it has
105. -/
def topBit (P : Nat) : Nat := if P < 2 ^ 105 then 0 else 1

/-- The product `P` of two significands rounded to 53 significant bits, to nearest, ties to
even: a number from `2^52` to `2^53`. -/
def rounded (P : Nat) : Nat := rneNat P (2 ^ (52 + topBit P))

/-- `1` when the rounded significand is `2^53`, which is `2^52` one binade higher. -/
def carryOut (P : Nat) : Nat := if rounded P = 2 ^ 53 then 1 else 0

/-- The exact product of the two significands, each with its implicit leading bit. -/
def sigProd (a b : BitVec 64) : Nat := (2 ^ 52 + fracF a) * (2 ^ 52 + fracF b)

/-- The exponent field of the result, plus `1023`. -/
def expSum (a b : BitVec 64) : Nat :=
  expF a + expF b + topBit (sigProd a b) + carryOut (sigProd a b)

/-- The 64 bits of `mulBits a b`, when the exponent field of the result is from `1` to `2046`
(`1024 ≤ expSum a b ≤ 3069`): the sign is the sum of the signs modulo 2, the exponent field is
`expSum a b - 1023`, and the fraction field is the rounded product of the significands without
its leading bit. The fraction fields of `a` and `b` are read with an implicit leading bit
whatever their exponent fields are. -/
theorem mulBits_toNat (a b : BitVec 64) (hlo : 1024 ≤ expSum a b) (hhi : expSum a b ≤ 3069) :
    (mulBits a b).toNat =
      (sgnF a + sgnF b) % 2 * 2 ^ 63 + (expSum a b - 1023) * 2 ^ 52 +
        (rounded (sigProd a b) - (1 + carryOut (sigProd a b)) * 2 ^ 52) := by
  have hA := a.isLt
  have hB := b.isLt
  have hk : (0x100000 : BitVec 32).toNat = 1048576 := rfl
  simp only [mulBits, mulWords]
  generalize hah : (hi a &&& (0xFFFFF : BitVec 32)) + 0x100000 = ah
  generalize hbh : (hi b &&& (0xFFFFF : BitVec 32)) + 0x100000 = bh
  have hah' : ah.toNat = a.toNat / 2 ^ 32 % 2 ^ 20 + 2 ^ 20 := by
    rw [← hah, BitVec.toNat_add, toNat_and_20, toNat_hi, hk]; omega
  have hbh' : bh.toNat = b.toNat / 2 ^ 32 % 2 ^ 20 + 2 ^ 20 := by
    rw [← hbh, BitVec.toNat_add, toNat_and_20, toNat_hi, hk]; omega
  clear hk
  have hma : (lo a).toNat + 2 ^ 32 * ah.toNat = 2 ^ 52 + fracF a := by
    rw [hah', toNat_lo, fracF]; omega
  have hmb : (lo b).toNat + 2 ^ 32 * bh.toNat = 2 ^ 52 + fracF b := by
    rw [hbh', toNat_lo, fracF]; omega
  have hprod := toNat_mul2Words (lo a) ah (lo b) bh
  obtain ⟨p0, p1, p2, p3, hp⟩ : ∃ p0 p1 p2 p3, mul2Words (lo a) ah (lo b) bh = [p0, p1, p2, p3] :=
    ⟨_, _, _, _, rfl⟩
  rw [hp]
  rw [hp, val4_eq, toNat_two, toNat_two, hma, hmb] at hprod
  have hv : val4 (p3, p2, p1, p0) = sigProd a b := hprod
  clear hprod
  have hfa : fracF a < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hfb : fracF b < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hPlo : 2 ^ 52 * 2 ^ 52 ≤ sigProd a b := Nat.mul_le_mul (by omega) (by omega)
  have hPhi : sigProd a b < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have hround := roundWords_val p3 p2 p1 p0 (by rw [hv]; exact hPlo) (by rw [hv]; exact hPhi)
  rw [hv] at hround
  have hg0 : [p0, p1, p2, p3].getD 0 0 = p0 := rfl
  have hg1 : [p0, p1, p2, p3].getD 1 0 = p1 := rfl
  have hg2 : [p0, p1, p2, p3].getD 2 0 = p2 := rfl
  have hg3 : [p0, p1, p2, p3].getD 3 0 = p3 := rfl
  rw [hg0, hg1, hg2, hg3]
  generalize roundWords p3 p2 p1 p0 = r at hround ⊢
  obtain ⟨rhi, rlo, n⟩ := r
  simp only [] at hround ⊢
  have hA : ((hi a >>> 20) &&& (0x7FF : BitVec 32)).toNat = expF a := by
    rw [toNat_and_11, toNat_shr, toNat_hi, expF]; omega
  have hB : ((hi b >>> 20) &&& (0x7FF : BitVec 32)).toNat = expF b := by
    rw [toNat_and_11, toNat_shr, toNat_hi, expF]; omega
  have hS : (((hi a >>> 31) + (hi b >>> 31)) <<< 31).toNat = (sgnF a + sgnF b) % 2 * 2 ^ 31 := by
    rw [toNat_shl, BitVec.toNat_add, toNat_shr, toNat_shr, toNat_hi, toNat_hi, sgnF, sgnF]; omega
  have hpack := pack_val ((hi a >>> 20) &&& (0x7FF : BitVec 32))
    ((hi b >>> 20) &&& (0x7FF : BitVec 32)) n (0xFFFFFC00 : BitVec 32) rhi
    (((hi a >>> 31) + (hi b >>> 31)) <<< 31) rlo ((sgnF a + sgnF b) % 2)
  rw [hA, hB] at hpack
  have hs2 : (sgnF a + sgnF b) % 2 ≤ 1 := by omega
  simp only [expSum] at hlo hhi ⊢
  generalize sigProd a b = P at *
  have hn_R : n.toNat = topBit P ∧ rhi.toNat * 2 ^ 32 + rlo.toNat = rounded P := by
    obtain ⟨hlt, hn, hR⟩ | ⟨hge, hn, hR⟩ := hround
    · rw [rounded, topBit, if_pos hlt]; exact ⟨hn, hR⟩
    · rw [rounded, topBit, if_neg (by omega)]; exact ⟨hn, hR⟩
  obtain ⟨hn, hR⟩ := hn_R
  have hRge : 2 ^ 52 ≤ rounded P ∧ rounded P ≤ 2 ^ 53 := by
    unfold rounded rneNat topBit
    by_cases hlt : P < 2 ^ 105
    · rw [if_pos hlt]; split <;> omega
    · rw [if_neg hlt]; split <;> omega
  have hntop : topBit P ≤ 1 := by unfold topBit; split <;> omega
  rw [← hn] at hlo hhi hntop ⊢
  rw [← hR]
  by_cases hc : rounded P = 2 ^ 53
  · have hc1 : carryOut P = 1 := if_pos hc
    rw [hc1] at hlo hhi ⊢
    exact hpack 1 rfl hS hs2 (by omega) (Or.inr ⟨rfl, hR.trans hc⟩) hlo hhi
  · have hc0 : carryOut P = 0 := if_neg hc
    rw [hc0] at hlo hhi ⊢
    exact hpack 0 rfl hS hs2 (by omega) (Or.inl ⟨rfl, by omega⟩) hlo hhi

end LimbFloat
