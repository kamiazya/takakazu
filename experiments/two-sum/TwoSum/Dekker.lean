import TwoSum.Veltkamp

/-!
# Dekker's product on the binary32 model

`TwoSum.dekkerErr` is Dekker's error term of a product without a fused multiply-add,
`(((ah · bh − p) + ah · bl) + al · bh) + al · bl` with `p = a · b` and Veltkamp's splits of
`a` and `b` (`TwoSum.Programs`, `TwoSum.Veltkamp`). `dekker_exact`: on
`Evidentc.Binary32.rne`, for finite `a`, `b` with `4097 · |a| ≤ MAX`, `4097 · |b| ≤ MAX`,
`ulpExp|a| + ulpExp|b| ≥ 149` (the exponent condition of `TwoSum.twoProd_exact`: no partial
product falls below the smallest subnormal) and `|a · b| ≤ 2^127` (in units,
`|a| · |b| ≤ 2^276 · 2^149`: no partial product overflows), `p` and `e` are finite and
`a · b = p + e` exactly.

The proof is on the integer grid (`dekker_grid`): every partial product is a multiple of the
product of the spacings of its factors and at most `2^24` times it, so it is exact; each
partial sum equals `a · b − p` minus the partial products not yet added, is a multiple of the
smaller of the spacing of `a · b` and of the spacings of the products added so far, and is
small enough to be a grid value at that spacing; the last one is the error `a · b − p`, a grid
value by `TwoSum.prod_err_rep`. The magnitude bounds are proved by `omega` in small lemmas
(`bnd_t1` and the others), each on natural numbers.

Each hypothesis is needed on a concrete input, decided by the kernel: the split's bound is
sharp at `0x797FF001` (`split_overflow_breaks`), a product above `2^127` overflows in
`ah · bh` (`dekker_product_overflow_breaks`), and without the exponent condition the error is
below the smallest subnormal (`dekker_underflow_breaks`).

This module depends on Lean core and evidentc only.
-/

set_option exponentiation.threshold 512

namespace TwoSum

open Evidentc Evidentc.Binary32

/-! ## Dekker's product on the grid -/

/-- The product of a multiple of `2^i` and a multiple of `2^j`, with `i + j ≥ 149`, is an
integer number `Y` of units, a multiple of `2^(i + j − 149)`. -/
theorem prod_units {x y : Int} {i j : Nat} (h : 149 ≤ i + j) (hx : Dvd2 i x) (hy : Dvd2 j y) :
    ∃ Y : Int, x * y = Y * ((2 ^ 149 : Nat) : Int) ∧ Dvd2 (i + j - 149) Y := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  refine ⟨((2 ^ (i + j - 149) : Nat) : Int) * (p * q), ?_, ⟨p * q, rfl⟩⟩
  have e : ((2 ^ i : Nat) : Int) * ((2 ^ j : Nat) : Int) =
      ((2 ^ (i + j - 149) : Nat) : Int) * ((2 ^ 149 : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add, Nat.sub_add_cancel h]
  rw [hp, hq]
  generalize ((2 ^ i : Nat) : Int) = u at *
  generalize ((2 ^ j : Nat) : Int) = v at *
  generalize ((2 ^ (i + j - 149) : Nat) : Int) = w at *
  generalize ((2 ^ 149 : Nat) : Int) = P at *
  rw [show u * p * (v * q) = (u * v) * (p * q) by ac_rfl, e]
  ac_rfl

theorem natAbs_scaled {x y Y : Int} (h : x * y = Y * ((2 ^ 149 : Nat) : Int)) :
    Y.natAbs * 2 ^ 149 = x.natAbs * y.natAbs := by
  have := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this
  exact this.symm

/-- Bounds of the factors bound their product in units. -/
theorem scale_le {y s t c1 c2 k1 k2 i j m : Nat} (he : y * 2 ^ 149 = s * t)
    (hs : k1 * s ≤ c1 * 2 ^ i) (ht : k2 * t ≤ c2 * 2 ^ j) (hm : i + j = m + 149) :
    k1 * k2 * y ≤ c1 * c2 * 2 ^ m := by
  have h := Nat.mul_le_mul hs ht
  rw [Nat.mul_mul_mul_comm, ← he, Nat.mul_mul_mul_comm c1, ← Nat.pow_add, hm, Nat.pow_add,
    ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos 149)

theorem scale_lt {y s t c1 c2 i j m : Nat} (he : y * 2 ^ 149 = s * t)
    (hs : s < c1 * 2 ^ i) (ht : t < c2 * 2 ^ j) (hm : i + j = m + 149) :
    y < c1 * c2 * 2 ^ m := by
  have h := Nat.mul_lt_mul_of_lt_of_lt hs ht
  rw [← he, Nat.mul_mul_mul_comm c1, ← Nat.pow_add, hm, Nat.pow_add, ← Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right h

/-- Bounds of the factors relative to other factors bound the products relative to each other. -/
theorem rel_le {y x s t s' t' c1 c2 k1 k2 : Nat} (hy : y * 2 ^ 149 = s * t)
    (hx : x * 2 ^ 149 = s' * t') (hs : k1 * s ≤ c1 * s') (ht : k2 * t ≤ c2 * t') :
    k1 * k2 * y ≤ c1 * c2 * x := by
  have h := Nat.mul_le_mul hs ht
  rw [Nat.mul_mul_mul_comm, ← hy, Nat.mul_mul_mul_comm c1, ← hx, ← Nat.mul_assoc,
    ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos 149)

/-- A spacing exponent bounded through a bound of the value. -/
theorem pow_E_le {z : Int} {m k : Nat} (h : z.natAbs < 2 ^ k * 2 ^ m * 2 ^ 24) :
    2 ^ E z ≤ 2 ^ k * 2 ^ m := by
  rw [← Nat.pow_add, ← Nat.pow_add] at h
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (ulpExp_le_of_lt h)

theorem repI_of_min {z : Int} {g m : Nat} (hd : Dvd2 (min g m) z) (h1 : z.natAbs ≤ 2 ^ g * 2 ^ 24)
    (h2 : z.natAbs ≤ 2 ^ m * 2 ^ 24) : RepI z := by
  apply repI_of_dvd2_le hd
  rcases Nat.le_total g m with h | h
  · rw [Nat.min_eq_left h]; exact h1
  · rw [Nat.min_eq_right h]; exact h2

theorem split_abs {A Ah Al : Int} (h : Ah + Al = A) :
    A.natAbs ≤ Ah.natAbs + Al.natAbs ∧ Ah.natAbs ≤ A.natAbs + Al.natAbs := by omega

/-- The partial sums of Dekker's error term, as the error `X − P` minus what is not yet added. -/
theorem tri_sums {X P Y1 Y2 Y3 Y4 : Int} (h : Y1 + Y2 + Y3 + Y4 = X) :
    (Y1 - P).natAbs ≤ (X - P).natAbs + Y2.natAbs + Y3.natAbs + Y4.natAbs ∧
      (Y1 - P + Y2).natAbs ≤ (X - P).natAbs + (Y3 + Y4).natAbs ∧
      (Y1 - P + Y2 + Y3).natAbs ≤ (X - P).natAbs + Y4.natAbs ∧
      (Y3 + Y4).natAbs ≤ Y3.natAbs + Y4.natAbs ∧
      Y1.natAbs ≤ X.natAbs + Y2.natAbs + Y3.natAbs + Y4.natAbs := by
  omega

/-! ### Arithmetic on the magnitudes, each in a small context -/

theorem sum_units {X Y1 Y2 Y3 Y4 : Int}
    (h : X * ((2 ^ 149 : Nat) : Int) = Y1 * ((2 ^ 149 : Nat) : Int) + Y2 * ((2 ^ 149 : Nat) : Int) +
      Y3 * ((2 ^ 149 : Nat) : Int) + Y4 * ((2 ^ 149 : Nat) : Int)) : Y1 + Y2 + Y3 + Y4 = X := by
  omega

theorem sum_shift {X Y1 Y2 Y3 Y4 : Int} (h : Y1 + Y2 + Y3 + Y4 = X) (P : Int) :
    Y1 - P + Y2 + Y3 + Y4 = X - P := by
  omega

theorem exps {ea eb fa fb : Nat} (hk : 149 ≤ ea + eb) (ha : ea ≤ fa) (hb : eb ≤ fb) :
    fa + fb = (fa + fb - 149) + 149 ∧ fa + eb = (fa + eb - 149) + 149 ∧
      ea + fb = (ea + fb - 149) + 149 ∧ ea + eb = (ea + eb - 149) + 149 ∧
      fa + eb - 149 ≤ fa + fb - 149 ∧ ea + fb - 149 ≤ fa + fb - 149 := by
  omega

/-- The bounds of one split, in the forms that `scale_le`, `scale_lt` and `rel_le` take. -/
theorem split_nat {a ah al va wa : Nat} (tA : a ≤ ah + al) (tAh : ah ≤ a + al)
    (hah : ah ≤ 2 ^ 12 * va) (hal : al ≤ 2 ^ 11 * wa) (hal2 : 2 * al ≤ va)
    (hal3 : 2 ^ 11 * al ≤ a) (lA : a < wa * 2 ^ 24) (hva : 0 < va) :
    1 * ah ≤ 2 ^ 12 * va ∧ 1 * al ≤ 2 ^ 11 * wa ∧ 2 * al ≤ 1 * va ∧ 1 * a ≤ 2 ^ 24 * wa ∧
      a < 2 ^ 13 * va ∧ a < 2 ^ 24 * wa ∧ 2 ^ 11 * ah ≤ 2049 * a ∧ 2 ^ 11 * al ≤ 1 * a := by
  omega

theorem reshape_lt {x M c d : Nat} (h : x < c * M) (he : c = d * 2 ^ 24) : x < d * M * 2 ^ 24 := by
  rw [he, Nat.mul_right_comm] at h; exact h

theorem bnd_pp {y M c1 c2 : Nat} (h : 1 * 1 * y ≤ c1 * c2 * M) (hc : c1 * c2 ≤ 2 ^ 24) :
    y ≤ M * 2 ^ 24 := by
  simp only [Nat.one_mul] at h
  exact Nat.le_trans h (by rw [Nat.mul_comm M]; exact Nat.mul_le_mul_right _ hc)

/-- `T` stands for `2^276`, `mu` for the largest finite value. -/
theorem bnd_y {x y1 y2 y3 y4 T mu : Nat} (hx : x ≤ T) (hmax : 257 * T ≤ 256 * mu)
    (q0 : y1 ≤ x + y2 + y3 + y4)
    (r2 : 2 ^ 11 * 2 ^ 11 * y2 ≤ 2049 * 1 * x) (r3 : 2 ^ 11 * 2 ^ 11 * y3 ≤ 1 * 2049 * x)
    (r4 : 2 ^ 11 * 2 ^ 11 * y4 ≤ 1 * 1 * x) :
    y1 ≤ mu ∧ y2 ≤ mu ∧ y3 ≤ mu ∧ y4 ≤ mu := by
  omega

theorem bnd_t1 {x r G M1 y2 y3 y4 s mu T : Nat} (hx : x ≤ T) (hmax : 257 * T ≤ 256 * mu)
    (q : s ≤ r + y2 + y3 + y4) (gr : 2 * r ≤ G) (gx : x < G * 2 ^ 24)
    (gm : G = 1 ∨ G * 2 ^ 23 ≤ x) (g1 : G ≤ 2 ^ 2 * M1)
    (r2 : 2 ^ 11 * 2 ^ 11 * y2 ≤ 2049 * 1 * x) (r3 : 2 ^ 11 * 2 ^ 11 * y3 ≤ 1 * 2049 * x)
    (r4 : 2 ^ 11 * 2 ^ 11 * y4 ≤ 1 * 1 * x)
    (t1b : 2 * 1 * y3 ≤ 1 * 2 ^ 12 * M1)
    (t1c : 2 * 2 * y4 ≤ 1 * 1 * M1) :
    s ≤ G * 2 ^ 24 ∧ s ≤ M1 * 2 ^ 24 ∧ s ≤ mu := by
  omega

theorem bnd_t2 {x r G M2 y3 y4 y34 s mu T : Nat} (hx : x ≤ T) (hmax : 257 * T ≤ 256 * mu)
    (q : s ≤ r + y34) (q34 : y34 ≤ y3 + y4) (gr : 2 * r ≤ G) (gx : x < G * 2 ^ 24)
    (gm : G = 1 ∨ G * 2 ^ 23 ≤ x) (g2 : G ≤ 2 ^ 13 * M2)
    (r3 : 2 ^ 11 * 2 ^ 11 * y3 ≤ 1 * 2049 * x) (r4 : 2 ^ 11 * 2 ^ 11 * y4 ≤ 1 * 1 * x)
    (t2 : 2 * 1 * y34 ≤ 1 * 2 ^ 24 * M2) :
    s ≤ G * 2 ^ 24 ∧ s ≤ M2 * 2 ^ 24 ∧ s ≤ mu := by
  omega

theorem bnd_t3 {x r G M2 M3 y4 s mu T : Nat} (hx : x ≤ T) (hmax : 257 * T ≤ 256 * mu)
    (q : s ≤ r + y4) (gr : 2 * r ≤ G) (gx : x < G * 2 ^ 24)
    (gm : G = 1 ∨ G * 2 ^ 23 ≤ x) (g2 : G ≤ 2 ^ 13 * M2) (g3 : G ≤ 2 ^ 13 * M3)
    (r4 : 2 ^ 11 * 2 ^ 11 * y4 ≤ 1 * 1 * x) :
    s ≤ G * 2 ^ 24 ∧ s ≤ M2 * 2 ^ 24 ∧ s ≤ M3 * 2 ^ 24 ∧ s ≤ mu := by
  omega

/-- **Dekker's product on the grid.** With the facts of the two splits (`split_facts`), the
exponent condition, and `|a · b| ≤ 2^276` units, the four partial products and the four
partial sums are grid values, at most the largest finite value in magnitude; the last sum is
`X − rn X`. -/
theorem dekker_grid {A B Ah Al Bh Bl X Y1 Y2 Y3 Y4 : Int} {fa fb : Nat}
    (hA : RepI A) (hB : RepI B) (hk : 149 ≤ E A + E B) (sa : Ah + Al = A) (sb : Bh + Bl = B)
    (hfa : E A ≤ fa) (hfb : E B ≤ fb)
    (hah : Ah.natAbs ≤ 2 ^ 12 * 2 ^ fa) (hal : Al.natAbs ≤ 2 ^ 11 * 2 ^ E A)
    (hal2 : 2 * Al.natAbs ≤ 2 ^ fa) (hal3 : 2 ^ 11 * Al.natAbs ≤ A.natAbs)
    (hbh : Bh.natAbs ≤ 2 ^ 12 * 2 ^ fb) (hbl : Bl.natAbs ≤ 2 ^ 11 * 2 ^ E B)
    (hbl2 : 2 * Bl.natAbs ≤ 2 ^ fb) (hbl3 : 2 ^ 11 * Bl.natAbs ≤ B.natAbs)
    (hX : A * B = X * ((2 ^ 149 : Nat) : Int)) (hXb : X.natAbs ≤ 2 ^ 276)
    (e1 : Ah * Bh = Y1 * ((2 ^ 149 : Nat) : Int)) (d1 : Dvd2 (fa + fb - 149) Y1)
    (e2 : Ah * Bl = Y2 * ((2 ^ 149 : Nat) : Int)) (d2 : Dvd2 (fa + E B - 149) Y2)
    (e3 : Al * Bh = Y3 * ((2 ^ 149 : Nat) : Int)) (d3 : Dvd2 (E A + fb - 149) Y3)
    (e4 : Al * Bl = Y4 * ((2 ^ 149 : Nat) : Int)) (d4 : Dvd2 (E A + E B - 149) Y4) :
    (rn X).natAbs ≤ maxUnits ∧ Y1 + Y2 + Y3 + Y4 = X ∧
      RepI Y1 ∧ Y1.natAbs ≤ maxUnits ∧ RepI Y2 ∧ Y2.natAbs ≤ maxUnits ∧
      RepI Y3 ∧ Y3.natAbs ≤ maxUnits ∧ RepI Y4 ∧ Y4.natAbs ≤ maxUnits ∧
      RepI (Y1 - rn X) ∧ (Y1 - rn X).natAbs ≤ maxUnits ∧
      RepI (Y1 - rn X + Y2) ∧ (Y1 - rn X + Y2).natAbs ≤ maxUnits ∧
      RepI (Y1 - rn X + Y2 + Y3) ∧ (Y1 - rn X + Y2 + Y3).natAbs ≤ maxUnits ∧
      RepI (Y1 - rn X + Y2 + Y3 + Y4) ∧ (Y1 - rn X + Y2 + Y3 + Y4).natAbs ≤ maxUnits := by
  have hmax : 257 * 2 ^ 276 ≤ 256 * maxUnits := by decide
  -- The sum of the partial products is the product.
  have hsum : Y1 + Y2 + Y3 + Y4 = X := by
    have h : A * B = Ah * Bh + Ah * Bl + Al * Bh + Al * Bl := by
      rw [← sa, ← sb, Int.add_mul, Int.mul_add, Int.mul_add]
      exact (Int.add_assoc _ _ _).symm
    rw [e1, e2, e3, e4, hX] at h
    exact sum_units h
  have e34 : Al * B = (Y3 + Y4) * ((2 ^ 149 : Nat) : Int) := by
    rw [← sb, Int.mul_add, e3, e4, Int.add_mul]
  -- Magnitudes, in units, of the factors and the products.
  have nX := natAbs_scaled hX
  have n1 := natAbs_scaled e1
  have n2 := natAbs_scaled e2
  have n3 := natAbs_scaled e3
  have n4 := natAbs_scaled e4
  have n34 := natAbs_scaled e34
  have lA := lt_E A
  have lB := lt_E B
  rw [Nat.pow_add] at lA lB
  obtain ⟨tA, tAh⟩ := split_abs sa
  obtain ⟨tB, tBh⟩ := split_abs sb
  obtain ⟨ah1, al1, al2, a1, a13, a24, ahA, alA⟩ := split_nat tA tAh hah hal hal2 hal3 lA (Nat.two_pow_pos _)
  obtain ⟨bh1, bl1, bl2, b1', b13, b24, bhB, blB⟩ := split_nat tB tBh hbh hbl hbl2 hbl3 lB (Nat.two_pow_pos _)
  obtain ⟨hm1, hm2, hm3, hK, m21, m31⟩ := exps hk hfa hfb
  have pr := prod_err_rep hA hB hk hX
    (by rw [← natAbs_rn]; exact natAbs_rn_le (Nat.le_trans hXb (by decide)))
  have hP := natAbs_rn_le (Nat.le_trans hXb (by decide))
  rw [← sum_shift hsum] at pr
  generalize fa + fb - 149 = m1 at *
  generalize fa + E B - 149 = m2 at *
  generalize E A + fb - 149 = m3 at *
  generalize E A + E B - 149 = K at *
  -- Bounds of the partial products by their spacings, and relative to the product.
  have b1 := scale_le n1 ah1 bh1 hm1
  have b2 := scale_le n2 ah1 bl1 hm2
  have b3 := scale_le n3 al1 bh1 hm3
  have b4 := scale_le n4 al1 bl1 hK
  have r2 := rel_le n2 nX ahA blB
  have r3 := rel_le n3 nX alA bhB
  have r4 := rel_le n4 nX alA blB
  -- Bounds of the remainders by the spacings of the partial sums.
  have t1b := scale_le n3 al2 bh1 hm1
  have t1c := scale_le n4 al2 bl2 hm1
  have t2 := scale_le n34 al2 b1' hm2
  -- The spacing of the product.
  have g1 := pow_E_le (k := 2) (reshape_lt (scale_lt nX a13 b13 hm1) (by decide))
  have g2 := pow_E_le (k := 13) (reshape_lt (scale_lt nX a13 b24 hm2) (by decide))
  have g3 := pow_E_le (k := 13) (reshape_lt (scale_lt nX a24 b13 hm3) (by decide))
  obtain ⟨gr, gx, gm, -⟩ := rn_facts X
  have dP := dvd2_rn X
  obtain ⟨q1, q2, q3, q34, q0⟩ := tri_sums (P := rn X) hsum
  have y1 := bnd_pp b1 (by decide)
  have y2 := bnd_pp b2 (by decide)
  have y3 := bnd_pp b3 (by decide)
  have y4 := bnd_pp b4 (by decide)
  obtain ⟨y1m, y2m, y3m, y4m⟩ := bnd_y hXb hmax q0 r2 r3 r4
  obtain ⟨s1g, s1m, s1u⟩ := bnd_t1 hXb hmax q1 gr gx gm g1 r2 r3 r4 t1b t1c
  obtain ⟨s2g, s2m, s2u⟩ := bnd_t2 hXb hmax q2 q34 gr gx gm g2 r3 r4 t2
  obtain ⟨s3g, s3m2, s3m3, s3u⟩ := bnd_t3 hXb hmax q3 gr gx gm g2 g3 r4
  -- The partial sums are multiples of the smaller spacing, and small enough at it.
  have dt1 : Dvd2 (min (E X) m1) (Y1 - rn X) :=
    (d1.mono (Nat.min_le_right _ _)).sub (dP.mono (Nat.min_le_left _ _))
  have dt2 : Dvd2 (min (E X) m2) (Y1 - rn X + Y2) :=
    ((d1.mono (Nat.le_trans (Nat.min_le_right _ _) m21)).sub (dP.mono (Nat.min_le_left _ _))).add
      (d2.mono (Nat.min_le_right _ _))
  have hm23 : min m2 m3 ≤ m1 := Nat.le_trans (Nat.min_le_left _ _) m21
  have dt3 : Dvd2 (min (E X) (min m2 m3)) (Y1 - rn X + Y2 + Y3) :=
    (((d1.mono (Nat.le_trans (Nat.min_le_right _ _) hm23)).sub (dP.mono (Nat.min_le_left _ _))).add
      (d2.mono (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)))).add
      (d3.mono (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)))
  have rt3 : (Y1 - rn X + Y2 + Y3).natAbs ≤ 2 ^ min m2 m3 * 2 ^ 24 := by
    rcases Nat.le_total m2 m3 with h | h
    · rw [Nat.min_eq_left h]; exact s3m2
    · rw [Nat.min_eq_right h]; exact s3m3
  exact ⟨hP, hsum, repI_of_dvd2_le d1 y1, y1m, repI_of_dvd2_le d2 y2, y2m,
    repI_of_dvd2_le d3 y3, y3m, repI_of_dvd2_le d4 y4, y4m,
    repI_of_min dt1 s1g s1m, s1u, repI_of_min dt2 s2g s2m, s2u,
    repI_of_min dt3 s3g rt3, s3u, pr.1, pr.2⟩

/-! ## Dekker's product on the bits -/

/-- **Dekker's product is exact** on binary32 with round-to-nearest-even, without a fused
multiply-add: for finite `a`, `b` with `4097 · |a| ≤ MAX` and `4097 · |b| ≤ MAX` (no overflow in
the splits), `ulpExp|a| + ulpExp|b| ≥ 149` (in units of `2^-149`; for normal operands with
unbiased exponents `ea`, `eb`, `ea + eb ≥ −103`: no partial product below the smallest
subnormal) and `|a| · |b| ≤ 2^276 · 2^149` units (`|a · b| ≤ 2^127`: no partial product above
the largest finite value), the product `p = a · b` and Dekker's error term `e` are finite and
`a · b = p + e` exactly. -/
theorem dekker_exact {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true)
    (hsa : 4097 * units a ≤ maxUnits) (hsb : 4097 * units b ≤ maxUnits)
    (hk : 149 ≤ ulpExp (units a) + ulpExp (units b)) (hp : units a * units b ≤ 2 ^ 276 * 2 ^ 149) :
    isFinite (mul a b) = true ∧ isFinite (dekkerErr rne a b) = true ∧
      signedUnits a * signedUnits b =
        (signedUnits (mul a b) + signedUnits (dekkerErr rne a b)) * ((2 ^ 149 : Nat) : Int) := by
  obtain ⟨fah, fal, sa, fa, hfa, dah, hah, dal, hal, hal2, hal3⟩ := split_facts ha hsa
  obtain ⟨fbh, fbl, sb, fb, hfb, dbh, hbh, dbl, hbl, hbl2, hbl3⟩ := split_facts hb hsb
  have e : dekkerErr rne a b = add (add (add (sub (mul (splitHi rne a) (splitHi rne b)) (mul a b))
      (mul (splitHi rne a) (sub b (splitHi rne b)))) (mul (sub a (splitHi rne a)) (splitHi rne b)))
      (mul (sub a (splitHi rne a)) (sub b (splitHi rne b))) := by
    simp only [dekkerErr, rne]
  rw [e]
  generalize splitHi rne a = ah at *
  generalize splitHi rne b = bh at *
  generalize sub a ah = al at *
  generalize sub b bh = bl at *
  have hA := finite_rep ha
  have hB := finite_rep hb
  have hk' : 149 ≤ E (signedUnits a) + E (signedUnits b) := by
    unfold E; rw [natAbs_signedUnits, natAbs_signedUnits]; exact hk
  obtain ⟨X, hX, -⟩ := prod_units hk' (dvd2_of_repI hA.1) (dvd2_of_repI hB.1)
  obtain ⟨Y1, e1, d1⟩ := prod_units (Nat.le_trans hk' (Nat.add_le_add hfa hfb)) dah dbh
  obtain ⟨Y2, e2, d2⟩ := prod_units (Nat.le_trans hk' (Nat.add_le_add_right hfa _)) dah dbl
  obtain ⟨Y3, e3, d3⟩ := prod_units (Nat.le_trans hk' (Nat.add_le_add_left hfb _)) dal dbh
  obtain ⟨Y4, e4, d4⟩ := prod_units hk' dal dbl
  have hXb : X.natAbs ≤ 2 ^ 276 := by
    have h := natAbs_scaled hX
    rw [natAbs_signedUnits, natAbs_signedUnits] at h
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_of_eq h) hp) (Nat.two_pow_pos 149)
  obtain ⟨hP, hsum, r1, m1, r2, m2, r3, m3, r4, m4, rt1, mt1, rt2, mt2, rt3, mt3, rt4, mt4⟩ :=
    dekker_grid hA.1 hB.1 hk' sa sb hfa hfb hah hal hal2 hal3 hbh hbl hbl2 hbl3 hX hXb
      e1 d1 e2 d2 e3 d3 e4 d4
  have hpf := mul_finite ha hb X hX hP
  have vp := mul_rn ha hb X hX hpf
  obtain ⟨f1, v1⟩ := mul_exact fah fbh Y1 e1 r1 m1
  obtain ⟨f2, v2⟩ := mul_exact fah fbl Y2 e2 r2 m2
  obtain ⟨f3, v3⟩ := mul_exact fal fbh Y3 e3 r3 m3
  obtain ⟨f4, v4⟩ := mul_exact fal fbl Y4 e4 r4 m4
  obtain ⟨g1, w1⟩ := sub_exact' (Y1 - rn X) f1 hpf (by rw [v1, vp]) rt1 mt1
  obtain ⟨g2, w2⟩ := add_exact' (Y1 - rn X + Y2) g1 f2 (by rw [w1, v2]) rt2 mt2
  obtain ⟨g3, w3⟩ := add_exact' (Y1 - rn X + Y2 + Y3) g2 f3 (by rw [w2, v3]) rt3 mt3
  obtain ⟨g4, w4⟩ := add_exact' (Y1 - rn X + Y2 + Y3 + Y4) g3 f4 (by rw [w3, v4]) rt4 mt4
  refine ⟨hpf, g4, ?_⟩
  rw [w4, vp, hX, sum_shift hsum]
  congr 1
  omega

/-- The IR's value of Dekker's program meets `dekker_exact`. -/
theorem dekkerProgram_exact {a b : BitVec 32} (ha : isFinite a = true) (hb : isFinite b = true)
    (hsa : 4097 * units a ≤ maxUnits) (hsb : 4097 * units b ≤ maxUnits)
    (hk : 149 ≤ ulpExp (units a) + ulpExp (units b)) (hp : units a * units b ≤ 2 ^ 276 * 2 ^ 149) :
    ∃ e, dekkerProgram.eval [.inr a, .inr b] = some e ∧ isFinite e = true ∧
      isFinite (mul a b) = true ∧
      signedUnits a * signedUnits b = (signedUnits (mul a b) + signedUnits e) * ((2 ^ 149 : Nat) : Int) :=
  ⟨_, dekkerProgram_evalWith rne a b, (dekker_exact ha hb hsa hsb hk hp).2.1,
    (dekker_exact ha hb hsa hsb hk hp).1, (dekker_exact ha hb hsa hsb hk hp).2.2⟩

/-! ## Outside the range -/

/-- The split's bound is sharp: `0x797FF000` (`(2^24 − 2^12)·2^92`, just below `2^116`)
meets `4097 · |a| ≤ MAX`, and Dekker's product with `b = 1` is exact; the next value
`0x797FF001` does not, `4097 · a` overflows, the high part is a NaN, and Dekker's error term
is not finite, while the exponent condition and `|a · b| ≤ 2^127` hold. -/
theorem split_overflow_breaks :
    4097 * units 0x797FF000 ≤ maxUnits ∧
      HoldsProd (dekkerErr rne 0x797FF000 0x3F800000) 0x797FF000 0x3F800000 = true ∧
      maxUnits < 4097 * units 0x797FF001 ∧ isFinite (splitHi rne 0x797FF001) = false ∧
      149 ≤ ulpExp (units 0x797FF001) + ulpExp (units 0x3F800000) ∧
      units 0x797FF001 * units 0x3F800000 ≤ 2 ^ 276 * 2 ^ 149 ∧
      isFinite (mul 0x797FF001 0x3F800000) = true ∧
      HoldsProd (dekkerErr rne 0x797FF001 0x3F800000) 0x797FF001 0x3F800000 = false := by
  have h1 : 126 ≤ ulpExp (units 0x3F800000) := le_ulpExp_of_le (by decide +kernel)
  have h2 : 100 ≤ ulpExp (units 0x797FF001) := le_ulpExp_of_le (by decide +kernel)
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by omega,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A partial product above the largest finite value: `a = 0x5F7FF843`, `b = 0xDF7FFB5C`
(both near `±2^64`) meet the split's bound and the exponent condition, and `p = a · b` is
finite, but `|a · b| > 2^127` and `ah · bh` overflows: the error term is not finite. -/
theorem dekker_product_overflow_breaks :
    4097 * units 0x5F7FF843 ≤ maxUnits ∧ 4097 * units 0xDF7FFB5C ≤ maxUnits ∧
      149 ≤ ulpExp (units 0x5F7FF843) + ulpExp (units 0xDF7FFB5C) ∧
      2 ^ 276 * 2 ^ 149 < units 0x5F7FF843 * units 0xDF7FFB5C ∧
      isFinite (mul 0x5F7FF843 0xDF7FFB5C) = true ∧
      isFinite (dekkerErr rne 0x5F7FF843 0xDF7FFB5C) = false := by
  have h1 : 100 ≤ ulpExp (units 0x5F7FF843) := le_ulpExp_of_le (by decide +kernel)
  have h2 : 100 ≤ ulpExp (units 0xDF7FFB5C) := le_ulpExp_of_le (by decide +kernel)
  refine ⟨by decide +kernel, by decide +kernel, by omega, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- Partial products below the smallest subnormal: `a = b = (1 + 2^-23)·2^-70` meet the
split's bound and `|a · b| ≤ 2^127`, but not the exponent condition; `al · bl = 2^-186` and the
product error `2^-186` are below `2^-149`, and the relation fails. -/
theorem dekker_underflow_breaks :
    4097 * units 0x1C800001 ≤ maxUnits ∧
      ulpExp (units 0x1C800001) + ulpExp (units 0x1C800001) < 149 ∧
      units 0x1C800001 * units 0x1C800001 ≤ 2 ^ 276 * 2 ^ 149 ∧
      isFinite (mul 0x1C800001 0x1C800001) = true ∧
      HoldsProd (dekkerErr rne 0x1C800001 0x1C800001) 0x1C800001 0x1C800001 = false := by
  have h : ulpExp (units 0x1C800001) ≤ 56 := ulpExp_le_of_lt (by decide +kernel)
  refine ⟨by decide +kernel, by omega, by decide +kernel, by decide +kernel, by decide +kernel⟩

end TwoSum
