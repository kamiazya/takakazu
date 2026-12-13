/-!
# Rounding an integer to the binary32 grid, with an unbounded exponent

Every finite binary32 value is an integer number of units of `2^-149`, the smallest
subnormal (`Evidentc.Binary32.units`). The sum of two finite values is then an integer, and
`Evidentc.Binary32.add` rounds that integer to nearest, ties to even, with the grid spacing
`2^(ulpExp n)` at `n` units (`ulpExp`): `1` below `2^24` units (the subnormals and the smallest
normal binade share it), and `2^(log₂ n − 23)` above. This file states that rounding on
integers, without the upper end of the binary32 range (`rnNat`, `rn`), and proves what
the error-free transformations need:

* `rn_near`: `rn z` is a nearest grid value to `z` (no value `r` with `Rep r` is closer);
* `two_mul_err`: the error `z − rn z` is at most half a spacing;
* `err_rep`: the error of rounding the sum of two grid values is itself a grid value, and
  at most either operand in magnitude (the basis of TwoSum);
* `fast_rep`: for grid values with `|B| ≤ |A|`, `rn (A + B) − A` is a grid value (the step
  `z = s − a` of Dekker's FastTwoSum is exact);
* `small_rep`: a sum no larger than either operand is a grid value (Sterbenz's lemma in the
  form that the proofs use).

`Rep n` (a multiple of its own spacing) is the binary32 grid with an unbounded exponent: the
binary32 values are the `Rep` integers up to `Evidentc.Binary32.maxUnits`. The gradual
underflow of IEEE 754 is part of this grid (the spacing is `1` unit at the bottom); a format
that flushes subnormal results to zero is not (see `TwoSum.Controls`).

Searched before writing (AGENTS.md): Lean core v4.19.0 and Batteries have the `Nat.log2`
lemmas used here (`Nat.le_log2`, `Nat.log2_lt`, `Nat.log2_self_le`, `Nat.lt_log2_self`) and
no rounding to a grid; mathlib v4.19.0 has no floating point grid or error-free transformation
(`Mathlib/Data/FP/Basic.lean` has unsafe operations only). Flocq (Coq) proves these results for
its generic formats (`Plus_error.plus_error`, the error of a sum is representable; Sterbenz
`Sterbenz.sterbenz`; `Fast2Sum` and `TwoSum` in its `Pff` compatibility layer); this file proves
the instances needed for the binary32 model of the shared library on integers, in Lean core only.

This module depends on Lean core only.
-/

namespace TwoSum

/-! ## The grid on natural numbers -/

/-- The exponent of the spacing of binary32 values at `n` units of `2^-149`: `0` below `2^24`
units, `log₂ n − 23` above. -/
def ulpExp (n : Nat) : Nat := n.log2 - 23

/-- `n` lies on the binary32 grid with an unbounded exponent: it is a multiple of the
spacing at `n`. -/
def Rep (n : Nat) : Prop := 2 ^ ulpExp n ∣ n

/-- The quotient `rnNat n / 2 ^ ulpExp n`: `n / 2 ^ ulpExp n` rounded to nearest, ties to
even. These are the digits `m` of `Evidentc.Binary32.roundMag n 1`. -/
def rnQuot (n : Nat) : Nat :=
  let d := 2 ^ ulpExp n
  if d < 2 * (n % d) ∨ (2 * (n % d) = d ∧ n / d % 2 = 1) then n / d + 1 else n / d

/-- `n` rounded to the nearest multiple of its spacing `2 ^ ulpExp n`, ties to an even
multiple: binary32 rounding to nearest, ties to even, with an unbounded exponent. -/
def rnNat (n : Nat) : Nat := rnQuot n * 2 ^ ulpExp n

theorem ulpExp_zero : ulpExp 0 = 0 := by unfold ulpExp; rw [Nat.log2_zero]

theorem rnNat_zero : rnNat 0 = 0 := by unfold rnNat rnQuot; rw [ulpExp_zero]; decide

theorem lt_pow_ulpExp (n : Nat) : n < 2 ^ (ulpExp n + 24) :=
  Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by unfold ulpExp; omega))

theorem pow_ulpExp_le {n : Nat} (h : 0 < ulpExp n) : 2 ^ (ulpExp n + 23) ≤ n := by
  have hn : n ≠ 0 := by rintro rfl; simp [ulpExp_zero] at h
  have e : ulpExp n + 23 = n.log2 := by unfold ulpExp at *; omega
  rw [e]
  exact Nat.log2_self_le hn

theorem ulpExp_le_of_lt {n k : Nat} (h : n < 2 ^ (k + 24)) : ulpExp n ≤ k := by
  by_cases hn : n = 0
  · subst hn; simp [ulpExp_zero]
  · have := (Nat.log2_lt hn).2 h
    unfold ulpExp; omega

theorem le_ulpExp_of_le {n k : Nat} (h : 2 ^ (k + 23) ≤ n) : k ≤ ulpExp n := by
  have hn : n ≠ 0 := by have := Nat.two_pow_pos (k + 23); omega
  have := (Nat.le_log2 hn).2 h
  unfold ulpExp; omega

theorem ulpExp_mono {m n : Nat} (h : m ≤ n) : ulpExp m ≤ ulpExp n := by
  by_cases hm : m = 0
  · subst hm; simp [ulpExp_zero]
  · have : m.log2 ≤ n.log2 := (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le hm) h)
    unfold ulpExp; omega

theorem rep_of_dvd {n k : Nat} (hd : 2 ^ k ∣ n) (hl : n < 2 ^ (k + 24)) : Rep n :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 (ulpExp_le_of_lt hl)) hd

theorem rep_of_lt {n : Nat} (h : n < 2 ^ 24) : Rep n :=
  rep_of_dvd (k := 0) (Nat.one_dvd n) (by simpa using h)

theorem rep_zero : Rep 0 := rep_of_lt (by decide)

/-- The quotient and remainder of `n` by its spacing, and the two ways it rounds: down,
when the remainder is at most half a spacing, or up, when it is at least half. -/
theorem rnNat_spec (n : Nat) :
    ∃ q r, n = q * 2 ^ ulpExp n + r ∧ r < 2 ^ ulpExp n ∧ q = n / 2 ^ ulpExp n ∧
      ((rnNat n = q * 2 ^ ulpExp n ∧ 2 * r ≤ 2 ^ ulpExp n) ∨
       (rnNat n = q * 2 ^ ulpExp n + 2 ^ ulpExp n ∧ 2 ^ ulpExp n ≤ 2 * r)) := by
  have hd : 0 < 2 ^ ulpExp n := Nat.two_pow_pos _
  refine ⟨n / 2 ^ ulpExp n, n % 2 ^ ulpExp n, ?_, Nat.mod_lt _ hd, rfl, ?_⟩
  · have := Nat.div_add_mod n (2 ^ ulpExp n)
    rw [Nat.mul_comm] at this
    omega
  · unfold rnNat rnQuot
    dsimp only
    split
    · right; refine ⟨Nat.succ_mul _ _, ?_⟩; omega
    · left; refine ⟨rfl, ?_⟩; omega

/-- The rounding error is at most half a spacing. -/
theorem two_mul_errNat (n : Nat) : 2 * ((n : Int) - rnNat n).natAbs ≤ 2 ^ ulpExp n := by
  obtain ⟨q, r, hn, hr, -, h⟩ := rnNat_spec n
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega

theorem rnNat_of_ulpExp_zero {n : Nat} (h : ulpExp n = 0) : rnNat n = n := by
  have := two_mul_errNat n
  rw [h] at this
  omega

theorem dvd_rnNat (n : Nat) : 2 ^ ulpExp n ∣ rnNat n := Nat.dvd_mul_left _ _

/-- A grid value below `2^(s + 23)` is at least `2^(s − 1)` below it (for `s ≥ 1`): the
spacing just below `2^(s + 23)` is `2^(s − 1)`. -/
theorem rep_gap {r s : Nat} (hr : Rep r) (hs : 0 < s) (hlt : r < 2 ^ (s + 23)) :
    r + 2 ^ (s - 1) ≤ 2 ^ (s + 23) := by
  have hP : 2 ^ (s + 23) = 2 ^ 24 * 2 ^ (s - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  by_cases ht : s - 1 ≤ ulpExp r
  · obtain ⟨c, hc⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 ht) hr
    rw [hP] at hlt ⊢
    subst hc
    have h1 : c < 2 ^ 24 := by
      rw [Nat.mul_comm] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    have h2 : (c + 1) * 2 ^ (s - 1) ≤ 2 ^ 24 * 2 ^ (s - 1) := Nat.mul_le_mul_right _ h1
    rw [Nat.succ_mul] at h2
    rw [Nat.mul_comm]
    exact h2
  · have h1 := lt_pow_ulpExp r
    have h2 : 2 ^ (ulpExp r + 24) ≤ 2 ^ (s + 22) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (s - 1) ≤ 2 ^ (s + 22) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (s + 23) = 2 * 2 ^ (s + 22) := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- **Nearest**: no grid value is closer to `n` than `rnNat n`. -/
theorem rnNat_near (n r : Nat) (hr : Rep r) :
    ((n : Int) - rnNat n).natAbs ≤ ((n : Int) - r).natAbs := by
  by_cases hs : ulpExp n = 0
  · rw [rnNat_of_ulpExp_zero hs]; omega
  have hs' : 0 < ulpExp n := Nat.pos_of_ne_zero hs
  by_cases hbig : 2 ^ (ulpExp n + 23) ≤ r
  · -- `r` is a multiple of the spacing at `n`.
    obtain ⟨j, hj⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (le_ulpExp_of_le hbig)) hr
    obtain ⟨q, rm, hn, hrm, -, h⟩ := rnNat_spec n
    rw [hj, Nat.mul_comm]
    rcases Nat.lt_or_ge q j with hqj | hqj
    · have := Nat.mul_le_mul_right (2 ^ ulpExp n) (show q + 1 ≤ j by omega)
      rw [Nat.succ_mul] at this
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega
    · have := Nat.mul_le_mul_right (2 ^ ulpExp n) hqj
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega
  · have hg := rep_gap hr hs' (by omega)
    have hn := pow_ulpExp_le hs'
    have he := two_mul_errNat n
    have hp : 2 ^ ulpExp n = 2 * 2 ^ (ulpExp n - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    omega

/-! ## The grid on integers -/

/-- The exponent of the spacing at `z`. -/
def E (z : Int) : Nat := ulpExp z.natAbs

/-- `z` lies on the grid (with either sign). -/
def RepI (z : Int) : Prop := Rep z.natAbs

/-- `z` rounded to nearest, ties to even, with an unbounded exponent; the sign is kept. -/
def rn (z : Int) : Int := if z < 0 then -((rnNat z.natAbs : Nat) : Int) else (rnNat z.natAbs : Int)

theorem natAbs_rn (z : Int) : (rn z).natAbs = rnNat z.natAbs := by
  unfold rn; split <;> simp

theorem rn_zero : rn 0 = 0 := by unfold rn; simp [rnNat_zero]

theorem rn_neg (z : Int) : rn (-z) = -rn z := by
  unfold rn
  rw [Int.natAbs_neg]
  by_cases h : z < 0
  · rw [if_neg (by omega), if_pos h, Int.neg_neg]
  · by_cases h0 : z = 0
    · subst h0; simp [rnNat_zero]
    · rw [if_pos (by omega), if_neg h]

theorem repI_neg {z : Int} : RepI (-z) ↔ RepI z := by
  unfold RepI; rw [Int.natAbs_neg]

theorem repI_zero : RepI 0 := rep_zero

/-- The error `z − rn z` has the magnitude of the error of rounding `|z|`. -/
theorem natAbs_sub_rn (z : Int) :
    (z - rn z).natAbs = ((z.natAbs : Int) - rnNat z.natAbs).natAbs := by
  unfold rn; split <;> omega

/-- **Nearest**: no grid value is closer to `z` than `rn z`. -/
theorem rn_near (z r : Int) (hr : RepI r) : (z - rn z).natAbs ≤ (z - r).natAbs := by
  rw [natAbs_sub_rn]
  have := rnNat_near z.natAbs r.natAbs hr
  omega

theorem two_mul_err (z : Int) : 2 * (z - rn z).natAbs ≤ 2 ^ E z := by
  rw [natAbs_sub_rn]; exact two_mul_errNat _

theorem rn_of_rep {z : Int} (h : RepI z) : rn z = z := by
  have := rn_near z z h
  omega

theorem lt_E (z : Int) : z.natAbs < 2 ^ (E z + 24) := lt_pow_ulpExp _

theorem E_mono {x y : Int} (h : x.natAbs ≤ y.natAbs) : E x ≤ E y := ulpExp_mono h

/-- `2^k` divides `z`, as integers. -/
def Dvd2 (k : Nat) (z : Int) : Prop := ((2 ^ k : Nat) : Int) ∣ z

theorem dvd2_iff {k : Nat} {z : Int} : Dvd2 k z ↔ 2 ^ k ∣ z.natAbs := by
  unfold Dvd2
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

theorem Dvd2.mono {j k : Nat} {z : Int} (h : j ≤ k) (hd : Dvd2 k z) : Dvd2 j z :=
  dvd2_iff.2 (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (dvd2_iff.1 hd))

theorem Dvd2.add {k : Nat} {x y : Int} (hx : Dvd2 k x) (hy : Dvd2 k y) : Dvd2 k (x + y) :=
  Int.dvd_add hx hy

theorem Dvd2.sub {k : Nat} {x y : Int} (hx : Dvd2 k x) (hy : Dvd2 k y) : Dvd2 k (x - y) :=
  Int.dvd_sub hx hy

theorem dvd2_rn (z : Int) : Dvd2 (E z) (rn z) := by
  rw [dvd2_iff, natAbs_rn]; exact dvd_rnNat _

theorem dvd2_of_repI {z : Int} (h : RepI z) : Dvd2 (E z) z := dvd2_iff.2 h

theorem repI_of_dvd2 {z : Int} {k : Nat} (hd : Dvd2 k z) (hl : z.natAbs < 2 ^ (k + 24)) :
    RepI z :=
  rep_of_dvd (dvd2_iff.1 hd) hl

/-- A value with `Dvd2 k` and below `2^(k + 24)` in magnitude, in the form used below: from a
bound by an operand on the grid with `E ≥ k`... stated directly for two bounds. -/
theorem repI_of_dvd2_min {z A B : Int} (hd : Dvd2 (min (E A) (E B)) z)
    (hA : z.natAbs ≤ A.natAbs) (hB : z.natAbs ≤ B.natAbs) : RepI z := by
  apply repI_of_dvd2 hd
  have h1 := lt_E A
  have h2 := lt_E B
  rcases Nat.le_total (E A) (E B) with h | h
  · rw [Nat.min_eq_left h]; omega
  · rw [Nat.min_eq_right h]; omega

/-! ## Error-free transformations on the grid -/

/-- **Sterbenz's lemma**, in the form used here: a sum of two grid values that is no larger
in magnitude than either of them is a grid value. -/
theorem small_rep {A B : Int} (hA : RepI A) (hB : RepI B)
    (h1 : (A + B).natAbs ≤ A.natAbs) (h2 : (A + B).natAbs ≤ B.natAbs) : RepI (A + B) :=
  repI_of_dvd2_min ((dvd2_of_repI hA).mono (Nat.min_le_left _ _) |>.add
    ((dvd2_of_repI hB).mono (Nat.min_le_right _ _))) h1 h2

/-- **The error of a rounded sum is a grid value**, no larger in magnitude than either
operand. -/
theorem err_rep {A B : Int} (hA : RepI A) (hB : RepI B) :
    RepI (A + B - rn (A + B)) ∧ (A + B - rn (A + B)).natAbs ≤ A.natAbs ∧
      (A + B - rn (A + B)).natAbs ≤ B.natAbs := by
  have hbA : (A + B - rn (A + B)).natAbs ≤ A.natAbs := by
    have := rn_near (A + B) B hB; rw [show A + B - B = A by omega] at this; exact this
  have hbB : (A + B - rn (A + B)).natAbs ≤ B.natAbs := by
    have := rn_near (A + B) A hA; rw [show A + B - A = B by omega] at this; exact this
  refine ⟨?_, hbA, hbB⟩
  have hdS : Dvd2 (min (E A) (E B)) (A + B) :=
    ((dvd2_of_repI hA).mono (Nat.min_le_left _ _)).add ((dvd2_of_repI hB).mono (Nat.min_le_right _ _))
  by_cases h : E (A + B) ≤ min (E A) (E B)
  · have hS : RepI (A + B) := repI_of_dvd2 (hdS.mono h) (lt_E _)
    rw [rn_of_rep hS, show A + B - (A + B) = 0 by omega]
    exact repI_zero
  · exact repI_of_dvd2_min (hdS.sub ((dvd2_rn _).mono (by omega))) hbA hbB

/-- `2 A` is a grid value when `A` is. -/
theorem repI_two_mul {A : Int} (hA : RepI A) : RepI (2 * A) := by
  apply repI_of_dvd2 (k := E A + 1)
  · have h := dvd2_of_repI hA
    unfold Dvd2 at *
    have e : ((2 ^ (E A + 1) : Nat) : Int) = 2 * ((2 ^ E A : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
    rw [e]
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [Int.mul_assoc, ← hc]⟩
  · have := lt_E A
    have e : 2 ^ (E A + 1 + 24) = 2 * 2 ^ (E A + 24) := by
      rw [show E A + 1 + 24 = (E A + 24) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega

/-- FastTwoSum's middle step for `A ≥ 0`. -/
theorem fast_rep_nonneg {A B : Int} (hA : RepI A) (hB : RepI B) (hBA : B.natAbs ≤ A.natAbs)
    (h0 : 0 ≤ A) : RepI (rn (A + B) - A) ∧ (rn (A + B) - A).natAbs ≤ A.natAbs := by
  by_cases hb : 0 ≤ B
  · -- Same signs: `A ≤ rn (A + B) ≤ 2 A`.
    have hlo := rn_near (A + B) A hA
    have hhi := rn_near (A + B) (2 * A) (repI_two_mul hA)
    have hb1 : A ≤ rn (A + B) := by omega
    have hb2 : rn (A + B) ≤ 2 * A := by omega
    refine ⟨?_, by omega⟩
    have hE : E A ≤ E (A + B) := E_mono (by omega)
    apply repI_of_dvd2 (k := E A) (((dvd2_rn _).mono hE).sub (dvd2_of_repI hA))
    have := lt_E A
    omega
  · -- Different signs: `0 ≤ rn (A + B) ≤ A`.
    have hlo := rn_near (A + B) 0 repI_zero
    have hhi := rn_near (A + B) A hA
    have hb1 : 0 ≤ rn (A + B) := by omega
    have hb2 : rn (A + B) ≤ A := by omega
    refine ⟨?_, by omega⟩
    have hEB : E B ≤ E A := E_mono hBA
    by_cases h : E (A + B) ≤ E B
    · have hS : RepI (A + B) := by
        apply repI_of_dvd2 (k := E (A + B)) _ (lt_E _)
        exact (((dvd2_of_repI hA).mono (Nat.le_trans h hEB)).add ((dvd2_of_repI hB).mono h))
      rw [rn_of_rep hS, show A + B - A = B by omega]
      exact hB
    · have hES : E (A + B) ≤ E A := E_mono (by omega)
      apply repI_of_dvd2 (k := E (A + B)) ((dvd2_rn _).sub ((dvd2_of_repI hA).mono hES))
      have h1 := lt_E B
      have h2 : 2 ^ (E B + 24) ≤ 2 ^ (E (A + B) + 23) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 := two_mul_err (A + B)
      have h4 : 2 ^ E (A + B) ≤ 2 ^ (E (A + B) + 23) := Nat.pow_le_pow_right (by decide) (by omega)
      have h5 : 2 ^ (E (A + B) + 24) = 2 * 2 ^ (E (A + B) + 23) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- **FastTwoSum's middle step is exact**: for grid values with `|B| ≤ |A|`,
`rn (A + B) − A` is a grid value, no larger in magnitude than `A`. -/
theorem fast_rep {A B : Int} (hA : RepI A) (hB : RepI B) (hBA : B.natAbs ≤ A.natAbs) :
    RepI (rn (A + B) - A) ∧ (rn (A + B) - A).natAbs ≤ A.natAbs := by
  by_cases h : 0 ≤ A
  · exact fast_rep_nonneg hA hB hBA h
  · have := fast_rep_nonneg (repI_neg.2 hA) (repI_neg.2 hB) (by simpa using hBA) (by omega)
    rw [show -A + -B = -(A + B) by omega, rn_neg, show -rn (A + B) - -A = -(rn (A + B) - A) by omega,
      repI_neg, Int.natAbs_neg, Int.natAbs_neg] at this
    exact this

end TwoSum
