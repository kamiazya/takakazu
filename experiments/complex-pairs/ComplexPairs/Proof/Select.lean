import ComplexPairs.Select
import ComplexPairs.Proof.Error
import Binary32Real.Convert

/-!
# Smith's division with the choice in the IR is `divSmith32`

`divSmithSel` (`ComplexPairs.Select`) chooses `smithD` where `|c| < |d|`, with the comparison
`Evidentc.Binary32.lt` and each magnitude written as `absSel` (`0 − x` if `x < 0`, otherwise
`x`); `divSmith32` (`ComplexPairs.Defs`) chooses `smithC` where `absLe d c`, the comparison of
the magnitude bits. Over `Evidentc.Binary32.rne` the two have the same bits on every input:

* where neither `c` nor `d` is a NaN, `absSel` keeps the magnitude in units (`absSel_units`:
  `0 − x` is exact for a finite `x < 0`, and is `+∞` for `−∞`; `−0` is kept), so the comparison
  of the IR is `!absLe d c` (`selectLt_eq_absLe`). The tie `|c| = |d|` and the zeros of either
  sign choose `smithC` in both.
* where `c` or `d` is a NaN, the two choose different branches, and both branches are the pair
  `(nan, nan)` of the model, the single quiet NaN `0x7FC00000` (`smithC_nan`, `smithD_nan`):
  the ratio is a NaN, and so is every operation that reads it.

`divSmithSel_eq_divSmith32` states the equality, `smithProgram_eq_divSmith32` the same for the
two programs of `ComplexPairs.Select`. They are about the model `rne`: whether the `f32` of a
target is that model is the subject of the claims `rust_f32_is_ieee_binary32` and
`wgsl_f32_is_ieee_binary32`, and WGSL's Finite Math Assumption applies to the `select` of the
WGSL functions as stated in `ComplexPairs.Select`.
-/

set_option exponentiation.threshold 512

namespace ComplexPairs

open Evidentc Evidentc.Ir Evidentc.Binary32 Binary32Real

/-! ## NaN operands -/

theorem isNaN_nan : isNaN nan = true := by decide

theorem isNaN_neg (x : BitVec 32) : isNaN (Binary32.neg x) = isNaN x := by
  simp only [isNaN, expField_neg, fracField_neg]

theorem div_of_isNaN {x y : BitVec 32} (h : isNaN x = true ∨ isNaN y = true) :
    Binary32.div x y = nan := by
  unfold Binary32.div divWith; rcases h with h | h <;> simp [h]

theorem mul_of_isNaN {x y : BitVec 32} (h : isNaN x = true ∨ isNaN y = true) :
    Binary32.mul x y = nan := by
  unfold Binary32.mul mulWith; rcases h with h | h <;> simp [h]

theorem add_of_isNaN {x y : BitVec 32} (h : isNaN x = true ∨ isNaN y = true) :
    Binary32.add x y = nan := by
  unfold Binary32.add addWith; rcases h with h | h <;> simp [h]

/-- The branch for `|d| ≤ |c|` is `(nan, nan)` where `c` or `d` is a NaN. -/
theorem smithC_nan (a b c d : BitVec 32) (h : isNaN c = true ∨ isNaN d = true) :
    smithC rne (a, b) (c, d) = (nan, nan) := by
  have hr : Binary32.div d c = nan := div_of_isNaN h.symm
  have hn : ∀ x : BitVec 32, Binary32.mul x nan = nan := fun x => mul_of_isNaN (.inr isNaN_nan)
  have ha : ∀ x : BitVec 32, Binary32.add x nan = nan := fun x => add_of_isNaN (.inr isNaN_nan)
  have hd : ∀ x : BitVec 32, Binary32.div x nan = nan := fun x => div_of_isNaN (.inr isNaN_nan)
  show (Binary32.div (Binary32.add a (Binary32.mul b (Binary32.div d c)))
      (Binary32.add c (Binary32.mul d (Binary32.div d c))),
    Binary32.div (Binary32.sub b (Binary32.mul a (Binary32.div d c)))
      (Binary32.add c (Binary32.mul d (Binary32.div d c)))) = (nan, nan)
  simp only [hr, hn, ha, hd]

/-- The branch for `|c| < |d|` is `(nan, nan)` where `c` or `d` is a NaN. -/
theorem smithD_nan (a b c d : BitVec 32) (h : isNaN c = true ∨ isNaN d = true) :
    smithD rne (a, b) (c, d) = (nan, nan) := by
  have hr : Binary32.div c d = nan := div_of_isNaN h
  have hn : ∀ x : BitVec 32, Binary32.mul x nan = nan := fun x => mul_of_isNaN (.inr isNaN_nan)
  have ha : ∀ x : BitVec 32, Binary32.add nan x = nan := fun x => add_of_isNaN (.inl isNaN_nan)
  have hd : ∀ x : BitVec 32, Binary32.div x nan = nan := fun x => div_of_isNaN (.inr isNaN_nan)
  show (Binary32.div (Binary32.add (Binary32.mul a (Binary32.div c d)) b)
      (Binary32.add (Binary32.mul c (Binary32.div c d)) d),
    Binary32.div (Binary32.sub (Binary32.mul b (Binary32.div c d)) a)
      (Binary32.add (Binary32.mul c (Binary32.div c d)) d)) = (nan, nan)
  have hl : ∀ x : BitVec 32, Binary32.div nan x = nan := fun x => div_of_isNaN (.inl isNaN_nan)
  simp only [hr, hn, ha, hd, hl]

/-! ## The magnitude written with the comparison -/

/-- Rounding the units of a finite value gives its magnitude bits back. -/
theorem roundMag_units (x : BitVec 32) (hx : isFinite x = true) :
    roundMag (units x) 1 = x.toNat % 2 ^ 31 := by
  obtain ⟨hm, hT⟩ := magnitude_bits x
  have hE : expField x < 255 := by
    have : expField x < 256 := Nat.mod_lt _ (by norm_num)
    simp only [isFinite, bne_iff_ne, ne_eq] at hx
    omega
  rw [hm]
  unfold roundMag units infMag
  simp only [log2_eq, Nat.div_one, one_mul]
  by_cases h0 : expField x = 0
  · rw [if_pos h0, h0]
    have hs : (fracField x).log2 - 23 = 0 := by
      rcases Nat.eq_zero_or_pos (fracField x) with hz | hz
      · rw [hz, Nat.log2_zero]
      · have := (Nat.log2_lt (Nat.pos_iff_ne_zero.1 hz)).2 hT
        omega
    rw [hs]
    simp only [pow_zero, Nat.div_one, Nat.mod_one]
    rw [if_neg (by omega)]
    omega
  · rw [if_neg h0]
    set E := expField x
    set T := fracField x
    have hp : 0 < 2 ^ (E - 1) := Nat.two_pow_pos _
    have hne : (2 ^ 23 + T) * 2 ^ (E - 1) ≠ 0 := by positivity
    have hlo : 2 ^ (23 + (E - 1)) ≤ (2 ^ 23 + T) * 2 ^ (E - 1) := by
      rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hhi : (2 ^ 23 + T) * 2 ^ (E - 1) < 2 ^ (24 + (E - 1)) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp
    have h1 := (Nat.le_log2 hne).2 hlo
    have h2 := (Nat.log2_lt hne).2 hhi
    have hs : ((2 ^ 23 + T) * 2 ^ (E - 1)).log2 - 23 = E - 1 := by omega
    rw [hs, Nat.mul_div_cancel _ hp, Nat.mul_mod_left]
    rw [if_neg (by omega)]
    have : (E - 1) * 2 ^ 23 + (2 ^ 23 + T) = E * 2 ^ 23 + T := by
      have : E = (E - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    rw [this]
    apply Nat.min_eq_left
    clear h1 h2 hs hlo hhi hne hp this hm
    omega

/-- `absSel` keeps the magnitude of a value that is not a NaN: the result is not a NaN, and
its signed units are the units of the operand (`0 − x` for `x < 0`, exact for a finite `x` and
`+∞` for `−∞`; otherwise `x`, which is then `+0`, `−0` or positive). -/
theorem absSel_units (x : BitVec 32) (hx : isNaN x = false) :
    isNaN (absSel rne x) = false ∧ signedUnits (absSel rne x) = units x := by
  have h0 : rne.ofDecimal 0 0 = zero false := by decide
  have hz : signedUnits (zero false) = 0 := by decide
  have hzn : isNaN (zero false) = false := by decide
  have hzi : isInf (zero false) = false := by decide
  have hzs : signBit (zero false) = false := by decide
  unfold absSel
  rw [h0]
  by_cases hl : rne.lt x (zero false) = true
  · rw [if_pos hl]
    have hl' : signedUnits x < 0 := by
      have : Binary32.lt x (zero false) = true := hl
      simp only [Binary32.lt, hx, hz, Bool.not_false, Bool.true_and, hzn, decide_eq_true_eq] at this
      exact this
    have hsb : signBit x = true := by
      cases h : signBit x
      · simp only [signedUnits, h, Bool.false_eq_true, if_false] at hl'; omega
      · rfl
    have hnu : units (Binary32.neg x) = units x := by unfold units; rw [expField_neg, fracField_neg]
    have hns : signBit (Binary32.neg x) = false := by rw [signBit_neg, hsb]; rfl
    have hnn : isNaN (Binary32.neg x) = false := by rw [isNaN_neg, hx]
    have hnsu : signedUnits (Binary32.neg x) = units x := by simp [signedUnits, hns, hnu]
    have e : rne.sub (zero false) x = addWith ofRat (zero false) (Binary32.neg x) := rfl
    have hin : isInf (Binary32.neg x) = isInf x := by simp only [isInf, expField_neg, fracField_neg]
    rw [e]
    by_cases hi : isInf x = true
    · have hni : isInf (Binary32.neg x) = true := by rw [hin, hi]
      have ea : addWith ofRat (zero false) (Binary32.neg x) = Binary32.neg x := by
        simp only [addWith, hzn, hnn, hzi, hni, Bool.or_false, Bool.false_eq_true, if_false,
          if_true]
      rw [ea]
      exact ⟨hnn, hnsu⟩
    · have hni : isInf (Binary32.neg x) = false := by rw [hin]; simpa using hi
      have hf : isFinite x = true := by
        simp only [isInf, isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
          Bool.not_eq_true] at hi hx
        simp only [isFinite, bne_iff_ne, ne_eq]
        intro h; simp_all
      have hu0 : units x ≠ 0 := by
        unfold signedUnits at hl'; rw [hsb] at hl'; simp at hl'; omega
      have hsum : signedUnits (zero false) + signedUnits (Binary32.neg x) = (units x : Int) := by
        rw [hz, hnsu]; simp
      simp only [addWith, hzn, hnn, hzi, hni, Bool.or_false, Bool.false_eq_true, if_false,
        roundSum, hsum]
      rw [if_neg (by omega), ofRat, show decide ((units x : Int) < 0) = false by simp,
        Int.natAbs_natCast, roundMag_units x hf]
      have hb : x.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
      obtain ⟨hu, hs, hE⟩ := signed_units false (x.toNat % 2 ^ 31) hb
      have hux : units (BitVec.ofNat 32 (x.toNat % 2 ^ 31)) = units x := by
        have ht : (BitVec.ofNat 32 (x.toNat % 2 ^ 31)).toNat = x.toNat % 2 ^ 31 := by
          rw [BitVec.toNat_ofNat]; omega
        unfold units expField fracField; rw [ht]
        have := x.isLt
        have e1 : x.toNat % 2 ^ 31 / 2 ^ 23 % 2 ^ 8 = x.toNat / 2 ^ 23 % 2 ^ 8 := by omega
        have e2 : x.toNat % 2 ^ 31 % 2 ^ 23 = x.toNat % 2 ^ 23 := by omega
        rw [e1, e2]
      refine ⟨?_, ?_⟩
      · have hfx : expField x ≠ 255 := by simpa [isFinite] using hf
        simp only [isNaN, hE, Bool.and_eq_false_iff]
        left
        have : x.toNat % 2 ^ 31 / 2 ^ 23 % 2 ^ 8 = expField x := by
          unfold expField; have := x.isLt; omega
        rw [this]; simpa using hfx
      · unfold signedUnits; rw [hs, hu, hux]; rfl
  · rw [if_neg hl]
    refine ⟨hx, ?_⟩
    have hl' : ¬ signedUnits x < 0 := by
      intro hlt
      apply hl
      show Binary32.lt x (zero false) = true
      simp only [Binary32.lt, hx, hz, hzn, Bool.not_false, Bool.true_and, decide_eq_true_eq]
      exact hlt
    cases h : signBit x
    · simp only [signedUnits, h, Bool.false_eq_true, if_false]
    · simp only [signedUnits, h, if_true] at hl' ⊢; omega

/-- Where neither `c` nor `d` is a NaN, the comparison of `divSmithSel` is the negation of the
comparison of `divSmith32`. -/
theorem selectLt_eq_absLe (c d : BitVec 32) (hc : isNaN c = false) (hd : isNaN d = false) :
    rne.lt (absSel rne c) (absSel rne d) = !absLe d c := by
  obtain ⟨hcn, hcu⟩ := absSel_units c hc
  obtain ⟨hdn, hdu⟩ := absSel_units d hd
  rw [absLe_eq_units d c hd hc]
  show Binary32.lt (absSel rne c) (absSel rne d) = _
  simp only [Binary32.lt, hcn, hdn, hcu, hdu, Bool.not_false, Bool.true_and]
  by_cases h : units c < units d
  · rw [decide_eq_true (by exact_mod_cast h), decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false (by exact_mod_cast h), decide_eq_true (by omega)]; rfl

/-! ## The equality -/

/-- **Smith's division with the choice in the IR is `divSmith32`**: over `Evidentc.Binary32.rne`,
`divSmithSel` and `divSmith32` have the same bits on every pair of operands, NaNs, infinities,
both zeros and the tie `|c| = |d|` included. -/
theorem divSmithSel_eq_divSmith32 (z w : BitVec 32 × BitVec 32) :
    divSmithSel rne z w = divSmith32 z w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  unfold divSmithSel divSmith32 divSmith
  by_cases h : isNaN c = true ∨ isNaN d = true
  · simp only [smithC_nan a b c d h, smithD_nan a b c d h, ite_self]
  · have hc : isNaN c = false := by simpa using (not_or.1 h).1
    have hd : isNaN d = false := by simpa using (not_or.1 h).2
    simp only [selectLt_eq_absLe c d hc hd]
    cases absLe d c <;> simp

/-- The programs of `ComplexPairs.Select`, evaluated over `Evidentc.Binary32.rne`, return the
components of `divSmith32` on every argument list. -/
theorem smithProgram_eq_divSmith32 (a b c d : BitVec 32) :
    smithReProgram.evalWith rne [.inr a, .inr b, .inr c, .inr d] =
        some (divSmith32 (a, b) (c, d)).1 ∧
      smithImProgram.evalWith rne [.inr a, .inr b, .inr c, .inr d] =
        some (divSmith32 (a, b) (c, d)).2 := by
  rw [smithReProgram_evalWith, smithImProgram_evalWith, divSmithSel_eq_divSmith32]
  exact ⟨rfl, rfl⟩

end ComplexPairs
