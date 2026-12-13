import RuntimeInterval.Proof.Round

/-!
# Containment for negation, addition, subtraction and multiplication

`Mem x X` says that the real number `x` is a member of the interval `X`. The theorems
`neg_sound`, `add_sound`, `sub_sound` and `mul_sound` prove, for every interval `X` and `Y`
(empty, with infinite endpoints, or with endpoints that make them empty) and every real `x ∈ X`,
`y ∈ Y`, that `-x`, `x + y`, `x - y` and `x · y` are members of the computed interval.

Searched before writing (AGENTS.md): mathlib v4.19.0 has `NonemptyInterval` and `Interval`
(`Mathlib/Algebra/Order/Interval/Basic.lean`) with a multiplication for ordered monoids with
monotone multiplication only, which ℝ is not, and `Set.Icc` with lemmas such as
`Set.Icc_add_Icc_subset`; neither has rounded endpoints or infinite endpoints, and the proof of
the product of signed intervals is by cases here. `EReal` has an order and a multiplication
with `0 · ⊤ = 0`, but the bounds below need only the order, so endpoints stay bit patterns read
by `toReal`.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace RuntimeInterval

open Evidentc Evidentc.Binary32 Binary32Real

/-- The real number `x` is a member of the interval. -/
def Mem (x : ℝ) : Ival → Prop
  | .empty => False
  | .range lo hi => LoOk lo x ∧ HiOk hi x

/-! ## Facts about endpoints -/

theorem isFinite_negInf : isFinite negInf = false := by decide
theorem isFinite_posInf : isFinite posInf = false := by decide

theorem toReal_le_iff (a b : BitVec 32) : toReal a ≤ toReal b ↔ signedUnits a ≤ signedUnits b := by
  unfold toReal
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

theorem LoOk.not_nan {a : BitVec 32} {x : ℝ} (h : LoOk a x) : isNaN a = false := by
  rcases h with rfl | ⟨hf, -⟩
  · decide
  · exact not_isNaN_of_isFinite hf

theorem HiOk.not_nan {b : BitVec 32} {x : ℝ} (h : HiOk b x) : isNaN b = false := by
  rcases h with rfl | ⟨hf, -⟩
  · decide
  · exact not_isNaN_of_isFinite hf

theorem LoOk.ne_posInf {a : BitVec 32} {x : ℝ} (h : LoOk a x) : a ≠ posInf := by
  rcases h with rfl | ⟨hf, -⟩
  · decide
  · intro e; rw [e, isFinite_posInf] at hf; exact Bool.false_ne_true hf

theorem HiOk.ne_negInf {b : BitVec 32} {x : ℝ} (h : HiOk b x) : b ≠ negInf := by
  rcases h with rfl | ⟨hf, -⟩
  · decide
  · intro e; rw [e, isFinite_negInf] at hf; exact Bool.false_ne_true hf

/-- A bit pattern that is neither finite nor a NaN is `-∞` or `+∞`. -/
theorem inf_cases {v : BitVec 32} (hf : isFinite v = false) (hn : isNaN v = false) :
    v = negInf ∨ v = posInf := by
  have hv := v.isLt
  unfold isFinite expField at hf
  unfold isNaN expField fracField at hn
  have h1 : v.toNat / 2 ^ 23 % 2 ^ 8 = 255 := by
    revert hf; generalize v.toNat / 2 ^ 23 % 2 ^ 8 = e; intro hf; simpa using hf
  have hn' : v.toNat % 2 ^ 23 = 0 := by
    rw [h1] at hn; simpa using hn
  rcases Nat.lt_or_ge v.toNat (2 ^ 31) with h | h
  · right; apply BitVec.eq_of_toNat_eq; rw [show posInf.toNat = 0x7F800000 by decide]; omega
  · left; apply BitVec.eq_of_toNat_eq; rw [show negInf.toNat = 0xFF800000 by decide]; omega

theorem leB_of {a b : BitVec 32} {x : ℝ} (ha : LoOk a x) (hb : HiOk b x) : leB a b = true := by
  unfold leB
  rcases ha with rfl | ⟨hfa, hax⟩
  · simp
  rcases hb with rfl | ⟨hfb, hxb⟩
  · simp
  have : signedUnits a ≤ signedUnits b := (toReal_le_iff a b).1 (le_trans hax hxb)
  simp [hfa, hfb, this]

/-- A member of `X` is a member of `X.norm`; in particular `X.norm` is a range. -/
theorem norm_range {x : ℝ} {X : Ival} (h : Mem x X) :
    ∃ a b, X.norm = .range a b ∧ LoOk a x ∧ HiOk b x := by
  cases X with
  | empty => exact absurd h id
  | range a b =>
    obtain ⟨ha, hb⟩ := h
    refine ⟨a, b, ?_, ha, hb⟩
    have h1 := ha.not_nan
    have h2 := hb.not_nan
    have h3 := ha.ne_posInf
    have h4 := hb.ne_negInf
    have h5 := leB_of ha hb
    simp [Ival.norm, h1, h2, h3, h4, h5]

theorem mem_mk {lo hi : BitVec 32} {x : ℝ} (hl : LoOk lo x) (hh : HiOk hi x) : Mem x (mk lo hi) :=
  ⟨(loOk_canon_iff lo x).2 hl, (hiOk_canon_iff hi x).2 hh⟩

theorem mem_whole (x : ℝ) : Mem x (.range negInf posInf) := ⟨Or.inl rfl, Or.inl rfl⟩

/-- **The least of two lower bounds**: if either bounds `t` from below, `minLo` does. -/
theorem loOk_minLo {u v : BitVec 32} {t : ℝ} (h : LoOk u t ∨ LoOk v t) : LoOk (minLo u v) t := by
  unfold minLo
  split
  · exact Or.inl rfl
  rename_i hnan
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnan
  split
  · rename_i hle
    rcases h with h | h
    · exact h
    simp only [leB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hle
    rcases h with rfl | ⟨hfv, hvt⟩
    · rcases hle with (hle | hle) | hle
      · exact Or.inl hle
      · exact absurd hle (by decide)
      · exact absurd hle.1.2 (by rw [isFinite_negInf]; decide)
    · rcases hle with (hle | hle) | ⟨⟨hfu, -⟩, hle⟩
      · exact Or.inl hle
      · rw [hle, isFinite_posInf] at hfv; exact absurd hfv (by decide)
      · exact Or.inr ⟨hfu, le_trans ((toReal_le_iff u v).2 hle) hvt⟩
  · rename_i hle
    rcases h with h | h
    swap
    · exact h
    simp only [leB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, not_or,
      not_and] at hle
    obtain ⟨⟨hu, hv⟩, hfin⟩ := hle
    rcases h with h | ⟨hfu, hut⟩
    · exact absurd h hu
    cases hfv : isFinite v
    · rcases inf_cases hfv hnan.2 with e | e
      · exact Or.inl e
      · exact absurd e hv
    · have hlt : signedUnits v < signedUnits u := by
        have := hfin ⟨hfu, hfv⟩; omega
      refine Or.inr ⟨hfv, le_trans ?_ hut⟩
      exact (toReal_le_iff v u).2 hlt.le

theorem loOk_min4 {u₁ u₂ u₃ u₄ : BitVec 32} {t : ℝ}
    (h : LoOk u₁ t ∨ LoOk u₂ t ∨ LoOk u₃ t ∨ LoOk u₄ t) :
    LoOk (minLo (minLo u₁ u₂) (minLo u₃ u₄)) t := by
  rcases h with h | h | h | h
  · exact loOk_minLo (Or.inl (loOk_minLo (Or.inl h)))
  · exact loOk_minLo (Or.inl (loOk_minLo (Or.inr h)))
  · exact loOk_minLo (Or.inr (loOk_minLo (Or.inl h)))
  · exact loOk_minLo (Or.inr (loOk_minLo (Or.inr h)))

/-! ## Negation -/

/-- **Containment for `-X`.** -/
theorem neg_sound {x : ℝ} {X : Ival} (hx : Mem x X) : Mem (-x) X.neg := by
  cases X with
  | empty => exact absurd hx id
  | range a b =>
    obtain ⟨ha, hb⟩ := hx
    refine mem_mk ((loOk_neg_iff b (-x)).2 ?_) ((hiOk_neg_iff a (-x)).2 ?_)
    · rw [neg_neg]; exact hb
    · rw [neg_neg]; exact ha

/-! ## Addition -/

/-- `±|s|` units with the sign of `s`. -/
theorem sgn_natAbs (s : ℤ) :
    sgn (decide (s < 0)) * ((s.natAbs : ℕ) / ((1 : ℕ) : ℝ) / 2 ^ 149) = (s : ℝ) / 2 ^ 149 := by
  have e : ((s.natAbs : ℕ) : ℝ) = |(s : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e]
  by_cases h : s < 0
  · have h' : (s : ℝ) < 0 := by exact_mod_cast h
    rw [decide_eq_true h, sgn_true, abs_of_neg h']; push_cast; ring
  · have h' : (0 : ℝ) ≤ s := by exact_mod_cast not_lt.1 h
    rw [decide_eq_false h, sgn_false, abs_of_nonneg h']; push_cast; ring

/-- The sum of two finite values rounded toward `-∞` bounds their exact sum from below. -/
theorem addWith_down_loOk {a c : BitVec 32} (hfa : isFinite a = true) (hfc : isFinite c = true) :
    LoOk (addWith down a c) (toReal a + toReal c) := by
  have e : toReal a + toReal c = ((signedUnits a + signedUnits c : ℤ) : ℝ) / 2 ^ 149 := by
    unfold toReal; push_cast; ring
  simp only [addWith, not_isNaN_of_isFinite hfa, not_isNaN_of_isFinite hfc,
    not_isInf_of_isFinite hfa, not_isInf_of_isFinite hfc, Bool.or_false, Bool.false_eq_true,
    if_false, roundSum]
  rw [e]
  split
  · rename_i h0
    rw [h0]; simp only [Int.cast_zero, zero_div]
    exact loOk_zero _ le_rfl
  · have := down_loOk (decide (signedUnits a + signedUnits c < 0))
      (signedUnits a + signedUnits c).natAbs 1 Nat.one_pos
    rwa [sgn_natAbs] at this

theorem loAdd_loOk {a c : BitVec 32} {x y : ℝ} (ha : LoOk a x) (hc : LoOk c y) :
    LoOk (loAdd a c) (x + y) := by
  unfold loAdd
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hfa, hfc⟩ := h
    have hax : toReal a ≤ x := by
      rcases ha with e | ⟨-, h⟩
      · rw [e, isFinite_negInf] at hfa; exact absurd hfa (by decide)
      · exact h
    have hcy : toReal c ≤ y := by
      rcases hc with e | ⟨-, h⟩
      · rw [e, isFinite_negInf] at hfc; exact absurd hfc (by decide)
      · exact h
    exact (addWith_down_loOk hfa hfc).mono (add_le_add hax hcy)
  · exact Or.inl rfl

/-- **Containment for `X + Y`.** -/
theorem add_sound {x y : ℝ} {X Y : Ival} (hx : Mem x X) (hy : Mem y Y) : Mem (x + y) (X.add Y) := by
  obtain ⟨a, b, hX, ha, hb⟩ := norm_range hx
  obtain ⟨c, d, hY, hc, hd⟩ := norm_range hy
  simp only [Ival.add, hX, hY]
  refine mem_mk (loAdd_loOk ha hc) ((hiOk_neg_iff _ _).2 ?_)
  rw [neg_add]
  exact loAdd_loOk ((loOk_neg_iff b (-x)).2 (by rwa [neg_neg]))
    ((loOk_neg_iff d (-y)).2 (by rwa [neg_neg]))

/-- **Containment for `X - Y`.** -/
theorem sub_sound {x y : ℝ} {X Y : Ival} (hx : Mem x X) (hy : Mem y Y) : Mem (x - y) (X.sub Y) := by
  rw [sub_eq_add_neg]
  exact add_sound hx (neg_sound hy)

/-! ## Multiplication -/

/-- A positive endpoint: `+∞`, or finite and positive. -/
def Pos (x : BitVec 32) : Prop := x = posInf ∨ (isFinite x = true ∧ 0 < toReal x)

/-- A negative endpoint: `-∞`, or finite and negative. -/
def Neg (x : BitVec 32) : Prop := x = negInf ∨ (isFinite x = true ∧ toReal x < 0)

theorem Pos.bits {x : BitVec 32} (h : Pos x) :
    isNaN x = false ∧ isZero x = false ∧ signBit x = false := by
  rcases h with rfl | ⟨hf, hp⟩
  · decide
  · refine ⟨not_isNaN_of_isFinite hf, ?_, signBit_of_pos x hp⟩
    cases hz : isZero x
    · rfl
    · rw [toReal_of_isZero hz] at hp; exact absurd hp (lt_irrefl 0)

theorem Neg.bits {x : BitVec 32} (h : Neg x) :
    isNaN x = false ∧ isZero x = false ∧ signBit x = true := by
  rcases h with rfl | ⟨hf, hn⟩
  · decide
  · refine ⟨not_isNaN_of_isFinite hf, ?_, ?_⟩
    · cases hz : isZero x
      · rfl
      · rw [toReal_of_isZero hz] at hn; exact absurd hn (lt_irrefl 0)
    · cases hs : signBit x
      · rw [toReal_of_signBit x hs] at hn
        have : (0 : ℝ) ≤ units x / 2 ^ 149 := by positivity
        exact absurd hn (not_lt.2 this)
      · rfl

theorem isInf_of {x : BitVec 32} (hf : isFinite x = false) (hn : isNaN x = false) :
    isInf x = true := by
  rcases inf_cases hf hn with rfl | rfl <;> decide

theorem not_finite_of_pos_neg {x y : BitVec 32} (h : isFinite x = false ∨ isFinite y = false)
    (hx : isNaN x = false) (hy : isNaN y = false) : (isInf x || isInf y) = true := by
  rcases h with h | h
  · simp [isInf_of h hx]
  · simp [isInf_of h hy]

/-- A corner with a finite operand and an infinite one, or two infinite ones, with opposite
signs and no zero, is `-∞`. -/
theorem cornerLo_inf {x y : BitVec 32} (hxs : isNaN x = false ∧ isZero x = false)
    (hys : isNaN y = false ∧ isZero y = false) (hsgn : (signBit x != signBit y) = true)
    (hinf : isFinite x = false ∨ isFinite y = false) : cornerLo x y = negInf := by
  have hi := not_finite_of_pos_neg hinf hxs.1 hys.1
  simp only [cornerLo, hxs.2, hys.2, Bool.or_false, Bool.false_eq_true, if_false, mulWith,
    hxs.1, hys.1, hi, if_true, hsgn]
  rfl

theorem mulWith_down_loOk {x y : BitVec 32} (hfx : isFinite x = true) (hfy : isFinite y = true) :
    LoOk (mulWith down x y) (toReal x * toReal y) := by
  simp only [mulWith, not_isNaN_of_isFinite hfx, not_isNaN_of_isFinite hfy,
    not_isInf_of_isFinite hfx, not_isInf_of_isFinite hfy, Bool.or_false, Bool.false_eq_true,
    if_false]
  have := down_loOk (signBit x != signBit y) (units x * units y) (2 ^ 149) (by positivity)
  convert this using 1
  rw [toReal_eq x, toReal_eq y]
  cases signBit x <;> cases signBit y <;> simp [sgn] <;> ring

/-- **A corner of two finite endpoints** is bounded by their exact product. -/
theorem cornerLo_fin {x y : BitVec 32} {t : ℝ} (hfx : isFinite x = true) (hfy : isFinite y = true)
    (h : toReal x * toReal y ≤ t) : LoOk (cornerLo x y) t := by
  unfold cornerLo
  split
  · rename_i hz
    apply loOk_zero
    simp only [Bool.or_eq_true] at hz
    rcases hz with hz | hz
    · rw [toReal_of_isZero hz, zero_mul] at h; exact h
    · rw [toReal_of_isZero hz, mul_zero] at h; exact h
  · exact (mulWith_down_loOk hfx hfy).mono h

theorem cornerLo_zero {x y : BitVec 32} {t : ℝ} (h : isZero x = true ∨ isZero y = true)
    (ht : 0 ≤ t) : LoOk (cornerLo x y) t := by
  unfold cornerLo
  rw [if_pos (by rcases h with h | h <;> simp [h])]
  exact loOk_zero _ ht

theorem cornerLo_pos_neg {x y : BitVec 32} {t : ℝ} (hx : Pos x) (hy : Neg y) (ht : 0 ≤ t) :
    LoOk (cornerLo x y) t := by
  obtain ⟨hxn, hxz, hxs⟩ := hx.bits
  obtain ⟨hyn, hyz, hys⟩ := hy.bits
  by_cases hf : isFinite x = true ∧ isFinite y = true
  · have hxp : 0 < toReal x := by
      rcases hx with e | ⟨-, h⟩
      · rw [e, isFinite_posInf] at hf; exact absurd hf.1 (by decide)
      · exact h
    have hyn' : toReal y < 0 := by
      rcases hy with e | ⟨-, h⟩
      · rw [e, isFinite_negInf] at hf; exact absurd hf.2 (by decide)
      · exact h
    exact cornerLo_fin hf.1 hf.2 (le_trans (mul_neg_of_pos_of_neg hxp hyn').le ht)
  · left
    apply cornerLo_inf ⟨hxn, hxz⟩ ⟨hyn, hyz⟩ (by rw [hxs, hys]; rfl)
    cases h1 : isFinite x <;> cases h2 : isFinite y <;> simp_all

theorem cornerLo_neg_pos {x y : BitVec 32} {t : ℝ} (hx : Neg x) (hy : Pos y) (ht : 0 ≤ t) :
    LoOk (cornerLo x y) t := by
  obtain ⟨hxn, hxz, hxs⟩ := hx.bits
  obtain ⟨hyn, hyz, hys⟩ := hy.bits
  by_cases hf : isFinite x = true ∧ isFinite y = true
  · have hxn' : toReal x < 0 := by
      rcases hx with e | ⟨-, h⟩
      · rw [e, isFinite_negInf] at hf; exact absurd hf.1 (by decide)
      · exact h
    have hyp : 0 < toReal y := by
      rcases hy with e | ⟨-, h⟩
      · rw [e, isFinite_posInf] at hf; exact absurd hf.2 (by decide)
      · exact h
    exact cornerLo_fin hf.1 hf.2 (le_trans (mul_neg_of_neg_of_pos hxn' hyp).le ht)
  · left
    apply cornerLo_inf ⟨hxn, hxz⟩ ⟨hyn, hyz⟩ (by rw [hxs, hys]; rfl)
    cases h1 : isFinite x <;> cases h2 : isFinite y <;> simp_all

theorem lo_split {a : BitVec 32} {x : ℝ} (ha : LoOk a x) :
    Neg a ∨ (isFinite a = true ∧ 0 ≤ toReal a ∧ toReal a ≤ x) := by
  rcases ha with h | ⟨hf, h⟩
  · exact Or.inl (Or.inl h)
  · rcases lt_or_ge (toReal a) 0 with h0 | h0
    · exact Or.inl (Or.inr ⟨hf, h0⟩)
    · exact Or.inr ⟨hf, h0, h⟩

theorem hi_split {b : BitVec 32} {x : ℝ} (hb : HiOk b x) :
    Pos b ∨ (isFinite b = true ∧ toReal b ≤ 0 ∧ x ≤ toReal b) := by
  rcases hb with h | ⟨hf, h⟩
  · exact Or.inl (Or.inl h)
  · rcases lt_or_ge 0 (toReal b) with h0 | h0
    · exact Or.inl (Or.inr ⟨hf, h0⟩)
    · exact Or.inr ⟨hf, h0, h⟩

theorem lo_neg {a : BitVec 32} {x : ℝ} (ha : LoOk a x) (hx : x < 0) : Neg a := by
  rcases ha with h | ⟨hf, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hf, lt_of_le_of_lt h hx⟩

theorem hi_pos {b : BitVec 32} {x : ℝ} (hb : HiOk b x) (hx : 0 < x) : Pos b := by
  rcases hb with h | ⟨hf, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hf, lt_of_lt_of_le hx h⟩

/-- **The lower bound of a product**: for `x ∈ [a, b]` and `y ∈ [c, d]`, some corner bounds
`x · y` from below, so the least corner does. -/
theorem loMul_loOk {a b c d : BitVec 32} {x y : ℝ} (ha : LoOk a x) (hb : HiOk b x)
    (hc : LoOk c y) (hd : HiOk d y) : LoOk (loMul a b c d) (x * y) := by
  unfold loMul
  apply loOk_min4
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · -- x ≥ 0, y ≥ 0
    have ht : 0 ≤ x * y := mul_nonneg hx hy
    rcases lo_split ha with hna | ⟨hfa, ha0, hax⟩
    · right; left
      rcases hi_split hd with hpd | ⟨hfd, hd0, hyd⟩
      · exact cornerLo_neg_pos hna hpd ht
      · exact cornerLo_zero (Or.inr (isZero_of_toReal (by linarith))) ht
    · rcases lo_split hc with hnc | ⟨hfc, hc0, hcy⟩
      · right; right; left
        rcases hi_split hb with hpb | ⟨hfb, hb0, hxb⟩
        · exact cornerLo_pos_neg hpb hnc ht
        · exact cornerLo_zero (Or.inl (isZero_of_toReal (by linarith))) ht
      · left
        exact cornerLo_fin hfa hfc (mul_le_mul hax hcy hc0 hx)
  · -- x ≥ 0, y < 0
    right; right; left
    have hnc := lo_neg hc hy
    rcases hb with rfl | ⟨hfb, hxb⟩
    · exact Or.inl (cornerLo_inf ⟨by decide, by decide⟩ ⟨hnc.bits.1, hnc.bits.2.1⟩
        (by rw [hnc.bits.2.2]; decide) (Or.inl isFinite_posInf))
    rcases hc with rfl | ⟨hfc, hcy⟩
    · rcases lt_or_eq_of_le (le_trans hx hxb) with hb0 | hb0
      · have hpb : Pos b := Or.inr ⟨hfb, hb0⟩
        exact Or.inl (cornerLo_inf ⟨hpb.bits.1, hpb.bits.2.1⟩ ⟨by decide, by decide⟩
          (by rw [hpb.bits.2.2]; decide) (Or.inr isFinite_negInf))
      · have hx0 : x = 0 := by linarith
        exact cornerLo_zero (Or.inl (isZero_of_toReal hb0.symm)) (by rw [hx0, zero_mul])
    · apply cornerLo_fin hfb hfc
      have h1 : (toReal b - x) * toReal c ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h2 : 0 ≤ x * (y - toReal c) := mul_nonneg hx (by linarith)
      nlinarith
  · -- x < 0, y ≥ 0
    right; left
    have hna := lo_neg ha hx
    rcases hd with rfl | ⟨hfd, hyd⟩
    · exact Or.inl (cornerLo_inf ⟨hna.bits.1, hna.bits.2.1⟩ ⟨by decide, by decide⟩
        (by rw [hna.bits.2.2]; decide) (Or.inr isFinite_posInf))
    rcases ha with rfl | ⟨hfa, hax⟩
    · rcases lt_or_eq_of_le (le_trans hy hyd) with hd0 | hd0
      · have hpd : Pos d := Or.inr ⟨hfd, hd0⟩
        exact Or.inl (cornerLo_inf ⟨by decide, by decide⟩ ⟨hpd.bits.1, hpd.bits.2.1⟩
          (by rw [hpd.bits.2.2]; decide) (Or.inl isFinite_negInf))
      · have hy0 : y = 0 := by linarith
        exact cornerLo_zero (Or.inr (isZero_of_toReal hd0.symm)) (by rw [hy0, mul_zero])
    · apply cornerLo_fin hfa hfd
      have h1 : (toReal a - x) * toReal d ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have h2 : x * (toReal d - y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.le (by linarith)
      nlinarith
  · -- x < 0, y < 0
    have ht : 0 ≤ x * y := (mul_pos_of_neg_of_neg hx hy).le
    rcases hi_split hb with hpb | ⟨hfb, hb0, hxb⟩
    · right; right; left
      exact cornerLo_pos_neg hpb (lo_neg hc hy) ht
    · rcases hi_split hd with hpd | ⟨hfd, hd0, hyd⟩
      · right; left
        exact cornerLo_neg_pos (lo_neg ha hx) hpd ht
      · right; right; right
        apply cornerLo_fin hfb hfd
        have h1 : 0 ≤ x * (y - toReal d) := mul_nonneg_of_nonpos_of_nonpos hx.le (by linarith)
        have h2 : 0 ≤ (x - toReal b) * toReal d :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) hd0
        nlinarith

/-- **Containment for `X · Y`.** -/
theorem mul_sound {x y : ℝ} {X Y : Ival} (hx : Mem x X) (hy : Mem y Y) : Mem (x * y) (X.mul Y) := by
  obtain ⟨a, b, hX, ha, hb⟩ := norm_range hx
  obtain ⟨c, d, hY, hc, hd⟩ := norm_range hy
  simp only [Ival.mul, hX, hY]
  refine mem_mk (loMul_loOk ha hb hc hd) ((hiOk_neg_iff _ _).2 ?_)
  rw [show -(x * y) = x * -y by ring]
  exact loMul_loOk ha hb ((loOk_neg_iff d (-y)).2 (by rwa [neg_neg]))
    ((hiOk_neg_iff c (-y)).2 (by rwa [neg_neg]))

end RuntimeInterval
