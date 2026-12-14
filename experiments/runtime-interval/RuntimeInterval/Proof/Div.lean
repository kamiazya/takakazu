import RuntimeInterval.Proof.Ops

/-!
# Containment for division, with a divisor that may contain zero

`div_sound`: for every interval `X` and `Y` and every real `x ∈ X` and `y ∈ Y` with `y ≠ 0`,
`x / y` is a member of `X.div Y` (`MemD`: of its one interval, or of one of its two). In
particular, when `X.div Y` is `DivResult.empty`, no such pair exists. Division by `0` has no
real value and is not enclosed: the theorem says nothing about `y = 0`.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace RuntimeInterval

open Evidentc Evidentc.Binary32 Binary32Real

/-- The real number `x` is a member of a division result. -/
def MemD (x : ℝ) : DivResult → Prop
  | .empty => False
  | .one i => Mem x i
  | .two i j => Mem x i ∨ Mem x j

theorem memD_hull {x : ℝ} {r : DivResult} (h : MemD x r) : Mem x r.hull := by
  cases r with
  | empty => exact absurd h id
  | one i => exact h
  | two i j => exact mem_whole x

theorem memD_pieces_left {x : ℝ} {i : Ival} (r : Option Ival) (h : Mem x i) :
    MemD x (pieces (some i) r) := by
  cases r <;> simp only [pieces, MemD] <;> first | exact h | exact Or.inl h

theorem memD_pieces_right {x : ℝ} {j : Ival} (l : Option Ival) (h : Mem x j) :
    MemD x (pieces l (some j)) := by
  cases l <;> simp only [pieces, MemD] <;> first | exact h | exact Or.inr h

/-! ## Sign classes -/

theorem cls_pos_of {c : BitVec 32} (h : Pos c) : cls c = .pos := by
  obtain ⟨h1, h2, h3⟩ := h.bits; simp [cls, h1, h2, h3]

theorem cls_neg_of {c : BitVec 32} (h : Neg c) : cls c = .neg := by
  obtain ⟨h1, h2, h3⟩ := h.bits; simp [cls, h1, h2, h3]

theorem cls_bits {c : BitVec 32} :
    (cls c = .pos → isNaN c = false ∧ isZero c = false ∧ signBit c = false) ∧
    (cls c = .neg → isNaN c = false ∧ isZero c = false ∧ signBit c = true) ∧
    (cls c = .zero → isZero c = true) := by
  unfold cls
  cases isNaN c <;> cases isZero c <;> cases signBit c <;> simp

/-- A finite endpoint of class `pos` is positive. -/
theorem pos_of_cls {c : BitVec 32} (h : cls c = .pos) : 0 < toReal c := by
  obtain ⟨-, hz, hs⟩ := cls_bits.1 h
  rw [toReal_of_signBit c hs]
  have : units c ≠ 0 := fun e => by rw [(units_zero_iff c).1 e] at hz; exact absurd hz (by decide)
  have : (0 : ℝ) < units c := by exact_mod_cast Nat.pos_of_ne_zero this
  positivity

/-- A finite endpoint of class `neg` is negative. -/
theorem neg_of_cls {c : BitVec 32} (h : cls c = .neg) : toReal c < 0 := by
  obtain ⟨-, hz, hs⟩ := cls_bits.2.1 h
  rw [toReal_eq, hs]
  have : units c ≠ 0 := fun e => by rw [(units_zero_iff c).1 e] at hz; exact absurd hz (by decide)
  have : (0 : ℝ) < units c := by exact_mod_cast Nat.pos_of_ne_zero this
  simp only [sgn, if_true]
  have : (0 : ℝ) < units c / 2 ^ 149 := by positivity
  linarith

theorem isZero_false_of_ne {c : BitVec 32} (h : toReal c ≠ 0) : isZero c = false := by
  cases hz : isZero c
  · rfl
  · exact absurd (toReal_of_isZero hz) h

/-! ## Division corners -/

/-- The quotient of two finite values, the divisor nonzero, rounded toward `-∞` bounds their
exact quotient from below. -/
theorem divWith_down_loOk {e y : BitVec 32} (hfe : isFinite e = true) (hfy : isFinite y = true)
    (hz : isZero y = false) : LoOk (divWith down e y) (toReal e / toReal y) := by
  have hu : units y ≠ 0 := fun h => by rw [(units_zero_iff y).1 h] at hz; exact absurd hz (by decide)
  simp only [divWith, not_isNaN_of_isFinite hfe, not_isNaN_of_isFinite hfy,
    not_isInf_of_isFinite hfe, not_isInf_of_isFinite hfy, hz, Bool.or_false, Bool.false_eq_true,
    if_false]
  have := down_loOk (signBit e != signBit y) (units e * 2 ^ 149) (units y) (Nat.pos_of_ne_zero hu)
  convert this using 1
  have hu' : (units y : ℝ) ≠ 0 := by exact_mod_cast hu
  rw [toReal_eq e, toReal_eq y]
  cases signBit e <;> cases signBit y <;> simp [sgn, hu'] <;> field_simp
  all_goals ring_nf
  all_goals simp [hu']

/-- An infinite dividend and a finite nonzero divisor of opposite signs give `-∞`. -/
theorem divWith_inf_fin {e y : BitVec 32} (he : e = negInf ∨ e = posInf) (hfy : isFinite y = true)
    (hs : (signBit e != signBit y) = true) : divWith down e y = negInf := by
  have hen : isNaN e = false := by rcases he with rfl | rfl <;> decide
  have hei : isInf e = true := by rcases he with rfl | rfl <;> decide
  simp only [divWith, hen, not_isNaN_of_isFinite hfy, Bool.or_false, Bool.false_eq_true, if_false,
    hei, if_true, not_isInf_of_isFinite hfy, hs]
  rfl

/-- A finite dividend and an infinite divisor give a zero. -/
theorem divWith_fin_inf {e y : BitVec 32} {t : ℝ} (hfe : isFinite e = true)
    (hy : y = negInf ∨ y = posInf) (ht : 0 ≤ t) : LoOk (divWith down e y) t := by
  have hyn : isNaN y = false := by rcases hy with rfl | rfl <;> decide
  have hyi : isInf y = true := by rcases hy with rfl | rfl <;> decide
  simp only [divWith, not_isNaN_of_isFinite hfe, hyn, Bool.or_false, Bool.false_eq_true, if_false,
    not_isInf_of_isFinite hfe, hyi, if_true]
  exact loOk_zero _ ht

/-- `a / b ≤ c / d` for denominators of one sign, from the cross products. -/
theorem div_le_div_same {a b c d : ℝ} (hbd : (0 < b ∧ 0 < d) ∨ (b < 0 ∧ d < 0))
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rcases hbd with ⟨hb, hd⟩ | ⟨hb, hd⟩
  · exact (div_le_div_iff₀ hb hd).2 h
  · rw [← neg_div_neg_eq a b, ← neg_div_neg_eq c d]
    exact (div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith)

/-- **The lower bound of a quotient by a positive divisor** (`c > 0`): the lesser of the corners
`e / c` and `e / d`, for `e` a lower bound of the dividend. -/
theorem loDiv_pos {e c d : BitVec 32} {x y : ℝ} (he : LoOk e x) (hc : LoOk c y) (hd : HiOk d y)
    (hcc : cls c = .pos) : LoOk (loDiv e c d) (x / y) := by
  have hfc : isFinite c = true := by
    rcases hc with rfl | ⟨hf, -⟩
    · exact absurd hcc (by decide)
    · exact hf
  have hcy : toReal c ≤ y := by
    rcases hc with rfl | ⟨-, h⟩
    · exact absurd hcc (by decide)
    · exact h
  have hc0 := pos_of_cls hcc
  have hy : 0 < y := lt_of_lt_of_le hc0 hcy
  have hcz : isZero c = false := isZero_false_of_ne hc0.ne'
  unfold loDiv
  apply loOk_minLo
  rcases he with rfl | ⟨hfe, hex⟩
  · left; left
    exact divWith_inf_fin (Or.inl rfl) hfc (by rw [(cls_bits.1 hcc).2.2]; decide)
  · by_cases h0 : toReal e < 0
    · left
      refine (divWith_down_loOk hfe hfc hcz).mono (div_le_div_same (Or.inl ⟨hc0, hy⟩) ?_)
      nlinarith
    · right
      push_neg at h0
      rcases hd with rfl | ⟨hfd, hyd⟩
      · exact divWith_fin_inf hfe (Or.inr rfl) (div_nonneg (le_trans h0 hex) hy.le)
      · have hd0 : 0 < toReal d := lt_of_lt_of_le hy hyd
        refine (divWith_down_loOk hfe hfd (isZero_false_of_ne hd0.ne')).mono
          (div_le_div_same (Or.inl ⟨hd0, hy⟩) ?_)
        nlinarith

/-- **The lower bound of a quotient by a negative divisor** (`d < 0`): the lesser of the corners
`e / c` and `e / d`, for `e` an upper bound of the dividend. -/
theorem loDiv_neg {e c d : BitVec 32} {x y : ℝ} (he : HiOk e x) (hc : LoOk c y) (hd : HiOk d y)
    (hcd : cls d = .neg) : LoOk (loDiv e c d) (x / y) := by
  have hfd : isFinite d = true := by
    rcases hd with rfl | ⟨hf, -⟩
    · exact absurd hcd (by decide)
    · exact hf
  have hyd : y ≤ toReal d := by
    rcases hd with rfl | ⟨-, h⟩
    · exact absurd hcd (by decide)
    · exact h
  have hd0 := neg_of_cls hcd
  have hy : y < 0 := lt_of_le_of_lt hyd hd0
  have hdz : isZero d = false := isZero_false_of_ne hd0.ne
  unfold loDiv
  apply loOk_minLo
  rcases he with rfl | ⟨hfe, hxe⟩
  · right; left
    exact divWith_inf_fin (Or.inr rfl) hfd (by rw [(cls_bits.2.1 hcd).2.2]; decide)
  · by_cases h0 : 0 < toReal e
    · right
      refine (divWith_down_loOk hfe hfd hdz).mono (div_le_div_same (Or.inr ⟨hd0, hy⟩) ?_)
      nlinarith
    · left
      push_neg at h0
      rcases hc with rfl | ⟨hfc, hcy⟩
      · exact divWith_fin_inf hfe (Or.inl rfl) (div_nonneg_of_nonpos (le_trans hxe h0) hy.le)
      · have hc0 : toReal c < 0 := lt_of_le_of_lt hcy hy
        refine (divWith_down_loOk hfe hfc (isZero_false_of_ne hc0.ne)).mono
          (div_le_div_same (Or.inr ⟨hc0, hy⟩) ?_)
        nlinarith

theorem mem_divPos {a b c d : BitVec 32} {x y : ℝ} (ha : LoOk a x) (hb : HiOk b x)
    (hc : LoOk c y) (hd : HiOk d y) (hcc : cls c = .pos) : Mem (x / y) (divPos a b c d) := by
  refine mem_mk (loDiv_pos ha hc hd hcc) ((hiOk_neg_iff _ _).2 ?_)
  rw [← neg_div]
  exact loDiv_pos ((loOk_neg_iff b (-x)).2 (by rwa [neg_neg])) hc hd hcc

theorem mem_divNeg {a b c d : BitVec 32} {x y : ℝ} (ha : LoOk a x) (hb : HiOk b x)
    (hc : LoOk c y) (hd : HiOk d y) (hcd : cls d = .neg) : Mem (x / y) (divNeg a b c d) := by
  refine mem_mk (loDiv_neg hb hc hd hcd) ((hiOk_neg_iff _ _).2 ?_)
  rw [← neg_div]
  exact loDiv_neg ((hiOk_neg_iff a (-x)).2 (by rwa [neg_neg])) hc hd hcd

/-! ## A divisor that contains zero -/

theorem memD_divAcrossPos {a c d : BitVec 32} {x y : ℝ} (ha : LoOk a x) (hc : LoOk c y)
    (hd : HiOk d y) (hy0 : y ≠ 0) (hca : cls a = .pos) : MemD (x / y) (divAcrossPos a c d) := by
  have hfa : isFinite a = true := by
    rcases ha with rfl | ⟨hf, -⟩
    · exact absurd hca (by decide)
    · exact hf
  have hax : toReal a ≤ x := by
    rcases ha with rfl | ⟨-, h⟩
    · exact absurd hca (by decide)
    · exact h
  have ha0 := pos_of_cls hca
  have hx : 0 < x := lt_of_lt_of_le ha0 hax
  unfold divAcrossPos
  rcases lt_or_gt_of_ne hy0 with hy | hy
  · rw [if_pos (cls_neg_of (lo_neg hc hy))]
    apply memD_pieces_left
    refine mem_mk (Or.inl rfl) ((hiOk_neg_iff _ _).2 ?_)
    have hfna : isFinite (Binary32.neg a) = true := by rw [isFinite_neg]; exact hfa
    rcases hc with rfl | ⟨hfc, hcy⟩
    · exact divWith_fin_inf hfna (Or.inl rfl) (by
        have : x / y < 0 := div_neg_of_pos_of_neg hx hy
        linarith)
    · have hc0 : toReal c < 0 := lt_of_le_of_lt hcy hy
      refine (divWith_down_loOk hfna hfc (isZero_false_of_ne hc0.ne)).mono ?_
      rw [toReal_neg, ← neg_div]
      exact div_le_div_same (Or.inr ⟨hc0, hy⟩) (by nlinarith)
  · rw [if_pos (cls_pos_of (hi_pos hd hy))]
    apply memD_pieces_right
    refine mem_mk ?_ (Or.inl rfl)
    rcases hd with rfl | ⟨hfd, hyd⟩
    · exact divWith_fin_inf hfa (Or.inr rfl) (div_nonneg hx.le hy.le)
    · have hd0 : 0 < toReal d := lt_of_lt_of_le hy hyd
      exact (divWith_down_loOk hfa hfd (isZero_false_of_ne hd0.ne')).mono
        (div_le_div_same (Or.inl ⟨hd0, hy⟩) (by nlinarith))

theorem memD_divAcrossNeg {b c d : BitVec 32} {x y : ℝ} (hb : HiOk b x) (hc : LoOk c y)
    (hd : HiOk d y) (hy0 : y ≠ 0) (hcb : cls b = .neg) : MemD (x / y) (divAcrossNeg b c d) := by
  have hfb : isFinite b = true := by
    rcases hb with rfl | ⟨hf, -⟩
    · exact absurd hcb (by decide)
    · exact hf
  have hxb : x ≤ toReal b := by
    rcases hb with rfl | ⟨-, h⟩
    · exact absurd hcb (by decide)
    · exact h
  have hb0 := neg_of_cls hcb
  have hx : x < 0 := lt_of_le_of_lt hxb hb0
  unfold divAcrossNeg
  rcases lt_or_gt_of_ne hy0 with hy | hy
  · rw [if_pos (cls_neg_of (lo_neg hc hy))]
    apply memD_pieces_right
    refine mem_mk ?_ (Or.inl rfl)
    rcases hc with rfl | ⟨hfc, hcy⟩
    · exact divWith_fin_inf hfb (Or.inl rfl) (div_nonneg_of_nonpos hx.le hy.le)
    · have hc0 : toReal c < 0 := lt_of_le_of_lt hcy hy
      exact (divWith_down_loOk hfb hfc (isZero_false_of_ne hc0.ne)).mono
        (div_le_div_same (Or.inr ⟨hc0, hy⟩) (by nlinarith))
  · rw [if_pos (cls_pos_of (hi_pos hd hy))]
    apply memD_pieces_left
    refine mem_mk (Or.inl rfl) ((hiOk_neg_iff _ _).2 ?_)
    have hfnb : isFinite (Binary32.neg b) = true := by rw [isFinite_neg]; exact hfb
    rcases hd with rfl | ⟨hfd, hyd⟩
    · exact divWith_fin_inf hfnb (Or.inr rfl) (by
        have : x / y < 0 := div_neg_of_neg_of_pos hx hy
        linarith)
    · have hd0 : 0 < toReal d := lt_of_lt_of_le hy hyd
      refine (divWith_down_loOk hfnb hfd (isZero_false_of_ne hd0.ne')).mono ?_
      rw [toReal_neg, ← neg_div]
      exact div_le_div_same (Or.inl ⟨hd0, hy⟩) (by nlinarith)

theorem memD_divAcross {a b c d : BitVec 32} {x y : ℝ} (ha : LoOk a x) (hb : HiOk b x)
    (hc : LoOk c y) (hd : HiOk d y) (hy0 : y ≠ 0) : MemD (x / y) (divAcross a b c d) := by
  unfold divAcross
  rcases hca : cls a <;> rcases hcb : cls b <;> simp only [hca, hcb] <;>
    first
    | exact memD_divAcrossPos ha hc hd hy0 hca
    | exact memD_divAcrossNeg hb hc hd hy0 hcb
    | exact mem_whole _

theorem not_nan_cls {c : BitVec 32} (h : isNaN c = false) : cls c ≠ .nan := by
  unfold cls; rw [h]; simp only [Bool.false_eq_true, if_false]; split <;> try split
  all_goals simp

/-- **Containment for `X / Y`**: for every `x ∈ X` and `y ∈ Y` with `y ≠ 0`, `x / y` is a member
of `X.div Y`. When the divisor contains `0`, the result is the whole line (the dividend
contains `0`), one half-line, or two (`DivResult.two`); it is `DivResult.empty` only when no
such `x` and `y` exist. -/
theorem div_sound {x y : ℝ} {X Y : Ival} (hx : Mem x X) (hy : Mem y Y) (hy0 : y ≠ 0) :
    MemD (x / y) (X.div Y) := by
  obtain ⟨a, b, hX, ha, hb⟩ := norm_range hx
  obtain ⟨c, d, hY, hc, hd⟩ := norm_range hy
  have hcn := not_nan_cls hc.not_nan
  have hdn := not_nan_cls hd.not_nan
  simp only [Ival.div, hX, hY]
  rcases hcc : cls c <;> rcases hcd : cls d <;> simp only [MemD] <;>
    first
    | exact absurd hcc hcn
    | exact absurd hcd hdn
    | exact mem_divPos ha hb hc hd hcc
    | exact mem_divNeg ha hb hc hd hcd
    | exact memD_divAcross ha hb hc hd hy0
    | skip
  -- the divisor [0, 0]: no member other than 0
  have hzc := cls_bits.2.2 hcc
  have hzd := cls_bits.2.2 hcd
  have hcy : 0 ≤ y := by
    rcases hc with e | ⟨-, h⟩
    · rw [e] at hzc; exact absurd hzc (by decide)
    · rwa [toReal_of_isZero hzc] at h
  have hyd : y ≤ 0 := by
    rcases hd with e | ⟨-, h⟩
    · rw [e] at hzd; exact absurd hzd (by decide)
    · rwa [toReal_of_isZero hzd] at h
  exact absurd (le_antisymm hyd hcy) hy0

end RuntimeInterval
