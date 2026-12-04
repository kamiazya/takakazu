import BinaryFormat.Format

/-!
# Rounding, for every format and every rounding direction

Each theorem here is stated for an arbitrary `Format` with at least one significand bit, and
proven once. Magnitudes are natural numbers of units and the exact value is a fraction `p / q`
of units, so the statements are in `ℕ`, with both sides multiplied by `q`:

* the result is a value of the format (`round_canonical`);
* the result is the value rounded with an unbounded exponent (`roundUnits`) unless that value
  is at least `2^(emax + 1)`, which is an overflow (`round_of_not_overflows`,
  `round_of_overflows`; IEEE 754 § 7.4);
* that value is within half of the spacing `2^(ulpExp F p q)` for roundTiesToEven
  (`roundUnits_nearest`), with an even significand when `p / q` is exactly halfway between two
  neighbours (`roundSig_tie_even`, `round_tie_even`), strictly within the spacing in every
  direction (`roundUnits_within`),
  and on the stated side for the directed ones (`roundUnits_towardZero`,
  `roundUnits_towardNegative`, `roundUnits_towardPositive`);
* a value of the format rounds to itself in every direction (`round_exact`), and a result is
  exact only for a value of the format (`round_exact_iff`);
* rounding depends only on the value of the fraction (`round_mul_right`);
* the magnitude of the result does not decrease when the magnitude of the exact value
  increases (`roundUnits_mono`, `round_mono`);
* rounding `-x` in a direction is the negation of rounding `x` in the opposite direction
  (`round_neg`).
-/

namespace BinaryFormat

theorem pow_pred_mul_two (n : Nat) (h : 1 ≤ n) : 2 ^ (n - 1) * 2 = 2 ^ n := by
  rw [← Nat.pow_succ]; congr 1; omega

theorem div_le_div_right' {a b : Nat} (h : a ≤ b) (k : Nat) : a / k ≤ b / k := by
  by_cases hk : k = 0
  · subst hk; simp
  · exact (Nat.le_div_iff_mul_le (by omega)).2 (Nat.le_trans (Nat.div_mul_le_self _ _) h)

namespace Mode

theorem up_zero (mode : Mode) (neg : Bool) (m₀ d : Nat) (hd : 0 < d) :
    mode.up neg m₀ 0 d = false := by
  cases mode <;> simp [up]
  omega

theorem up_pos {mode : Mode} {neg : Bool} {m₀ r d : Nat} (h : mode.up neg m₀ r d = true)
    (hd : 0 < d) : 0 < r := by
  apply Nat.pos_of_ne_zero
  intro h0
  rw [h0, up_zero mode neg m₀ d hd] at h
  exact Bool.noConfusion h

theorem up_mono {mode : Mode} {neg : Bool} {m₀ r₁ r₂ d : Nat} (hr : r₁ ≤ r₂)
    (h : mode.up neg m₀ r₁ d = true) : mode.up neg m₀ r₂ d = true := by
  cases mode <;> simp [up] at h ⊢
  · omega
  · exact ⟨h.1, by omega⟩
  · exact ⟨h.1, by omega⟩

theorem up_mul_right (mode : Mode) (neg : Bool) (m₀ r d a : Nat) (ha : 0 < a) :
    mode.up neg m₀ (r * a) (d * a) = mode.up neg m₀ r d := by
  have h1 : d * a < 2 * (r * a) ↔ d < 2 * r := by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right ha
  have h2 : 2 * (r * a) = d * a ↔ 2 * r = d := by
    rw [← Nat.mul_assoc]; exact Nat.mul_right_cancel_iff ha
  have h3 : r * a = 0 ↔ r = 0 := by
    rw [Nat.mul_eq_zero]; exact ⟨fun h => h.resolve_right (by omega), Or.inl⟩
  have h4 : (r * a != 0) = (r != 0) := by
    rw [Bool.eq_iff_iff]; simp [h3]
  cases mode
  · simp only [up, h1, h2]
  · rfl
  · simp only [up, h4]
  · simp only [up, h4]

end Mode

/-! ## The significand -/

/-- The truncated significand has at most `prec` bits, and exactly `prec` above the smallest
binade. -/
theorem sig_bounds (F : Format) (hprec : 1 ≤ F.prec) (p q : Nat) :
    p / (q * 2 ^ ulpExp F p q) < 2 ^ F.prec ∧
      (0 < ulpExp F p q → 2 ^ (F.prec - 1) ≤ p / (q * 2 ^ ulpExp F p q)) := by
  rw [← Nat.div_div_eq_div_mul]
  unfold ulpExp
  rw [ilog2_eq]
  generalize p / q = t
  by_cases ht : t = 0
  · subst ht
    simp only [Nat.log2_zero, Nat.zero_sub, Nat.pow_zero, Nat.div_one, Nat.lt_irrefl,
      false_implies, and_true]
    exact Nat.pow_pos (by decide)
  · have h1 := Nat.log2_self_le ht
    have h2 := @Nat.lt_log2_self t
    generalize hs : t.log2 - (F.prec - 1) = s
    have hd : 0 < 2 ^ s := Nat.pow_pos (by decide)
    constructor
    · rw [Nat.div_lt_iff_lt_mul hd, ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    · intro hpos
      rw [Nat.le_div_iff_mul_le hd, ← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1

/-- The rounded significand is the truncated one or its successor, at most `2^prec`, and
normalised above the smallest binade. -/
theorem roundSig_bounds (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (neg : Bool)
    (p q : Nat) :
    p / (q * 2 ^ ulpExp F p q) ≤ roundSig F mode neg p q ∧
      roundSig F mode neg p q ≤ p / (q * 2 ^ ulpExp F p q) + 1 ∧
      roundSig F mode neg p q ≤ 2 ^ F.prec ∧
      (0 < ulpExp F p q → 2 ^ (F.prec - 1) ≤ roundSig F mode neg p q) := by
  obtain ⟨h1, h2⟩ := sig_bounds F hprec p q
  unfold roundSig
  simp only []
  split
  · exact ⟨by omega, by omega, by omega, fun h => by have := h2 h; omega⟩
  · exact ⟨by omega, by omega, by omega, h2⟩

/-- The rounded value times `q`, by whether the significand was rounded up: with `d = q * 2^s`
and `p = d * m₀ + r`, it is `d * m₀` or `d * m₀ + d`. -/
theorem roundUnits_split (F : Format) (mode : Mode) (neg : Bool) (p q : Nat) :
    ∃ m₀ r, p = q * 2 ^ ulpExp F p q * m₀ + r ∧ (0 < q → r < q * 2 ^ ulpExp F p q) ∧
      ((mode.up neg m₀ r (q * 2 ^ ulpExp F p q) = true ∧
          roundUnits F mode neg p q * q = q * 2 ^ ulpExp F p q * m₀ + q * 2 ^ ulpExp F p q) ∨
        (mode.up neg m₀ r (q * 2 ^ ulpExp F p q) = false ∧
          roundUnits F mode neg p q * q = q * 2 ^ ulpExp F p q * m₀)) := by
  refine ⟨p / (q * 2 ^ ulpExp F p q), p % (q * 2 ^ ulpExp F p q), (Nat.div_add_mod p _).symm,
    fun hq => Nat.mod_lt _ (Nat.mul_pos hq (Nat.pow_pos (by decide))), ?_⟩
  unfold roundUnits roundSig
  simp only []
  generalize ulpExp F p q = s
  generalize p / (q * 2 ^ s) = m₀
  cases mode.up neg m₀ (p % (q * 2 ^ s)) (q * 2 ^ s)
  · right
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    ac_rfl
  · left
    refine ⟨rfl, ?_⟩
    simp only [if_true]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    congr 1 <;> ac_rfl

/-! ## Error bounds -/

/-- **Half a unit in the last place**: under roundTiesToEven the value rounded with an unbounded
exponent is within half of the spacing `2^(ulpExp F p q)` of `p / q`. -/
theorem roundUnits_nearest (F : Format) (neg : Bool) (p q : Nat) (hq : 0 < q) :
    2 * (roundUnits F .nearestEven neg p q * q) ≤ 2 * p + 2 ^ ulpExp F p q * q ∧
      2 * p ≤ 2 * (roundUnits F .nearestEven neg p q * q) + 2 ^ ulpExp F p q * q := by
  obtain ⟨m₀, r, hp, hr, h⟩ := roundUnits_split F .nearestEven neg p q
  have hr := hr hq
  rw [Nat.mul_comm (2 ^ ulpExp F p q) q]
  generalize q * 2 ^ ulpExp F p q = d at *
  generalize d * m₀ = A at *
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hv] <;> simp [Mode.up] at hu <;> omega

/-- **Ties go to the even significand.** When `p / q` is exactly halfway between two
neighbours at the spacing of its binade (the remainder is half of the divisor
`q * 2^(ulpExp F p q)`), roundTiesToEven gives the neighbour whose significand, a multiple of
that spacing, is even. With `roundUnits_nearest`, which leaves no choice when `p / q` is not
halfway, this determines the rounded value. -/
theorem roundSig_tie_even (F : Format) (neg : Bool) (p q : Nat)
    (h : 2 * (p % (q * 2 ^ ulpExp F p q)) = q * 2 ^ ulpExp F p q) :
    roundSig F .nearestEven neg p q % 2 = 0 := by
  unfold roundSig Mode.up
  simp only [decide_eq_true_eq]
  generalize q * 2 ^ ulpExp F p q = d at *
  split <;> omega

/-- **Ties go to even, in the result.** For a format with at least two significand bits, a
finite result of roundTiesToEven on a tie has an even significand, after the renormalisation
of a significand of `2^prec` too. (An overflowing tie gives an infinity.) -/
theorem round_tie_even (F : Format) (hprec : 2 ≤ F.prec) (neg : Bool) (p q : Nat)
    (h : 2 * (p % (q * 2 ^ ulpExp F p q)) = q * 2 ^ ulpExp F p q) {s : Bool} {m e : Nat}
    (hr : round F .nearestEven neg p q = .fin s m e) : m % 2 = 0 := by
  have hs := roundSig_tie_even F neg p q h
  have hP : 2 ^ (F.prec - 2) * 2 = 2 ^ (F.prec - 1) := by
    rw [← Nat.pow_succ]; congr 1; omega
  unfold round overflow at hr
  simp only [Mode.overflowInf, if_true] at hr
  generalize roundSig F .nearestEven neg p q = r at hs hr
  by_cases hr2 : r = 2 ^ F.prec
  · rw [if_pos hr2, if_pos hr2] at hr
    split at hr
    · exact Val.noConfusion hr
    · injection hr with _ hm _
      omega
  · rw [if_neg hr2, if_neg hr2] at hr
    split at hr
    · exact Val.noConfusion hr
    · injection hr with _ hm _
      omega

/-- **Less than one unit in the last place**, in every rounding direction. -/
theorem roundUnits_within (F : Format) (mode : Mode) (neg : Bool) (p q : Nat) (hq : 0 < q) :
    roundUnits F mode neg p q * q < p + 2 ^ ulpExp F p q * q ∧
      p < roundUnits F mode neg p q * q + 2 ^ ulpExp F p q * q := by
  obtain ⟨m₀, r, hp, hr, h⟩ := roundUnits_split F mode neg p q
  have hr := hr hq
  rw [Nat.mul_comm (2 ^ ulpExp F p q) q]
  generalize q * 2 ^ ulpExp F p q = d at *
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have := Mode.up_pos hu (by omega)
    generalize d * m₀ = A at *
    omega
  · generalize d * m₀ = A at *
    omega

/-- roundTowardZero never increases the magnitude. -/
theorem roundUnits_towardZero (F : Format) (neg : Bool) (p q : Nat) :
    roundUnits F .towardZero neg p q * q ≤ p := by
  obtain ⟨m₀, r, hp, -, h⟩ := roundUnits_split F .towardZero neg p q
  generalize q * 2 ^ ulpExp F p q = d at *
  generalize d * m₀ = A at *
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp [Mode.up] at hu
  · omega

/-- roundTowardNegative: the magnitude of a positive value does not increase, and that of a
negative value does not decrease, so the signed result is at most the exact value. -/
theorem roundUnits_towardNegative (F : Format) (p q : Nat) (hq : 0 < q) :
    roundUnits F .towardNegative false p q * q ≤ p ∧
      p ≤ roundUnits F .towardNegative true p q * q := by
  constructor
  · obtain ⟨m₀, r, hp, -, h⟩ := roundUnits_split F .towardNegative false p q
    generalize q * 2 ^ ulpExp F p q = d at *
    generalize d * m₀ = A at *
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp [Mode.up] at hu
    · omega
  · obtain ⟨m₀, r, hp, hr, h⟩ := roundUnits_split F .towardNegative true p q
    have hr := hr hq
    generalize q * 2 ^ ulpExp F p q = d at *
    generalize d * m₀ = A at *
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · omega
    · simp [Mode.up] at hu
      omega

/-- roundTowardPositive: the signed result is at least the exact value. -/
theorem roundUnits_towardPositive (F : Format) (p q : Nat) (hq : 0 < q) :
    p ≤ roundUnits F .towardPositive false p q * q ∧
      roundUnits F .towardPositive true p q * q ≤ p := by
  constructor
  · obtain ⟨m₀, r, hp, hr, h⟩ := roundUnits_split F .towardPositive false p q
    have hr := hr hq
    generalize q * 2 ^ ulpExp F p q = d at *
    generalize d * m₀ = A at *
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · omega
    · simp [Mode.up] at hu
      omega
  · obtain ⟨m₀, r, hp, -, h⟩ := roundUnits_split F .towardPositive true p q
    generalize q * 2 ^ ulpExp F p q = d at *
    generalize d * m₀ = A at *
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp [Mode.up] at hu
    · omega

/-! ## The result is a value of the format; overflow -/

/-- **The result of rounding is a value of the format.** -/
theorem round_canonical (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (neg : Bool)
    (p q : Nat) : Canonical F (round F mode neg p q) := by
  have hP := pow_pred_mul_two F.prec hprec
  have hP0 : 0 < 2 ^ (F.prec - 1) := Nat.pow_pos (by decide)
  obtain ⟨h1, h2, h3, h4⟩ := roundSig_bounds F hprec mode neg p q
  obtain ⟨h5, -⟩ := sig_bounds F hprec p q
  unfold round overflow
  simp only []
  generalize roundSig F mode neg p q = m at *
  generalize ulpExp F p q = s at *
  generalize p / (q * 2 ^ s) = m₀ at *
  have hov : Canonical F (if mode.overflowInf neg = true then Val.inf neg
      else Val.fin neg (2 ^ F.prec - 1) F.span) := by
    cases mode.overflowInf neg
    · exact ⟨by omega, Nat.le_refl _, Or.inr (by omega)⟩
    · trivial
  by_cases h : m = 2 ^ F.prec
  · rw [if_pos h, if_pos h]
    by_cases hs : F.span < s + 1
    · rw [if_pos hs]; exact hov
    · rw [if_neg hs]; exact ⟨by omega, by omega, Or.inr (Nat.le_refl _)⟩
  · rw [if_neg h, if_neg h]
    by_cases hs : F.span < s
    · rw [if_pos hs]; exact hov
    · rw [if_neg hs]
      refine ⟨by omega, by omega, ?_⟩
      by_cases hs0 : s = 0
      · exact Or.inl hs0
      · exact Or.inr (h4 (by omega))

/-- The value rounded with an unbounded exponent is at least `2^(emax + 1)`, which is
`2^(prec + span)` units: the overflow condition of IEEE 754 § 7.4. -/
def Overflows (F : Format) (mode : Mode) (neg : Bool) (p q : Nat) : Prop :=
  2 ^ (F.prec + F.span) ≤ roundUnits F mode neg p q

theorem span_lt_iff_overflows (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (neg : Bool)
    (p q : Nat) :
    F.span < (if roundSig F mode neg p q = 2 ^ F.prec then ulpExp F p q + 1 else ulpExp F p q) ↔
      Overflows F mode neg p q := by
  obtain ⟨-, -, h3, h4⟩ := roundSig_bounds F hprec mode neg p q
  unfold Overflows roundUnits
  generalize roundSig F mode neg p q = m at *
  generalize ulpExp F p q = s at *
  by_cases h : m = 2 ^ F.prec
  · rw [if_pos h, h, ← Nat.pow_add, Nat.pow_le_pow_iff_right (by decide)]
    omega
  · rw [if_neg h]
    constructor
    · intro hs
      have hm := h4 (by omega)
      calc 2 ^ (F.prec + F.span) ≤ 2 ^ (F.prec - 1 + s) :=
            Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ (F.prec - 1) * 2 ^ s := Nat.pow_add ..
        _ ≤ m * 2 ^ s := Nat.mul_le_mul_right _ hm
    · intro ho
      apply Nat.lt_of_not_le
      intro hs
      have h5 : m * 2 ^ s < 2 ^ F.prec * 2 ^ s :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
      have h6 : 2 ^ F.prec * 2 ^ s ≤ 2 ^ (F.prec + F.span) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- Without overflow, the result is finite, has the sign given, and is the value rounded with
an unbounded exponent. -/
theorem round_of_not_overflows (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (neg : Bool)
    (p q : Nat) (h : ¬ Overflows F mode neg p q) :
    ∃ m e, round F mode neg p q = .fin neg m e ∧ m * 2 ^ e = roundUnits F mode neg p q := by
  unfold round
  simp only []
  rw [if_neg (fun hs => h ((span_lt_iff_overflows F hprec mode neg p q).1 hs))]
  refine ⟨_, _, rfl, ?_⟩
  unfold roundUnits
  split
  · next hm =>
    rw [hm, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm, pow_pred_mul_two _ hprec]
  · rfl

/-- On overflow, the result is the infinity or the largest finite value that the direction
prescribes. -/
theorem round_of_overflows (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (neg : Bool)
    (p q : Nat) (h : Overflows F mode neg p q) :
    round F mode neg p q = overflow F mode neg := by
  unfold round
  simp only []
  rw [if_pos ((span_lt_iff_overflows F hprec mode neg p q).2 h)]

/-! ## Exact representability -/

theorem ulpExp_canonical (F : Format) {m e : Nat} (h1 : m < 2 ^ F.prec)
    (h3 : e = 0 ∨ 2 ^ (F.prec - 1) ≤ m) (q : Nat) (hq : 0 < q) :
    ulpExp F (m * 2 ^ e * q) q = e := by
  unfold ulpExp
  rw [Nat.mul_div_cancel _ hq, ilog2_eq]
  by_cases hm : m = 0
  · subst hm
    have h0 : 0 < 2 ^ (F.prec - 1) := Nat.pow_pos (by decide)
    have he : e = 0 := by omega
    subst he
    simp [Nat.log2_zero]
  · have ht : m * 2 ^ e ≠ 0 :=
      Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
    have hlt : (m * 2 ^ e).log2 < F.prec + e := by
      rw [Nat.log2_lt ht, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
    rcases h3 with he | hge
    · omega
    · have hle : F.prec - 1 + e ≤ (m * 2 ^ e).log2 := by
        rw [Nat.le_log2 ht, Nat.pow_add]
        exact Nat.mul_le_mul_right _ hge
      omega

/-- **A value of the format rounds to itself**, in every direction: the exact value
`m * 2^e` units, given as any fraction with denominator `q`. -/
theorem round_exact (F : Format) (mode : Mode) {s : Bool} {m e : Nat}
    (hc : Canonical F (.fin s m e)) (q : Nat) (hq : 0 < q) :
    round F mode s (m * 2 ^ e * q) q = .fin s m e := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hs := ulpExp_canonical F h1 h3 q hq
  have hd : 0 < q * 2 ^ e := Nat.mul_pos hq (Nat.pow_pos (by decide))
  have hp : m * 2 ^ e * q = m * (q * 2 ^ e) := by ac_rfl
  have hsig : roundSig F mode s (m * 2 ^ e * q) q = m := by
    unfold roundSig
    simp only [hs]
    rw [hp, Nat.mul_div_cancel _ hd, Nat.mul_mod_left, Mode.up_zero mode s m _ hd]
    rfl
  unfold round
  simp only [hs, hsig, if_neg (Nat.ne_of_lt h1)]
  rw [if_neg (by omega)]

/-- **Exact representability**: the result of rounding `p / q` equals `p / q` exactly when
`p / q` is a value of the format. -/
theorem round_exact_iff (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (neg : Bool)
    (p q : Nat) (hq : 0 < q) :
    (∃ m e, round F mode neg p q = .fin neg m e ∧ m * 2 ^ e * q = p) ↔
      ∃ m e, Canonical F (.fin neg m e) ∧ m * 2 ^ e * q = p := by
  constructor
  · rintro ⟨m, e, hr, hp⟩
    exact ⟨m, e, hr ▸ round_canonical F hprec mode neg p q, hp⟩
  · rintro ⟨m, e, hc, hp⟩
    exact ⟨m, e, hp ▸ round_exact F mode hc q hq, hp⟩

/-! ## Rounding depends only on the value -/

theorem ulpExp_mul_right (F : Format) (p q a : Nat) (ha : 0 < a) :
    ulpExp F (p * a) (q * a) = ulpExp F p q := by
  unfold ulpExp; rw [Nat.mul_div_mul_right p q ha]

theorem roundSig_mul_right (F : Format) (mode : Mode) (neg : Bool) (p q a : Nat) (ha : 0 < a) :
    roundSig F mode neg (p * a) (q * a) = roundSig F mode neg p q := by
  unfold roundSig
  rw [ulpExp_mul_right F p q a ha]
  simp only []
  rw [Nat.mul_right_comm q a, Nat.mul_div_mul_right _ _ ha, Nat.mul_mod_mul_right,
    Mode.up_mul_right mode neg _ _ _ a ha]

theorem roundUnits_mul_right (F : Format) (mode : Mode) (neg : Bool) (p q a : Nat)
    (ha : 0 < a) : roundUnits F mode neg (p * a) (q * a) = roundUnits F mode neg p q := by
  unfold roundUnits
  rw [roundSig_mul_right F mode neg p q a ha, ulpExp_mul_right F p q a ha]

/-- The fractions `(p * a) / (q * a)` and `p / q` round alike. -/
theorem round_mul_right (F : Format) (mode : Mode) (neg : Bool) (p q a : Nat) (ha : 0 < a) :
    round F mode neg (p * a) (q * a) = round F mode neg p q := by
  unfold round
  rw [roundSig_mul_right F mode neg p q a ha, ulpExp_mul_right F p q a ha]

/-! ## Monotonicity -/

theorem ulpExp_mono (F : Format) {p₁ p₂ q : Nat} (h : p₁ ≤ p₂) :
    ulpExp F p₁ q ≤ ulpExp F p₂ q := by
  unfold ulpExp
  rw [ilog2_eq, ilog2_eq]
  have hd : p₁ / q ≤ p₂ / q := div_le_div_right' h _
  generalize p₁ / q = t₁ at hd
  generalize p₂ / q = t₂ at hd
  have : t₁.log2 ≤ t₂.log2 := by
    by_cases h1 : t₁ = 0
    · subst h1; simp [Nat.log2_zero]
    · rw [Nat.le_log2 (by omega)]
      exact Nat.le_trans (Nat.log2_self_le h1) hd
  omega

theorem roundUnits_mono_num (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (neg : Bool)
    {p₁ p₂ q : Nat} (hq : 0 < q) (h : p₁ ≤ p₂) :
    roundUnits F mode neg p₁ q ≤ roundUnits F mode neg p₂ q := by
  have hs := ulpExp_mono F (q := q) h
  obtain ⟨a1, a2, a3, -⟩ := roundSig_bounds F hprec mode neg p₁ q
  obtain ⟨b1, b2, -, b4⟩ := roundSig_bounds F hprec mode neg p₂ q
  rcases Nat.lt_or_eq_of_le hs with hlt | heq
  · -- A lower binade: at most its top, which is at most the bottom of the upper binade.
    unfold roundUnits
    have hb := b4 (by omega)
    calc roundSig F mode neg p₁ q * 2 ^ ulpExp F p₁ q
        ≤ 2 ^ F.prec * 2 ^ ulpExp F p₁ q := Nat.mul_le_mul_right _ a3
      _ = 2 ^ (F.prec + ulpExp F p₁ q) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ (F.prec - 1 + ulpExp F p₂ q) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ (F.prec - 1) * 2 ^ ulpExp F p₂ q := Nat.pow_add ..
      _ ≤ roundSig F mode neg p₂ q * 2 ^ ulpExp F p₂ q := Nat.mul_le_mul_right _ hb
  · -- The same binade: the same divisor, and the choice of neighbour is monotone.
    unfold roundUnits
    rw [heq]
    apply Nat.mul_le_mul_right
    rw [heq] at a1 a2
    have hd : 0 < q * 2 ^ ulpExp F p₂ q := Nat.mul_pos hq (Nat.pow_pos (by decide))
    have hdiv : p₁ / (q * 2 ^ ulpExp F p₂ q) ≤ p₂ / (q * 2 ^ ulpExp F p₂ q) :=
      div_le_div_right' h _
    rcases Nat.lt_or_eq_of_le hdiv with hl | he
    · omega
    · have e1 := Nat.div_add_mod p₁ (q * 2 ^ ulpExp F p₂ q)
      have e2 := Nat.div_add_mod p₂ (q * 2 ^ ulpExp F p₂ q)
      rw [he] at e1
      have hr : p₁ % (q * 2 ^ ulpExp F p₂ q) ≤ p₂ % (q * 2 ^ ulpExp F p₂ q) := by omega
      unfold roundSig
      simp only []
      rw [heq, he]
      by_cases hu : mode.up neg (p₂ / (q * 2 ^ ulpExp F p₂ q))
          (p₁ % (q * 2 ^ ulpExp F p₂ q)) (q * 2 ^ ulpExp F p₂ q) = true
      · rw [if_pos hu, if_pos (Mode.up_mono hr hu)]
        exact Nat.le_refl _
      · rw [if_neg hu]
        split <;> omega

/-- **Monotonicity of the rounded value**: if `p₁ / q₁ ≤ p₂ / q₂` then the first rounds, with
an unbounded exponent, to at most what the second rounds to; in every direction, for a fixed
sign. -/
theorem roundUnits_mono (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (neg : Bool)
    {p₁ q₁ p₂ q₂ : Nat} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (h : p₁ * q₂ ≤ p₂ * q₁) :
    roundUnits F mode neg p₁ q₁ ≤ roundUnits F mode neg p₂ q₂ := by
  rw [← roundUnits_mul_right F mode neg p₁ q₁ q₂ hq₂,
    ← roundUnits_mul_right F mode neg p₂ q₂ q₁ hq₁, Nat.mul_comm q₂ q₁]
  exact roundUnits_mono_num F hprec mode neg (Nat.mul_pos hq₁ hq₂) h

/-- The order of magnitudes of two results of the same sign: finite values by their units, and
every value at most an infinity. -/
def Val.magLe : Val → Val → Prop
  | .fin _ m e, .fin _ n f => m * 2 ^ e ≤ n * 2 ^ f
  | .fin .., .inf _ => True
  | .inf _, .inf _ => True
  | _, _ => False

/-- **Monotonicity of rounding**, overflow included: if `p₁ / q₁ ≤ p₂ / q₂` then the magnitude
of the first result is at most that of the second, in every direction, for a fixed sign. -/
theorem round_mono (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (neg : Bool)
    {p₁ q₁ p₂ q₂ : Nat} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (h : p₁ * q₂ ≤ p₂ * q₁) :
    (round F mode neg p₁ q₁).magLe (round F mode neg p₂ q₂) := by
  have hm := roundUnits_mono F hprec mode neg hq₁ hq₂ h
  by_cases h2 : Overflows F mode neg p₂ q₂
  · rw [round_of_overflows F hprec mode neg p₂ q₂ h2]
    by_cases h1 : Overflows F mode neg p₁ q₁
    · rw [round_of_overflows F hprec mode neg p₁ q₁ h1]
      unfold overflow
      split
      · trivial
      · exact Nat.le_refl _
    · have hc := round_canonical F hprec mode neg p₁ q₁
      obtain ⟨m, e, hr, -⟩ := round_of_not_overflows F hprec mode neg p₁ q₁ h1
      rw [hr] at hc ⊢
      obtain ⟨c1, c2, -⟩ := hc
      unfold overflow
      split
      · trivial
      · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) c2)
  · have h1 : ¬ Overflows F mode neg p₁ q₁ := fun h1 => h2 (Nat.le_trans h1 hm)
    obtain ⟨m, e, hr, hv⟩ := round_of_not_overflows F hprec mode neg p₁ q₁ h1
    obtain ⟨n, f, hr', hv'⟩ := round_of_not_overflows F hprec mode neg p₂ q₂ h2
    rw [hr, hr']
    show m * 2 ^ e ≤ n * 2 ^ f
    omega

/-! ## Negation -/

/-- **Negation symmetry**: rounding `-x` in a direction is the negation of rounding `x` in the
opposite direction (roundTowardNegative and roundTowardPositive are exchanged; the other two
are their own opposites). -/
theorem round_neg (F : Format) (mode : Mode) (neg : Bool) (p q : Nat) :
    round F mode (!neg) p q = (round F mode.opp neg p q).neg := by
  have hup : ∀ m r d, mode.up (!neg) m r d = mode.opp.up neg m r d := by
    intros; cases mode <;> cases neg <;> rfl
  have hsig : roundSig F mode (!neg) p q = roundSig F mode.opp neg p q := by
    unfold roundSig
    simp only [hup]
  have hov : mode.overflowInf (!neg) = mode.opp.overflowInf neg := by
    cases mode <;> cases neg <;> rfl
  unfold round overflow
  simp only [hsig, hov]
  generalize (if roundSig F mode.opp neg p q = 2 ^ F.prec then ulpExp F p q + 1
    else ulpExp F p q) = e
  generalize (if roundSig F mode.opp neg p q = 2 ^ F.prec then 2 ^ (F.prec - 1)
    else roundSig F mode.opp neg p q) = m
  by_cases h : F.span < e
  · simp only [if_pos h]; cases mode.opp.overflowInf neg <;> rfl
  · simp only [if_neg h]; rfl

end BinaryFormat
