import ReferenceRealization.Proof.Enclosure

/-!
# Negative control: an enclosure without the remainder bound is not sound

`expEncloseWith noRemainder` is `expEnclose` with the remainder bound of the series replaced by
`0`, as if the truncated Taylor sum were exact. With 4 terms and no squaring, its enclosure of
`e^1` is `[8/3, 8/3]` rounded outward, and `e^1 ≈ 2.718` lies above it: the kernel decides that
its upper end is below the lower end of the sound enclosure with 20 terms
(`noRemainder_bits`, `decide +kernel`), so it misses `e^1` (`noRemainder_not_sound`).
-/

namespace ReferenceRealization

/-- The remainder bound replaced by `0`. -/
def noRemainder : Q → Nat → Q := fun _ _ => Q.zero

/-- `1`. -/
def dOne : D := ⟨1, 0⟩

/-- The upper end of the enclosure without remainder is below the lower end of the sound one. -/
def controlGap : Bool :=
  match expEnclose dOne 0 20 64, expEncloseWith noRemainder dOne 0 4 64 with
  | some (lo, _), some (_, hi) => hi.toQ.lt lo.toQ
  | _, _ => false

theorem noRemainder_bits : controlGap = true := by decide +kernel

theorem Q.lt_val {a b : Q} (ha : a.Pos) (hb : b.Pos) (h : a.lt b = true) : a.val < b.val := by
  have h1 : (0 : ℝ) < a.den := by exact_mod_cast ha
  have h2 : (0 : ℝ) < b.den := by exact_mod_cast hb
  simp only [Q.lt, decide_eq_true_eq] at h
  have h' : (a.num : ℝ) * b.den < b.num * a.den := by exact_mod_cast h
  simp only [Q.val]
  rw [div_lt_div_iff₀ h1 h2]
  exact h'

/-- Without the remainder bound, the enclosure of `e^1` misses `e^1`. -/
theorem noRemainder_not_sound :
    ∃ lo hi, expEncloseWith noRemainder dOne 0 4 64 = some (lo, hi) ∧
      hi.val < Real.exp dOne.val := by
  have hc := noRemainder_bits
  unfold controlGap at hc
  cases h1 : expEnclose dOne 0 20 64 with
  | none => rw [h1] at hc; simp at hc
  | some p1 =>
    cases h2 : expEncloseWith noRemainder dOne 0 4 64 with
    | none => rw [h1, h2] at hc; simp at hc
    | some p2 =>
      obtain ⟨lo1, hi1⟩ := p1
      obtain ⟨lo2, hi2⟩ := p2
      rw [h1, h2] at hc
      have hlt := Q.lt_val (D.toQ_pos _) (D.toQ_pos _) hc
      rw [D.toQ_val, D.toQ_val] at hlt
      exact ⟨lo2, hi2, rfl, lt_of_lt_of_le hlt (expEnclose_sound h1).1⟩

end ReferenceRealization
