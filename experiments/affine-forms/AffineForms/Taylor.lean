import AffineForms.Interval

/-!
# A first-order Taylor model in one variable (a separate extension, minimal)

A Taylor model is a polynomial in the input variables together with an interval that
contains the rest. `TM1` is the smallest case: `a0 + a1 · t + r` with one variable
`t ∈ [-1, 1]` and `r` in an interval `rem`, which need not be symmetric about `0`.

What is here: the definition, the sum (`TM1.add_sound`), the range (`TM1.range_sound`), the
embedding of an affine form, with symbol 0 as the variable and the other symbols in the
remainder (`TM1.ofForm_sound`), and one model written by hand: `25 + [-1, 0]` for
`x · (10 - x)` with `x = 5 + t` (`quad_tm`), whose range `[24, 25]` is the exact range of the
function, where the affine form gives `[24, 26]`. The remainder `[-1, 0]` is the range of
`-t²`, which an affine form replaces by a symmetric new symbol.

What is not here: a product rule that derives such a remainder, polynomials of higher degree
or in several variables, and any rounding.
-/

namespace AffineForms

/-- `a0 + a1 · t + r` with `t ∈ [-1, 1]` and `r ∈ rem`. -/
structure TM1 where
  a0 : Int
  a1 : Int
  rem : IntIval
  deriving DecidableEq, Repr

/-- At `t / d`, the model represents `v / d`: `v / d = a0 + a1 · t / d + r / d` for some
`r / d ∈ rem`. -/
def TM1.Rep (m : TM1) (t d v : Int) : Prop := ∃ r, m.rem.Mem r d ∧ v = m.a0 * d + m.a1 * t + r

def TM1.add (m k : TM1) : TM1 := ⟨m.a0 + k.a0, m.a1 + k.a1, m.rem.add k.rem⟩

theorem TM1.add_sound {m k : TM1} {t d v w : Int} (hm : m.Rep t d v) (hk : k.Rep t d w) :
    (m.add k).Rep t d (v + w) := by
  obtain ⟨r, hr, rfl⟩ := hm
  obtain ⟨s, hs, rfl⟩ := hk
  refine ⟨r + s, IntIval.add_sound hr hs, ?_⟩
  simp only [TM1.add, Int.add_mul]; omega

/-- The range `[a0 - |a1| + rem.lo, a0 + |a1| + rem.hi]`. -/
def TM1.range (m : TM1) : IntIval :=
  ⟨m.a0 - m.a1.natAbs + m.rem.lo, m.a0 + m.a1.natAbs + m.rem.hi⟩

theorem TM1.range_sound {m : TM1} {t d v : Int} (h1 : -d ≤ t) (h2 : t ≤ d)
    (h : m.Rep t d v) : m.range.Mem v d := by
  obtain ⟨r, hr, rfl⟩ := h
  have a := abs_mul_le (c := m.a1) h1 h2
  simp only [IntIval.Mem, TM1.range, Int.add_mul, Int.sub_mul] at *
  omega

/-- An affine form as a Taylor model in symbol 0: the other symbols go to the remainder. -/
def TM1.ofForm (x : Form) : TM1 :=
  match x.cs with
  | [] => ⟨x.c0, 0, ⟨0, 0⟩⟩
  | c :: cs => ⟨x.c0, c, ⟨-rad cs, rad cs⟩⟩

theorem TM1.ofForm_sound (x : Form) {e : Nat → Int} {d : Int} (hb : Bounded e d) :
    (TM1.ofForm x).Rep (e 0) d (x.num e d) := by
  obtain ⟨c0, cs⟩ := x
  cases cs with
  | nil => exact ⟨0, by simp [TM1.ofForm, IntIval.Mem], by simp [TM1.ofForm, Form.num, lin]⟩
  | cons c cs =>
    have h := lin_abs (e := fun i => e (i + 1)) (fun i => hb (i + 1)) cs
    refine ⟨lin cs (fun i => e (i + 1)), ?_, by simp [TM1.ofForm, Form.num, lin, Int.add_assoc]⟩
    simp only [TM1.ofForm, IntIval.Mem, Int.neg_mul]
    exact h

/-- The model `25 + [-1, 0]` of `x · (10 - x)` for `x = 5 + t`, `t ∈ [-1, 1]`. -/
def quadTM : TM1 := ⟨25, 0, ⟨-1, 0⟩⟩

/-- For `x = 5 + t / d` with `t / d ∈ [-1, 1]`, `x · (10 - x) = 25 - (t / d)²` is represented
by `quadTM`. -/
theorem quad_tm {t d : Int} (h1 : -d ≤ t) (h2 : t ≤ d) :
    quadTM.Rep (t * d) (d * d) ((5 * d + t) * (5 * d - t)) := by
  have hsq := abs_mul_abs (a := t) (b := t) (A := d) (B := d) ⟨h1, h2⟩ ⟨h1, h2⟩
  have h0 : 0 ≤ t * t := by
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  refine ⟨-(t * t), ?_, ?_⟩
  · simp only [quadTM, IntIval.Mem]; omega
  · simp only [quadTM, Int.mul_sub, Int.add_mul, Int.zero_mul, Int.add_zero]
    have e1 : 5 * d * t = t * (5 * d) := Int.mul_comm _ _
    have e2 : 5 * d * (5 * d) = 25 * (d * d) := by
      rw [Int.mul_assoc, Int.mul_left_comm d 5 d, ← Int.mul_assoc]; rfl
    omega

theorem quad_tm_range : quadTM.range = ⟨24, 25⟩ := by decide

/-- The exact range of the example: for every rational `p / d` in `[4, 6]`,
`(p / d) · (10 - p / d)` is in `[24, 25]`. -/
theorem quad_range {p d : Int} (h1 : 4 * d ≤ p) (h2 : p ≤ 6 * d) :
    24 * (d * d) ≤ p * (10 * d - p) ∧ p * (10 * d - p) ≤ 25 * (d * d) := by
  have h := TM1.range_sound (t := (p - 5 * d) * d) (d := d * d) (m := quadTM)
    (v := (5 * d + (p - 5 * d)) * (5 * d - (p - 5 * d))) ?_ ?_
    (quad_tm (t := p - 5 * d) (d := d) (by omega) (by omega))
  · rw [quad_tm_range] at h
    have e1 : 5 * d + (p - 5 * d) = p := by omega
    have e2 : 5 * d - (p - 5 * d) = 10 * d - p := by omega
    rw [e1, e2] at h
    exact h
  · have := abs_mul_abs (a := p - 5 * d) (b := d) (A := d) (B := d) (by omega) (by omega)
    omega
  · have := abs_mul_abs (a := p - 5 * d) (b := d) (A := d) (B := d) (by omega) (by omega)
    omega

/-- Both ends are reached: at `x = 4` the value is `24`, at `x = 5` it is `25`. -/
theorem quad_range_attained : (4 : Int) * (10 - 4) = 24 ∧ (5 : Int) * (10 - 5) = 25 := by decide

end AffineForms
