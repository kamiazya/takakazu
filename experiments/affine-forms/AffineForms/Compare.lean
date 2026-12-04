import AffineForms.Interval

/-!
# Cancellation, a nonlinear example, and where affine forms are wider

The general statements: `x̂ - x̂` has the interval `[0, 0]` for every form (`sub_self_zero`),
while the interval difference `I - I` has twice the width of `I` (`IntIval.sub_self_width`).

The instances are evaluated by the kernel (`decide`): each states the interval that one
evaluation returns. They do not say that affine forms are tighter in general, and
`indep_*` and `square_*` are instances where the affine product is wider than the interval
product.
-/

namespace AffineForms

/-! ## Cancellation -/

theorem rad_addL_neg (xs : List Int) : rad (addL xs (xs.map (- ·))) = 0 := by
  induction xs with
  | nil => simp [addL, rad]
  | cons x xs ih => simp only [List.map, addL, rad, ih]; omega

/-- `x̂ - x̂` has centre `0` and radius `0`: its interval is `[0, 0]`. -/
theorem sub_self_zero (x : Form) : (x.sub x).toInterval = ⟨0, 0⟩ := by
  simp only [Form.toInterval, Form.sub, Form.add, Form.neg, rad_addL_neg]
  congr 1 <;> omega

/-- The interval difference `I - I` has twice the width of `I`: it is `[0, 0]` only when
`I` is a point. -/
theorem IntIval.sub_self_width (I : IntIval) : (I.sub I).width = 2 * I.width := by
  simp only [IntIval.width, IntIval.sub]; omega

/-- `x ∈ [4, 6]` as `5 + ε_0`. -/
def x46 : Form := .sym 0 5 1

theorem cancel_affine : (x46.sub x46).toInterval = ⟨0, 0⟩ := by decide
theorem cancel_interval : IntIval.sub ⟨4, 6⟩ ⟨4, 6⟩ = ⟨-2, 2⟩ := by decide

/-! ## `x · (10 - x)` on `[4, 6]` -/

/-- `x̂ · (10 - x̂)` with the remainder as symbol 1. -/
def quadForm : Form := x46.mul 1 ((Form.const 10).sub x46)

theorem quad_form : quadForm = ⟨25, [0, 1]⟩ := by decide
theorem quad_affine : quadForm.toInterval = ⟨24, 26⟩ := by decide
theorem quad_interval : IntIval.mul ⟨4, 6⟩ (IntIval.sub ⟨10, 10⟩ ⟨4, 6⟩) = ⟨16, 36⟩ := by
  decide

/-- The soundness theorems applied to the example: for every rational `p / d` in `[4, 6]`,
`(p / d) · (10 - p / d)` is in `[24, 26]`. -/
theorem quad_enclosure {p d : Int} (hd : 0 < d) (h1 : 4 * d ≤ p) (h2 : p ≤ 6 * d) :
    24 * (d * d) ≤ p * (10 * d - p) ∧ p * (10 * d - p) ≤ 26 * (d * d) := by
  have hb : Bounded (fun _ => p - 5 * d) d := fun _ => by dsimp only; omega
  have h := mul_enclosure (n := 1) (x := x46) (y := (Form.const 10).sub x46)
    (by decide) (by decide) hd hb
  have hx : x46.num (fun _ => p - 5 * d) d = p := by
    simp only [x46, sym_sound]; omega
  have hy : ((Form.const 10).sub x46).num (fun _ => p - 5 * d) d = 10 * d - p := by
    simp only [sub_sound, const_sound, hx]
  rw [hx, hy] at h
  have hq : (x46.mul 1 ((Form.const 10).sub x46)).toInterval = ⟨24, 26⟩ := quad_affine
  rw [hq] at h
  exact h

/-! ## Instances where the affine product is wider -/

/-- `x ∈ [0, 2]` as `1 + ε_0`, and an independent `y ∈ [0, 2]` as `1 + ε_1`. -/
def x02 : Form := .sym 0 1 1
def y02 : Form := .sym 1 1 1

/-- Independent factors: the affine product of `[0, 2]` and `[0, 2]` is `[-2, 4]` (width 6);
the interval product is `[0, 4]` (width 4), which is the exact range. -/
theorem indep_affine : (x02.mul 2 y02).toInterval = ⟨-2, 4⟩ := by decide
theorem indep_interval : IntIval.mul ⟨0, 2⟩ ⟨0, 2⟩ = ⟨0, 4⟩ := by decide

/-- A square: `x̂ · x̂` for `x ∈ [0, 2]` is `1 + 2 ε_0 + ε_1`, with the interval `[-2, 4]`,
wider than the interval product `[0, 4]`, although both factors are the same quantity. -/
theorem square_form : x02.mul 1 x02 = ⟨1, [2, 1]⟩ := by decide
theorem square_affine : (x02.mul 1 x02).toInterval = ⟨-2, 4⟩ := by decide

/-! ## Symbols -/

/-- `x̂ · x̂ · x̂`: two products, two new symbols, three symbols in all. -/
theorem cube_symbols : ((x02.mul 1 x02).mul 2 x02).cs.length = 3 := by decide
theorem cube_affine : ((x02.mul 1 x02).mul 2 x02).toInterval = ⟨-6, 8⟩ := by decide
theorem cube_interval : IntIval.mul (IntIval.mul ⟨0, 2⟩ ⟨0, 2⟩) ⟨0, 2⟩ = ⟨0, 8⟩ := by decide

end AffineForms
