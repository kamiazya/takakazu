import AffineForms.Interval

/-!
# Negative controls: two unsound variants

Each variant drops one thing that `mul_sound` needs, and a concrete valuation shows that the
result no longer contains the true value. The statements are evaluated by the kernel
(`decide`).
-/

namespace AffineForms

/-- The product without the remainder symbol. -/
def Form.mulNoRem (x y : Form) : Form :=
  ⟨x.c0 * y.c0, addL (x.cs.map (y.c0 * ·)) (y.cs.map (x.c0 * ·))⟩

/-- Without the remainder, `ε_0 · ε_0` is the zero form, with the interval `[0, 0]`; at
`ε_0 = 1` the product is `1`. The product with the remainder contains it. -/
theorem mulNoRem_not_sound :
    let x : Form := .sym 0 0 1
    let e : Nat → Int := fun _ => 1
    x.num e 1 = 1 ∧ (x.mulNoRem x).toInterval = ⟨0, 0⟩ ∧
      ¬ (x.mulNoRem x).toInterval.Mem (x.num e 1 * x.num e 1) 1 ∧
      (x.mul 1 x).toInterval.Mem (x.num e 1 * x.num e 1) 1 := by decide

/-- A remainder at a symbol that is not fresh: `ε_0 · ε_0` with the remainder as symbol 0 is
`ε_0` again, so `x̂ · x̂ - x̂` is the zero form, with the interval `[0, 0]`; at `ε_0 = -1`,
`x · x - x = 2`. With a fresh symbol the interval `[-2, 2]` contains it. -/
theorem stale_symbol_not_sound :
    let x : Form := .sym 0 0 1
    let e : Nat → Int := fun _ => -1
    x.num e 1 * x.num e 1 - x.num e 1 = 2 ∧
      ((x.mul 0 x).sub x).toInterval = ⟨0, 0⟩ ∧
      ¬ ((x.mul 0 x).sub x).toInterval.Mem (x.num e 1 * x.num e 1 - x.num e 1) 1 ∧
      ((x.mul 1 x).sub x).toInterval.Mem (x.num e 1 * x.num e 1 - x.num e 1) 1 := by decide

/-- The interval of a form from its centre alone does not contain the values of the form:
`5 + ε_0` at `ε_0 = 1` is `6`, outside `[5, 5]`. -/
theorem centre_only_not_sound :
    let x : Form := .sym 0 5 1
    x.num (fun _ => 1) 1 = 6 ∧ ¬ (IntIval.mk x.c0 x.c0).Mem (x.num (fun _ => 1) 1) 1 ∧
      x.toInterval.Mem (x.num (fun _ => 1) 1) 1 := by decide

end AffineForms
