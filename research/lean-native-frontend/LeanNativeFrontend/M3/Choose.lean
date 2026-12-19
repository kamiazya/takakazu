import LeanNativeFrontend.M3.Boundary

/-!
# M3, phase 4b (Q8, Q11): a computable choice from input bounds

A requirement is given as input bounds: the bit width of each of the four inputs (`Bounds`).
`choose` compares the widest one with the widths of Q7's lemmas (`dom32_of_fits30`,
`dom64_of_fits62`) and returns R2's `Ir.Program`, R3's `Ir.ArrayProgram`, or a refusal. It
decides `≤` on `Nat` and nothing else, so it runs and uses no axiom (pinned in `Axioms4b.lean`).
The refusal is a constructor of `Chosen`: it carries the width that no lemma covers.
-/

namespace LeanNativeFrontend.M3

open Evidentc

/-- A requirement as input bounds: the signed bit width of each input of `sum4`. -/
structure Bounds where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr

/-- The inputs lie within the bounds. -/
abbrev Bounds.Holds (w : Bounds) (a b c d : Int) : Prop :=
  Fits w.a a ∧ Fits w.b b ∧ Fits w.c c ∧ Fits w.d d

/-- The widest input. -/
def Bounds.width (w : Bounds) : Nat := max (max w.a w.b) (max w.c w.d)

/-- The result of the choice: a program for one word, a program for two words, or a refusal. -/
inductive Chosen where
  | oneWord (p : Ir.Program)
  | twoWords (p : Ir.ArrayProgram)
  | refuse (width : Nat)

/-- Inputs up to 30 bits: R2. Up to 62 bits: R3. Wider: refuse. -/
def choose (w : Bounds) : Chosen :=
  if w.width ≤ 30 then .oneWord r2Program
  else if w.width ≤ 62 then .twoWords r3Program
  else .refuse w.width

/-- A value that fits in `m` bits fits in any wider `n`. -/
theorem fits_mono {m n : Nat} {x : Int} (hmn : m ≤ n) (h : Fits m x) : Fits n x := by
  have e : (2 : Int) ^ (m - 1) ≤ 2 ^ (n - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : m - 1 ≤ n - 1)
  exact ⟨by omega, by omega⟩

/-- Each input fits in the widest width. -/
theorem Bounds.holds_width {w : Bounds} {a b c d : Int} (h : w.Holds a b c d) :
    Fits w.width a ∧ Fits w.width b ∧ Fits w.width c ∧ Fits w.width d := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  simp only [Bounds.width]
  exact ⟨fits_mono (by omega) ha, fits_mono (by omega) hb, fits_mono (by omega) hc,
    fits_mono (by omega) hd⟩

/-! ## Q11: the refusal -/

/-- **The choice refuses exactly the bounds that Q7's lemmas do not cover**, and then returns the
constructor `refuse`. -/
theorem choose_refuse_iff (w : Bounds) : (∃ n, choose w = .refuse n) ↔ 62 < w.width := by
  unfold choose
  by_cases h1 : w.width ≤ 30
  · simp only [h1, ↓reduceIte, reduceCtorEq, exists_false, false_iff]; omega
  · by_cases h2 : w.width ≤ 62
    · simp only [h1, h2, ↓reduceIte, reduceCtorEq, exists_false, false_iff]; omega
    · simp only [h1, h2, ↓reduceIte, Chosen.refuse.injEq, exists_eq', true_iff]; omega

/-! ## Q8 and Q11 pinned: the choice runs -/

/-- info: [1, 2, 2, 3, 3] -/
#guard_msgs in
#eval ([⟨30, 30, 30, 30⟩, ⟨31, 0, 0, 0⟩, ⟨62, 62, 62, 62⟩, ⟨63, 1, 1, 1⟩, ⟨64, 64, 64, 64⟩] : List Bounds).map
  fun w => match choose w with | .oneWord _ => 1 | .twoWords _ => 2 | .refuse _ => 3

example : choose ⟨30, 30, 30, 30⟩ = .oneWord r2Program := rfl
example : choose ⟨62, 62, 62, 62⟩ = .twoWords r3Program := rfl
example : choose ⟨64, 1, 1, 1⟩ = .refuse 64 := rfl

end LeanNativeFrontend.M3
