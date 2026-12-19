import F4.Shared

/-!
# The model and its proofs

`scale x = 7 x / 10` (the #766 / F2 model). Its proofs use a **proof-only** lemma
(`le_scale_bound`) and a **proof-only** definition (`bound`, which occurs only in statements).
Nothing here mentions a realization.
-/

namespace F4.Model
open F4.Shared

def scale (x : Nat) : Nat := 7 * x / 10

/-- Proof-only definition: it occurs only in theorem statements. -/
def bound : Nat := 9

/-- Proof-only lemma. -/
theorem le_scale_bound (x : Nat) : 10 * scale x ≤ 7 * x ∧ 7 * x ≤ 10 * scale x + bound := by
  unfold scale bound; omega

theorem scale_within (x : Nat) : within bound x (scale x) = true := by
  have h := le_scale_bound x
  simp only [within, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem scale_mono {x y : Nat} (h : x ≤ y) : scale x ≤ scale y := by
  unfold scale; omega

end F4.Model
