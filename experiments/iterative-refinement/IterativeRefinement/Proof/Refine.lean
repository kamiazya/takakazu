import IterativeRefinement.Proof.Exact

/-!
# The refinement: soundness of accepted results, and the outcomes

The loop is structural recursion on the number of inner solves left, so it terminates by
construction, after at most `budget` inner solves (`refine_steps_le`). Its result is accepted
only when the acceptance test holds at the returned iterate (`loop_accepted`), so the bound of
`accepts_sound` applies to it (`refine_sound`). Nothing here depends on how the binary32
factorization, the inner solve or the rounding of the residual round: they only choose the
iterates, and the test is exact. Whether the iterates converge is not proven.
-/

namespace IterativeRefinement

open Evidentc Evidentc.Binary32 Binary32Real

theorem verdict_accepted_iff (s : System) (tol x1 x2 : BitVec 32) (prev : Option Nat) :
    verdict s tol x1 x2 prev = some .accepted ↔ accepts s tol x1 x2 = true := by
  unfold verdict
  split
  · simp_all
  · rename_i h
    constructor
    · intro e
      split at e
      · split at e <;> simp at e
      · simp at e
    · intro e; simp_all

theorem verdict_cases (s : System) (tol x1 x2 : BitVec 32) (prev : Option Nat) :
    verdict s tol x1 x2 prev = none ∨ verdict s tol x1 x2 prev = some .accepted ∨
      verdict s tol x1 x2 prev = some .notConverging := by
  unfold verdict
  split
  · simp
  · split
    · split <;> simp
    · simp

/-- What the loop returns: one of three outcomes; for `accepted` the test holds at the
returned iterate, otherwise it fails there; `budgetExhausted` only after all `fuel` inner
solves; at most `fuel` inner solves; the iterate is finite if the starting one is. -/
theorem loop_spec (s : System) (tol : BitVec 32) (f : Factor) :
    ∀ (fuel : Nat) (x1 x2 : BitVec 32) (prev : Option Nat) (k : Nat),
      let r := loop s tol f fuel x1 x2 prev k
      (r.status = .accepted ∨ r.status = .budgetExhausted ∨ r.status = .notConverging) ∧
      (r.status = .accepted ↔ accepts s tol r.x1 r.x2 = true) ∧
      (r.status = .budgetExhausted → r.steps = k + fuel) ∧
      (k ≤ r.steps ∧ r.steps ≤ k + fuel) ∧
      (isFinite x1 = true → isFinite x2 = true → isFinite r.x1 = true ∧ isFinite r.x2 = true)
  | 0, x1, x2, prev, k => by
    simp only [loop]
    rcases verdict_cases s tol x1 x2 prev with h | h | h
    · rw [h]
      have := (verdict_accepted_iff s tol x1 x2 prev).not.mp (by rw [h]; simp)
      simp_all
    · rw [h]
      simp only [Option.getD_some]
      exact ⟨by simp, by simp [(verdict_accepted_iff s tol x1 x2 prev).mp h], by simp,
        by simp, fun a b => ⟨a, b⟩⟩
    · rw [h]
      have := (verdict_accepted_iff s tol x1 x2 prev).not.mp (by rw [h]; simp)
      simp_all
  | fuel + 1, x1, x2, prev, k => by
    simp only [loop]
    rcases verdict_cases s tol x1 x2 prev with h | h | h
    · rw [h]
      have hna := (verdict_accepted_iff s tol x1 x2 prev).not.mp (by rw [h]; simp)
      simp only
      split
      · rename_i hfin
        obtain ⟨h1, h2, h3, ⟨h4, h5⟩, _⟩ := loop_spec s tol f fuel _ _ _ (k + 1)
        simp only [Bool.and_eq_true] at hfin
        refine ⟨h1, h2, fun e => by rw [h3 e]; omega, ⟨by omega, by omega⟩, ?_⟩
        intro _ _
        exact (loop_spec s tol f fuel _ _ _ (k + 1)).2.2.2.2 hfin.1 hfin.2
      · simp_all
    · rw [h]
      simp only [Option.getD_some]
      exact ⟨by simp, by simp [(verdict_accepted_iff s tol x1 x2 prev).mp h], by simp,
        by simp, fun a b => ⟨a, b⟩⟩
    · rw [h]
      have := (verdict_accepted_iff s tol x1 x2 prev).not.mp (by rw [h]; simp)
      simp_all

theorem isFinite_zero : isFinite (0 : BitVec 32) = true := by decide

/-- The outcomes `invalid` and `factorizationFailed`, and otherwise the loop from `x = 0`. -/
theorem refine_eq (budget : Nat) (s : System) (tol : BitVec 32) :
    refine budget s tol =
      if valid s tol = false then ⟨.invalid, 0, 0, 0⟩
      else match factor s with
        | none => ⟨.factorizationFailed, 0, 0, 0⟩
        | some f => loop s tol f budget 0 0 none 0 := by
  unfold refine
  cases valid s tol <;> rfl

/-- **`invalid` exactly for invalid input**: an input that is not finite, a negative tolerance
or an exactly singular matrix. -/
theorem refine_invalid_iff (budget : Nat) (s : System) (tol : BitVec 32) :
    (refine budget s tol).status = .invalid ↔ valid s tol = false := by
  rw [refine_eq]
  cases hv : valid s tol
  · simp
  · simp only [Bool.true_eq_false, ↓reduceIte, iff_false]
    split
    · simp
    · rcases (loop_spec s tol _ budget 0 0 none 0).1 with h | h | h <;> rw [h] <;> simp

/-- **`factorizationFailed` exactly when the binary32 factorization fails on valid input** (so
`A` is not singular: `valid` requires `detU s ≠ 0`). -/
theorem refine_factorizationFailed_iff (budget : Nat) (s : System) (tol : BitVec 32) :
    (refine budget s tol).status = .factorizationFailed ↔ valid s tol = true ∧ factor s = none := by
  rw [refine_eq]
  cases hv : valid s tol
  · simp
  · simp only [Bool.true_eq_false, ↓reduceIte, true_and]
    split
    · simp_all
    · rename_i h
      rw [h]
      simp only [reduceCtorEq, iff_false]
      rcases (loop_spec s tol _ budget 0 0 none 0).1 with h | h | h <;> rw [h] <;> simp

/-- **At most `budget` inner solves run.** -/
theorem refine_steps_le (budget : Nat) (s : System) (tol : BitVec 32) :
    (refine budget s tol).steps ≤ budget := by
  rw [refine_eq]
  split
  · simp
  · split
    · simp
    · rename_i f _
      have := (loop_spec s tol f budget 0 0 none 0).2.2.2.1.2; omega

/-- **The unmet outcomes of the loop**: `budgetExhausted` only after `budget` inner solves,
and for `budgetExhausted` and `notConverging` the returned iterate fails the test (no
answer that passes it is withheld). -/
theorem refine_unmet (budget : Nat) (s : System) (tol : BitVec 32) :
    let r := refine budget s tol
    (r.status = .budgetExhausted → r.steps = budget) ∧
      (r.status = .budgetExhausted ∨ r.status = .notConverging →
        valid s tol = true ∧ accepts s tol r.x1 r.x2 = false) := by
  rw [refine_eq]
  split
  · simp
  · rename_i hv
    simp only [Bool.not_eq_false] at hv
    split
    · simp
    · rename_i f _
      obtain ⟨_, h2, h3, _, _⟩ := loop_spec s tol f budget 0 0 none 0
      refine ⟨fun e => by rw [h3 e]; omega, fun e => ⟨hv, ?_⟩⟩
      cases ha : accepts s tol (loop s tol f budget 0 0 none 0).x1 (loop s tol f budget 0 0 none 0).x2
      · rfl
      · have := h2.mpr ha
        rcases e with e | e <;> rw [this] at e <;> simp at e

/-- **Accepted results meet the tolerance** (soundness): if `refine` accepts, the input is
valid, the returned `x` is finite, and `|x_i - y_i| ≤ tol` for every real solution `y` of
`A y = b` (which exists and is unique: `exactSolution_spec`). For every budget and every
input bit pattern. -/
theorem refine_sound (budget : Nat) (s : System) (tol : BitVec 32)
    (h : (refine budget s tol).status = .accepted) :
    valid s tol = true ∧ isFinite (refine budget s tol).x1 = true ∧
      isFinite (refine budget s tol).x2 = true ∧
      ∀ y1 y2, IsSolution s y1 y2 →
        |toReal (refine budget s tol).x1 - y1| ≤ toReal tol ∧
          |toReal (refine budget s tol).x2 - y2| ≤ toReal tol := by
  revert h
  rw [refine_eq]
  split
  · simp
  · rename_i hv
    simp only [Bool.not_eq_false] at hv
    split
    · simp
    · rename_i f _
      intro h
      obtain ⟨_, h2, _, _, h5⟩ := loop_spec s tol f budget 0 0 none 0
      have hacc := h2.mp h
      have hval := hv
      unfold valid at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨_, htol⟩, hD⟩ := hval
      have htr : |toReal tol| = toReal tol := by
        apply abs_of_nonneg
        unfold toReal
        exact div_nonneg (by exact_mod_cast htol) (by positivity)
      refine ⟨hv, (h5 isFinite_zero isFinite_zero).1, (h5 isFinite_zero isFinite_zero).2, ?_⟩
      intro y1 y2 hy
      rw [← htr]
      exact accepts_sound s tol _ _ hD hacc y1 y2 hy

/-- **Escalation**: `solveOrExact` returns a refined `x` within `tol` of every real solution,
or the exact solution `(n1 / d, n2 / d)` with `d ≠ 0`, or `invalid` exactly for invalid
input. -/
theorem solveOrExact_sound (budget : Nat) (s : System) (tol : BitVec 32) :
    (∀ x1 x2, solveOrExact budget s tol = .refined x1 x2 →
      ∀ y1 y2, IsSolution s y1 y2 → |toReal x1 - y1| ≤ toReal tol ∧ |toReal x2 - y2| ≤ toReal tol) ∧
    (∀ n1 n2 d, solveOrExact budget s tol = .exact n1 n2 d →
      d ≠ 0 ∧ IsSolution s ((n1 : ℝ) / d) ((n2 : ℝ) / d)) ∧
    (solveOrExact budget s tol = .invalid ↔ valid s tol = false) := by
  have hinv := refine_invalid_iff budget s tol
  have hsound := refine_sound budget s tol
  unfold solveOrExact
  cases hst : (refine budget s tol).status <;> simp only [hst]
  case accepted =>
    refine ⟨?_, by simp, by simp [(hsound hst).1]⟩
    rintro x1 x2 e
    simp only [Answer.refined.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact (hsound hst).2.2.2
  case invalid =>
    refine ⟨by simp, by simp, ?_⟩
    simp only [true_iff]
    exact hinv.mp hst
  all_goals
    have hv : valid s tol = true := by
      cases hv : valid s tol
      · have := hinv.mpr hv
        rw [hst] at this
        simp at this
      · rfl
    have hD : detU s ≠ 0 := by
      unfold valid at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.2
    refine ⟨by simp, ?_, by simp [hv]⟩
    rintro n1 n2 d e
    simp only [Answer.exact.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨hD, (exactSolution_spec s hD).1⟩

end IterativeRefinement
