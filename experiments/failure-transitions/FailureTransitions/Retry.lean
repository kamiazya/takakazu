import FailureTransitions.Loss

/-!
# A retry within the bound is one successful attempt (H6)

`norm` replaces `retry r`, `r ≤ R`, by `ok` at every completion. This holds almost by the
definition of the model: `heatPhase` and the completion of a pattern computation read an
injection only through `Inj.good` (and `failCause` when it is not good). That a host realizes it
(a rejected attempt leaves no trace) is tested, with the control `retry-double-apply`.
-/

namespace FailureTransitions

/-- `retry r` with `r ≤ R` replaced by `ok`. -/
def norm (cfg : Cfg) : Op → Op
  | .completeStep id t (.retry r) => if r ≤ cfg.R then .completeStep id t .ok else .completeStep id t (.retry r)
  | .completeValue id t (.retry r) => if r ≤ cfg.R then .completeValue id t .ok else .completeValue id t (.retry r)
  | op => op

/-- H6: an operation and its `norm` have the same transition. -/
theorem transition_norm (cfg : Cfg) (c : Comp) (op : Op) : transition cfg c (norm cfg op) = transition cfg c op := by
  cases op with
  | completeStep id t inj =>
    cases inj with
    | retry r =>
      by_cases h : r ≤ cfg.R
      · simp [norm, h, transition, heatPhase, Inj.good]
      · simp [norm, h]
    | _ => rfl
  | completeValue id t inj =>
    cases inj with
    | retry r =>
      by_cases h : r ≤ cfg.R
      · simp [norm, h, transition, Inj.good]
      · simp [norm, h]
    | _ => rfl
  | _ => rfl

theorem apply_norm (cfg : Cfg) (c : Comp) (op : Op) : apply cfg c (norm cfg op) = apply cfg c op := by
  simp only [apply, transition_norm]

/-- H6: for every sequence, replacing every `retry r`, `r ≤ R`, by `ok` gives the same results and
the same component after every prefix. -/
theorem retry_eq (cfg : Cfg) (c : Comp) (ops : List Op) :
    results cfg c (ops.map (norm cfg)) = results cfg c ops ∧
      ∀ k, final cfg c ((ops.map (norm cfg)).take k) = final cfg c (ops.take k) := by
  induction ops generalizing c with
  | nil => simp [results]
  | cons op ops ih =>
    refine ⟨?_, fun k => ?_⟩
    · simp only [List.map_cons, results, apply_norm, (ih _).1]
    · cases k with
      | zero => rfl
      | succ k =>
        simp only [List.map_cons, List.take_succ_cons, final_cons, apply_norm]
        exact (ih _).2 k

end FailureTransitions
