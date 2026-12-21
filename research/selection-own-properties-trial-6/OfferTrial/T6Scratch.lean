import OfferTrial.T6

/-!
# Trial 6: scratch inputs of the instruments' negative controls (IS, SC, DP)

None of these is a row of the trial. `mains/T6Meta.lean` reads them:

- IS (identity check) must reject: `ISneg_Stmt4a` (`Stmt4a` with `<:+` in place of `<+:`) against
  T4a, `ISneg_Stmt3x` (`Stmt3x` with `{p}` before `{q}`) against T3x, and `ISneg_Stmt8` (`Stmt8`
  with `(q : …)` explicit) against T8.
- SC (closure check) must flag: `SCneg_direct`, a copy of Spec-T4a proved through COR and T4a
  (step 1 alone flags it); and `SCneg_trans`, a copy of Spec-T4a whose own type and proof term
  name only `SCneg_h` (`factsSpec = fun p c => c.facts p`, proved by COR) and `SCneg_h2` (T4a
  restated for `factsSpec` under that equation); only the walk of step 2 can flag it.
- DP must report `DPneg_T4a`, a copy of T4a proved by `rw [Candidate.profile_eq]`.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Selection (Candidate retarget)

/-! ## IS: statements that the identity check must reject -/

def ISneg_Stmt4a (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {p : Assurance.Profile} {c : Candidate} {f : List Assurance.Requirement},
    (F p c).assurance = .unmet f → Assurance.failing c.claims c.own <:+ f
def ISneg_Stmt3x (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {p : Assurance.Profile} {q : Quality.Requirement} {c : Candidate} {r : Assurance.Requirement},
    r ∈ c.own → ¬ Assurance.Requirement.Satisfied c.claims r → exclusions q (F p c) ≠ []
def ISneg_Stmt8 (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ (q : Quality.Requirement) {p : Assurance.Profile} {c : Candidate},
    exclusions q (F p c) = [] → Assurance.check c.claims c.own = .met

/-! ## SC: copies of Spec-T4a that reach the implementation -/

theorem SCneg_direct : Stmt4a factsSpec := by
  intro p c f h
  have e : (factsSpec p c).assurance = (c.facts p).assurance := by
    show Assurance.check c.claims (Trial6.profileSpec c.own p c.subject) =
      Assurance.check c.claims (c.profile p)
    rw [COR]
  rw [e] at h
  exact Evidentc.Realization.Candidate.unmet_own_first h

theorem SCneg_h : factsSpec = fun p c => c.facts p := by
  funext p c
  show ({ name := c.name, values := c.values,
          assurance := Assurance.check c.claims (Trial6.profileSpec c.own p c.subject) } :
        Selection.Facts) =
    { name := c.name, values := c.values, assurance := Assurance.check c.claims (c.profile p) }
  rw [COR]

theorem SCneg_h2 (e : factsSpec = fun p c => c.facts p) : Stmt4a factsSpec := by
  rw [e]
  intro p c f h
  exact Evidentc.Realization.Candidate.unmet_own_first h

theorem SCneg_trans : Stmt4a factsSpec := SCneg_h2 SCneg_h

/-! ## DP: a copy of T4a that rewrites with `Candidate.profile_eq` -/

theorem DPneg_T4a {p : Assurance.Profile} {c : Candidate} {f : List Assurance.Requirement}
    (h : (c.facts p).assurance = .unmet f) : Assurance.failing c.claims c.own <+: f := by
  change Assurance.check c.claims (c.profile p) = .unmet f at h
  rw [Evidentc.Realization.Candidate.profile_eq] at h
  obtain ⟨rfl, -⟩ := Assurance.check_unmet_iff.1 h
  show c.own.filter (fun r => !r.holds c.claims) <+:
    (c.own ++ p.map (Selection.retarget c.subject)).filter (fun r => !r.holds c.claims)
  rw [List.filter_append]
  exact List.prefix_append _ _

end OfferTrial
