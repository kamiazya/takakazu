import OfferTrial.T5S
import OfferTrial.T6Spec

/-!
# Trial 6 at E′ (`b64ae72`): the statements Stmt_j, the specification's facts, and the rows

Built at E′ only, with trial 4's `OfferTrial/S.lean` and trial 5's `OfferTrial/T5S.lean`
(imported, unchanged) and `OfferTrial/T6Spec.lean` (the specification, pinned by its blob).
Every `#guard` is preceded by `-- guard <id>` and followed by `-- twin: <old> ==> <new>`
(trial 4's `tools/twins.py`). The names follow PREREGISTRATION.md: `Stmt3x`, `Stmt3m`, `Stmt4a`,
`Stmt4b`, `Stmt8`; the wrappers `profileK1`, `profileK2`, `profileK3`, `profileX1` (their bodies
are compared byte for byte with the replacements by `tools/identity.py`: keep each on the line
after its `:=`); `factsSpec`; the P50 instances; the negation theorems (`N6_P3x` for N6-P3x and
so on, a hyphen written `_`); the selectivity theorems `Sel_*` with their "value differs"
theorems `Sel_*_differs`; `StmtEq` and its negative control; the soundness rows `Spec_T*`; COR
and `NCOR_*`. Rows that must not reach the implementation (the `Spec_T*` and the lemmas they
use) are checked by SC (`mains/T6Meta.lean`).
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evident.Computation.Quality (Metric)
open Evidentc.Realization.Selection (Candidate Record Decision Exclusion Step retarget)

/-! ## The statements Stmt_j (PREREGISTRATION.md, "The statements Stmt_j, fixed now") -/

def Stmt3x (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {q : Quality.Requirement} {p : Assurance.Profile} {c : Candidate} {r : Assurance.Requirement},
    r ∈ c.own → ¬ Assurance.Requirement.Satisfied c.claims r → exclusions q (F p c) ≠ []
def Stmt3m (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {p : Assurance.Profile} {c : Candidate},
    (∀ r ∈ c.own, Assurance.Requirement.Satisfied c.claims r) →
    (∀ r ∈ p, Assurance.Requirement.Satisfied c.claims (Selection.retarget c.subject r)) →
    (F p c).assurance = .met
def Stmt4a (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {p : Assurance.Profile} {c : Candidate} {f : List Assurance.Requirement},
    (F p c).assurance = .unmet f → Assurance.failing c.claims c.own <+: f
def Stmt4b (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {p : Assurance.Profile} {c : Candidate} {f : List Assurance.Requirement},
    (F p c).assurance = .unmet f →
    Assurance.failing c.claims (p.map (Selection.retarget c.subject)) <:+ f
def Stmt8 (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {q : Quality.Requirement} {p : Assurance.Profile} {c : Candidate},
    exclusions q (F p c) = [] → Assurance.check c.claims c.own = .met

/-! ## The new wrappers (K1, K2, K3 and X1); `factsVia` and `profileM6` to `profileM8` are
trial 5's (`T5S.lean`) -/

/-- K1's profile. -/
def profileK1 (p : Assurance.Profile) (c : Candidate) : Assurance.Profile :=
  c.own.reverse ++ p.map (retarget c.subject)

/-- K2's profile. -/
def profileK2 (p : Assurance.Profile) (c : Candidate) : Assurance.Profile :=
  (c.own.filter (·.subject.isSome)) ++ p.map (retarget c.subject)

/-- K3's profile. -/
def profileK3 (p : Assurance.Profile) (c : Candidate) : Assurance.Profile :=
  c.own ++ c.own ++ p.map (retarget c.subject)

/-- X1's profile (selectivity only, never a library mutation). -/
def profileX1 (p : Assurance.Profile) (c : Candidate) : Assurance.Profile :=
  c.own ++ (p.map (retarget c.subject)).reverse

/-! ## B2 on the two new cases (K1, and T4a under L8) -/

-- guard B2.K1
#guard b2 p0 QA (x3 [r4, r3] []) == true
-- twin: true ==> false
-- guard B2.T4aL8
#guard b2 pAB QA (x3 [r3c] [k3cAbout]) == true
-- twin: true ==> false

/-! ## The facts built from the specification, and lemmas about the specification

These use neither `Candidate.profile` nor `Candidate.facts` (SC checks it). -/

/-- The facts built from the specification. -/
def factsSpec : Assurance.Profile → Candidate → Selection.Facts :=
  factsVia (fun p c => Trial6.profileSpec c.own p c.subject)

theorem spec_retarget (s : String) (r : Assurance.Requirement) :
    ({ r with subject := some (r.subject.getD s) } : Assurance.Requirement) =
      Selection.retarget s r := by
  obtain ⟨claim, required, subject, domain⟩ := r
  cases subject <;> rfl

theorem spec_askedOf (s : String) (p : Assurance.Profile) :
    Trial6.askedOf s p = p.map (Selection.retarget s) := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    have h1 : Trial6.askedOf s (r :: rs) =
        ({ r with subject := some (r.subject.getD s) } : Assurance.Requirement) ::
          Trial6.askedOf s rs := rfl
    rw [h1, ih, spec_retarget, List.map_cons]

theorem spec_profile (own p : Assurance.Profile) (s : String) :
    Trial6.profileSpec own p s = own ++ Trial6.askedOf s p := by
  show own.foldr (fun r acc => r :: acc) (Trial6.askedOf s p) = own ++ Trial6.askedOf s p
  induction own with
  | nil => rfl
  | cons r rs ih =>
    show r :: rs.foldr (fun r acc => r :: acc) (Trial6.askedOf s p) =
      r :: (rs ++ Trial6.askedOf s p)
    rw [ih]

theorem spec_eq_map (own p : Assurance.Profile) (s : String) :
    Trial6.profileSpec own p s = own ++ p.map (Selection.retarget s) := by
  rw [spec_profile, spec_askedOf]

theorem factsSpec_assurance (p : Assurance.Profile) (c : Candidate) :
    (factsSpec p c).assurance =
      Assurance.check c.claims (c.own ++ p.map (Selection.retarget c.subject)) := by
  show Assurance.check c.claims (Trial6.profileSpec c.own p c.subject) = _
  rw [spec_eq_map]

/-! ## Soundness rows Spec-T_j: each of the five holds for the specification's facts -/

theorem Spec_T3x : Stmt3x factsSpec := by
  intro q p c r hr h he
  have hm := (Evidentc.Realization.meets_of_exclusions_nil he).2.2
  rw [factsSpec_assurance] at hm
  exact h (Assurance.check_met_iff.1 hm r (List.mem_append_left _ hr))

theorem Spec_T3m : Stmt3m factsSpec := by
  intro p c hown hp
  rw [factsSpec_assurance]
  apply Assurance.check_met_iff.2
  intro r hr
  rcases List.mem_append.1 hr with ho | hm
  · exact hown r ho
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hm
    exact hp r' hr'

theorem Spec_T4a : Stmt4a factsSpec := by
  intro p c f h
  rw [factsSpec_assurance] at h
  obtain ⟨rfl, -⟩ := Assurance.check_unmet_iff.1 h
  show c.own.filter (fun r => !r.holds c.claims) <+:
    (c.own ++ p.map (Selection.retarget c.subject)).filter (fun r => !r.holds c.claims)
  rw [List.filter_append]
  exact List.prefix_append _ _

theorem Spec_T4b : Stmt4b factsSpec := by
  intro p c f h
  rw [factsSpec_assurance] at h
  obtain ⟨rfl, -⟩ := Assurance.check_unmet_iff.1 h
  show (p.map (Selection.retarget c.subject)).filter (fun r => !r.holds c.claims) <:+
    (c.own ++ p.map (Selection.retarget c.subject)).filter (fun r => !r.holds c.claims)
  rw [List.filter_append]
  exact List.suffix_append _ _

theorem Spec_T8 : Stmt8 factsSpec := by
  intro q p c h
  have hm := (Evidentc.Realization.meets_of_exclusions_nil h).2.2
  rw [factsSpec_assurance] at hm
  apply Assurance.check_met_iff.2
  intro r hr
  exact Assurance.check_met_iff.1 hm r (List.mem_append_left _ hr)

/-! ## COR: the product's profile is the specification's, at E′ -/

theorem COR : ∀ (p : Assurance.Profile) (c : Candidate),
    c.profile p = Trial6.profileSpec c.own p c.subject := fun p c => by
  rw [Evidentc.Realization.Candidate.profile_eq, spec_eq_map]

/-! ## NCOR-k: COR is false under each mutant, on the wrapper copy -/

theorem NCOR_L6 : ¬ ∀ (p : Assurance.Profile) (c : Candidate),
    profileM6 p c = Trial6.profileSpec c.own p c.subject :=
  fun h => absurd (h pAB (x3 [r4] [])) (by decide)

theorem NCOR_L7 : ¬ ∀ (p : Assurance.Profile) (c : Candidate),
    profileM7 p c = Trial6.profileSpec c.own p c.subject :=
  fun h => absurd (h pAB (x3 [r4] [])) (by decide)

theorem NCOR_L8 : ¬ ∀ (p : Assurance.Profile) (c : Candidate),
    profileM8 p c = Trial6.profileSpec c.own p c.subject :=
  fun h => absurd (h p0 (x3 [r3c] [])) (by decide)

theorem NCOR_K1 : ¬ ∀ (p : Assurance.Profile) (c : Candidate),
    profileK1 p c = Trial6.profileSpec c.own p c.subject :=
  fun h => absurd (h p0 (x3 [r4, r3] [])) (by decide)

theorem NCOR_K2 : ¬ ∀ (p : Assurance.Profile) (c : Candidate),
    profileK2 p c = Trial6.profileSpec c.own p c.subject :=
  fun h => absurd (h p0 (x3 [r3c] [])) (by decide)

theorem NCOR_K3 : ¬ ∀ (p : Assurance.Profile) (c : Candidate),
    profileK3 p c = Trial6.profileSpec c.own p c.subject :=
  fun h => absurd (h pAB (x3 [r4] [])) (by decide)

/-! ## P50: each of the five instantiated (19 instances) -/

/-- `k3cAbout` states a subject (the hypothesis of `not_satisfied_of_only_claims_about`, as
trial 5's `D8_P8` writes it). -/
theorem k3cAbout_only_about :
    ∀ k ∈ (x3 [r3c] [k3cAbout]).claims, k.id = r3c.claim → k.subject ≠ none :=
  fun k hk _ => by
    simp only [x3, List.mem_singleton] at hk
    subst hk
    simp [k3cAbout]

theorem P50_T3x_P3b : exclusions QA ((x3 [r3] [k3own]).facts p0) ≠ [] :=
  Evidentc.Realization.Candidate.excluded_of_own_unsatisfied (q := QA) (p := p0)
    (c := x3 [r3] [k3own]) (r := r3) (List.mem_singleton.2 rfl)
    (Assurance.Requirement.not_satisfied_of_no_claim_about (r := r3)
      (s := about "rust" L_split) rfl k3own_not_about)

theorem P50_T3x_P3c_about : exclusions QA ((x3 [r3c] [k3cAbout]).facts p0) ≠ [] :=
  Evidentc.Realization.Candidate.excluded_of_own_unsatisfied (q := QA) (p := p0)
    (c := x3 [r3c] [k3cAbout]) (r := r3c) (List.mem_singleton.2 rfl)
    (Assurance.Requirement.not_satisfied_of_only_claims_about (r := r3c) rfl
      k3cAbout_only_about)

set_option maxRecDepth 8192 in
theorem P50_T3m_P3a : ((x3 [r3] [k3split]).facts p0).assurance = .met :=
  Evidentc.Realization.Candidate.assurance_met_of_satisfied (p := p0) (c := x3 [r3] [k3split])
    (fun r hr => by
      obtain rfl := List.mem_singleton.1 hr
      decide)
    (fun _ hr => (List.not_mem_nil hr).elim)

theorem P50_T3m_P3c_bare : ((x3 [r3c] [k3cBare]).facts p0).assurance = .met :=
  Evidentc.Realization.Candidate.assurance_met_of_satisfied (p := p0) (c := x3 [r3c] [k3cBare])
    (fun r hr => by
      obtain rfl := List.mem_singleton.1 hr
      decide)
    (fun _ hr => (List.not_mem_nil hr).elim)

/-- The candidate of P4's case `mr ma mb`. -/
def c4 (mr ma mb : Bool) : Candidate := x3 [r4] (cs4 mr ma mb)

theorem P50_T4a_ftt : Assurance.failing (c4 false true true).claims (c4 false true true).own <+:
    [r4] :=
  Evidentc.Realization.Candidate.unmet_own_first (p := pAB) (c := c4 false true true)
    (f := [r4]) (by decide)
theorem P50_T4a_tft : Assurance.failing (c4 true false true).claims (c4 true false true).own <+:
    [rA'] :=
  Evidentc.Realization.Candidate.unmet_own_first (p := pAB) (c := c4 true false true)
    (f := [rA']) (by decide)
theorem P50_T4a_ttf : Assurance.failing (c4 true true false).claims (c4 true true false).own <+:
    [rB] :=
  Evidentc.Realization.Candidate.unmet_own_first (p := pAB) (c := c4 true true false)
    (f := [rB]) (by decide)
theorem P50_T4a_fft : Assurance.failing (c4 false false true).claims (c4 false false true).own <+:
    [r4, rA'] :=
  Evidentc.Realization.Candidate.unmet_own_first (p := pAB) (c := c4 false false true)
    (f := [r4, rA']) (by decide)
theorem P50_T4a_ftf : Assurance.failing (c4 false true false).claims (c4 false true false).own <+:
    [r4, rB] :=
  Evidentc.Realization.Candidate.unmet_own_first (p := pAB) (c := c4 false true false)
    (f := [r4, rB]) (by decide)
theorem P50_T4a_tff : Assurance.failing (c4 true false false).claims (c4 true false false).own <+:
    [rA', rB] :=
  Evidentc.Realization.Candidate.unmet_own_first (p := pAB) (c := c4 true false false)
    (f := [rA', rB]) (by decide)
theorem P50_T4a_fff :
    Assurance.failing (c4 false false false).claims (c4 false false false).own <+:
      [r4, rA', rB] :=
  Evidentc.Realization.Candidate.unmet_own_first (p := pAB) (c := c4 false false false)
    (f := [r4, rA', rB]) (by decide)

theorem P50_T4b_ftt : Assurance.failing (c4 false true true).claims
    (pAB.map (Selection.retarget (c4 false true true).subject)) <:+ [r4] :=
  Evidentc.Realization.Candidate.unmet_profile_last (p := pAB) (c := c4 false true true)
    (f := [r4]) (by decide)
theorem P50_T4b_tft : Assurance.failing (c4 true false true).claims
    (pAB.map (Selection.retarget (c4 true false true).subject)) <:+ [rA'] :=
  Evidentc.Realization.Candidate.unmet_profile_last (p := pAB) (c := c4 true false true)
    (f := [rA']) (by decide)
theorem P50_T4b_ttf : Assurance.failing (c4 true true false).claims
    (pAB.map (Selection.retarget (c4 true true false).subject)) <:+ [rB] :=
  Evidentc.Realization.Candidate.unmet_profile_last (p := pAB) (c := c4 true true false)
    (f := [rB]) (by decide)
theorem P50_T4b_fft : Assurance.failing (c4 false false true).claims
    (pAB.map (Selection.retarget (c4 false false true).subject)) <:+ [r4, rA'] :=
  Evidentc.Realization.Candidate.unmet_profile_last (p := pAB) (c := c4 false false true)
    (f := [r4, rA']) (by decide)
theorem P50_T4b_ftf : Assurance.failing (c4 false true false).claims
    (pAB.map (Selection.retarget (c4 false true false).subject)) <:+ [r4, rB] :=
  Evidentc.Realization.Candidate.unmet_profile_last (p := pAB) (c := c4 false true false)
    (f := [r4, rB]) (by decide)
theorem P50_T4b_tff : Assurance.failing (c4 true false false).claims
    (pAB.map (Selection.retarget (c4 true false false).subject)) <:+ [rA', rB] :=
  Evidentc.Realization.Candidate.unmet_profile_last (p := pAB) (c := c4 true false false)
    (f := [rA', rB]) (by decide)
theorem P50_T4b_fff : Assurance.failing (c4 false false false).claims
    (pAB.map (Selection.retarget (c4 false false false).subject)) <:+ [r4, rA', rB] :=
  Evidentc.Realization.Candidate.unmet_profile_last (p := pAB) (c := c4 false false false)
    (f := [r4, rA', rB]) (by decide)

set_option maxRecDepth 8192 in
theorem P50_T8_P8c :
    Assurance.check (x3 [r3] [k3split]).claims (x3 [r3] [k3split]).own = .met :=
  Evidentc.Realization.Candidate.own_met_of_exclusions_nil (q := QA) (p := p0)
    (c := x3 [r3] [k3split]) (by decide)

/-! ## The negation theorems of the critical pairs -/

theorem N6_P3x : ¬ Stmt3x (factsVia profileM6) := fun h =>
  h (q := QA) (p := p0) (c := x3 [r3] [k3own]) (r := r3) (List.mem_singleton.2 rfl)
    (Assurance.Requirement.not_satisfied_of_no_claim_about (r := r3)
      (s := about "rust" L_split) rfl k3own_not_about)
    (by decide)

theorem N6_P4 : ¬ Stmt4a (factsVia profileM6) := fun h => by
  have h1 := h (p := pAB) (c := x3 [r4] []) (f := [rA', rB]) (by decide)
  exact absurd h1 (by decide)

theorem N6_P8 : ¬ Stmt8 (factsVia profileM6) := fun h => by
  have hmet := h (q := QA) (p := p0) (c := x3 [r3] [k3own]) (by decide)
  exact Assurance.Requirement.not_satisfied_of_no_claim_about (r := r3)
    (s := about "rust" L_split) rfl k3own_not_about
    (Assurance.check_met_iff.1 hmet _ (List.mem_singleton.2 rfl))

theorem N7_P4a : ¬ Stmt4a (factsVia profileM7) := fun h => by
  have h1 := h (p := pAB) (c := x3 [r4] []) (f := [rA', rB, r4]) (by decide)
  exact absurd h1 (by decide)

theorem N7_P4b : ¬ Stmt4b (factsVia profileM7) := fun h => by
  have h1 := h (p := pAB) (c := x3 [r4] []) (f := [rA', rB, r4]) (by decide)
  exact absurd h1 (by decide)

theorem N8_P3c_about : ¬ Stmt3x (factsVia profileM8) := fun h =>
  h (q := QA) (p := p0) (c := x3 [r3c] [k3cAbout]) (r := r3c) (List.mem_singleton.2 rfl)
    (Assurance.Requirement.not_satisfied_of_only_claims_about (r := r3c) rfl
      k3cAbout_only_about)
    (by decide)

theorem N8_P3c_bare : ¬ Stmt3m (factsVia profileM8) := fun h => by
  have h1 := h (p := p0) (c := x3 [r3c] [k3cBare])
    (fun r hr => by
      obtain rfl := List.mem_singleton.1 hr
      decide)
    (fun _ hr => (List.not_mem_nil hr).elim)
  exact absurd h1 (by decide)

theorem N8_P8 : ¬ Stmt8 (factsVia profileM8) := fun h => by
  have hmet := h (q := QA) (p := p0) (c := x3 [r3c] [k3cAbout]) (by decide)
  exact Assurance.Requirement.not_satisfied_of_only_claims_about (r := r3c) rfl
    k3cAbout_only_about (Assurance.check_met_iff.1 hmet _ (List.mem_singleton.2 rfl))

/-! ## Descriptive negation theorems: T4a under L8 (no pair), and the held-out mutants -/

theorem N8_T4a : ¬ Stmt4a (factsVia profileM8) := fun h => by
  have h1 := h (p := pAB) (c := x3 [r3c] [k3cAbout]) (f := [rA', rB]) (by decide)
  exact absurd h1 (by decide)

set_option maxRecDepth 8192 in
theorem NK1_T4a : ¬ Stmt4a (factsVia profileK1) := fun h => by
  have h1 := h (p := p0) (c := x3 [r4, r3] []) (f := [r3, r4]) (by decide)
  exact absurd h1 (by decide)

theorem NK2_T3x : ¬ Stmt3x (factsVia profileK2) := fun h =>
  h (q := QA) (p := p0) (c := x3 [r3c] [k3cAbout]) (r := r3c) (List.mem_singleton.2 rfl)
    (Assurance.Requirement.not_satisfied_of_only_claims_about (r := r3c) rfl
      k3cAbout_only_about)
    (by decide)

theorem NK2_T8 : ¬ Stmt8 (factsVia profileK2) := fun h => by
  have hmet := h (q := QA) (p := p0) (c := x3 [r3c] [k3cAbout]) (by decide)
  exact Assurance.Requirement.not_satisfied_of_only_claims_about (r := r3c) rfl
    k3cAbout_only_about (Assurance.check_met_iff.1 hmet _ (List.mem_singleton.2 rfl))

theorem NK2_T4a : ¬ Stmt4a (factsVia profileK2) := fun h => by
  have h1 := h (p := pAB) (c := x3 [r3c] [k3cAbout]) (f := [rA', rB]) (by decide)
  exact absurd h1 (by decide)

/-! ## Selectivity: each property holds for a profile whose value differs from the
specification's -/

theorem Sel_T3x : Stmt3x (factsVia profileM7) := by
  intro q p c r hr h he
  have hm := (Evidentc.Realization.meets_of_exclusions_nil he).2.2
  change Assurance.check c.claims (p.map (retarget c.subject) ++ c.own) = .met at hm
  exact h (Assurance.check_met_iff.1 hm r (List.mem_append_right _ hr))

theorem Sel_T3x_differs :
    profileM7 pAB (x3 [r4] []) ≠
      Trial6.profileSpec (x3 [r4] []).own pAB (x3 [r4] []).subject := by
  decide

theorem Sel_T3m_M6 : Stmt3m (factsVia profileM6) := by
  intro p c _ hp
  change Assurance.check c.claims (p.map (retarget c.subject)) = .met
  apply Assurance.check_met_iff.2
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
  exact hp r' hr'

theorem Sel_T3m_M6_differs :
    profileM6 p0 (x3 [r3] []) ≠ Trial6.profileSpec (x3 [r3] []).own p0 (x3 [r3] []).subject := by
  decide

theorem Sel_T3m_M7 : Stmt3m (factsVia profileM7) := by
  intro p c hown hp
  change Assurance.check c.claims (p.map (retarget c.subject) ++ c.own) = .met
  apply Assurance.check_met_iff.2
  intro r hr
  rcases List.mem_append.1 hr with hm | ho
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hm
    exact hp r' hr'
  · exact hown r ho

theorem Sel_T3m_M7_differs :
    profileM7 pAB (x3 [r4] []) ≠
      Trial6.profileSpec (x3 [r4] []).own pAB (x3 [r4] []).subject := by
  decide

theorem Sel_T4a : Stmt4a (factsVia profileX1) := by
  intro p c f h
  change Assurance.check c.claims (c.own ++ (p.map (retarget c.subject)).reverse) = .unmet f at h
  obtain ⟨rfl, -⟩ := Assurance.check_unmet_iff.1 h
  show c.own.filter (fun r => !r.holds c.claims) <+:
    (c.own ++ (p.map (retarget c.subject)).reverse).filter (fun r => !r.holds c.claims)
  rw [List.filter_append]
  exact List.prefix_append _ _

theorem Sel_T4a_differs :
    profileX1 pAB (x3 [r4] []) ≠
      Trial6.profileSpec (x3 [r4] []).own pAB (x3 [r4] []).subject := by
  decide

theorem Sel_T4b : Stmt4b (factsVia profileM6) := by
  intro p c f h
  change Assurance.check c.claims (p.map (retarget c.subject)) = .unmet f at h
  obtain ⟨rfl, -⟩ := Assurance.check_unmet_iff.1 h
  exact List.suffix_refl _

theorem Sel_T4b_differs :
    profileM6 p0 (x3 [r3] []) ≠ Trial6.profileSpec (x3 [r3] []).own p0 (x3 [r3] []).subject := by
  decide

theorem Sel_T8 : Stmt8 (factsVia profileM7) := by
  intro q p c h
  have hm := (Evidentc.Realization.meets_of_exclusions_nil h).2.2
  change Assurance.check c.claims (p.map (retarget c.subject) ++ c.own) = .met at hm
  apply Assurance.check_met_iff.2
  intro r hr
  exact Assurance.check_met_iff.1 hm r (List.mem_append_right _ hr)

theorem Sel_T8_differs :
    profileM7 pAB (x3 [r4] []) ≠
      Trial6.profileSpec (x3 [r4] []).own pAB (x3 [r4] []).subject := by
  decide

/-! ## The negative control of selectivity: `StmtEq` -/

/-- The facts-level statement that `F` is the specification. -/
def StmtEq (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ p c, (F p c).assurance = Assurance.check c.claims (Trial6.profileSpec c.own p c.subject)

theorem StmtEq_product : StmtEq (fun p c => c.facts p) := by
  intro p c
  show Assurance.check c.claims (c.profile p) = _
  rw [COR]

theorem NStmtEq_X1 : ¬ StmtEq (factsVia profileX1) :=
  fun h => absurd (h pAB (x3 [r4] [])) (by decide)

theorem NStmtEq_M6 : ¬ StmtEq (factsVia profileM6) :=
  fun h => absurd (h pAB (x3 [r4] [])) (by decide)

theorem NStmtEq_M7 : ¬ StmtEq (factsVia profileM7) :=
  fun h => absurd (h pAB (x3 [r4] [])) (by decide)

end OfferTrial
