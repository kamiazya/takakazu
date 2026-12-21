import OfferTrial.S
import OfferTrial.T5Cands
import Evidentc.Realization.SelectControls

/-!
# Trial 5 at E (`eb2b02f`): P8's single cases, P40, P41(ii)'s tie, and the scratch controls

Built at E only, together with trial 4's `OfferTrial/S.lean` (P2(a), P2(b), P3 to P9, unchanged),
which this module imports. Every `#guard` is preceded by `-- guard <id>` and followed by
`-- twin: <old> ==> <new>` (trial 4's `tools/twins.py`). The theorems are checked by the kernel;
`check.sh` prints their axioms.

The names follow PREREGISTRATION.md, "Scratch controls that let the library build (W, D)" and
Amendment 1: `factsVia`, `profileM6`, `profileM7`, `profileM8`, `p8`, `OwnFirstAsWritten`,
`OwnMet`, the bridges B1 and B2, the discrimination theorems D0, D0-P8, D6, D7, D8, D6-P8, D8-P8,
the negation theorem N6-P3, and the F2 theorems of rule F (not counted). The bodies of
`profileM6`, `profileM7` and `profileM8` are compared byte for byte with the replacements of
L6, L7 and L8 by `check.sh` (identity check): keep each on the line after its `:=`.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evident.Computation.Quality (Metric)
open Evidentc.Realization.Selection (Candidate Record Decision Exclusion Step retarget)

/-! ## P41(ii): the candidates printed at main are `Fixture`'s -/

theorem P41_cD_same : T5.cD = cD := rfl
theorem P41_cS_same : T5.cS = cS := rfl
theorem P41_cF_same : T5.cF = cF := rfl

/-! ## The wrapper definitions (scratch controls W and D) -/

/-- The text of `Candidate.facts` with `c.profile p` replaced by `prof p c`. -/
def factsVia (prof : Assurance.Profile → Candidate → Assurance.Profile) (p : Assurance.Profile)
    (c : Candidate) : Selection.Facts :=
  { name := c.name, values := c.values, assurance := Assurance.check c.claims (prof p c) }

/-- L6's profile. -/
def profileM6 (p : Assurance.Profile) (c : Candidate) : Assurance.Profile :=
  p.map (retarget c.subject)

/-- L7's profile. -/
def profileM7 (p : Assurance.Profile) (c : Candidate) : Assurance.Profile :=
  p.map (retarget c.subject) ++ c.own

/-- L8's profile. -/
def profileM8 (p : Assurance.Profile) (c : Candidate) : Assurance.Profile :=
  c.own.map (retarget c.subject) ++ p.map (retarget c.subject)

/-! ## B1: the wrapper with the product's profile is the product's `Candidate.facts` -/

theorem B1 : ∀ p c, factsVia (fun p c => c.profile p) p c = c.facts p := fun _ _ => rfl

/-! ## The claims of P4's cases, as trial 4's `p4` writes them -/

def cs4 (mr ma mb : Bool) : List Assurance.Claim :=
  (if mr then [k4r] else []) ++ (if ma then [k4A] else []) ++ (if mb then [k4B] else [])

/-! ## B2: the record of `selectWith` on one candidate is the reasons of `exclusions` -/

/-- The reasons that `selectWith` records for `c`, alone, equal `exclusions q (c.facts p)`, and
the decision is `refused` exactly when they are not empty. -/
def b2 (p : Assurance.Profile) (q : Quality.Requirement) (c : Candidate) : Bool :=
  let r := selectWith p q [c]
  ((r.excluded.lookup c.name).getD [] == exclusions q (c.facts p)) &&
    ((r.decision == .refused) == !(exclusions q (c.facts p)).isEmpty)

-- guard B2.P3a
#guard b2 p0 QA (x3 [r3] [k3split]) == true
-- twin: true ==> false
-- guard B2.P3b
#guard b2 p0 QA (x3 [r3] [k3own]) == true
-- twin: true ==> false
-- guard B2.P3c.about
#guard b2 p0 QA (x3 [r3c] [k3cAbout]) == true
-- twin: true ==> false
-- guard B2.P3c.bare
#guard b2 p0 QA (x3 [r3c] [k3cBare]) == true
-- twin: true ==> false
-- guard B2.P4.ttt
#guard b2 pAB QA (x3 [r4] (cs4 true true true)) == true
-- twin: true ==> false
-- guard B2.P4.ftt
#guard b2 pAB QA (x3 [r4] (cs4 false true true)) == true
-- twin: true ==> false
-- guard B2.P4.tft
#guard b2 pAB QA (x3 [r4] (cs4 true false true)) == true
-- twin: true ==> false
-- guard B2.P4.ttf
#guard b2 pAB QA (x3 [r4] (cs4 true true false)) == true
-- twin: true ==> false
-- guard B2.P4.fft
#guard b2 pAB QA (x3 [r4] (cs4 false false true)) == true
-- twin: true ==> false
-- guard B2.P4.ftf
#guard b2 pAB QA (x3 [r4] (cs4 false true false)) == true
-- twin: true ==> false
-- guard B2.P4.tff
#guard b2 pAB QA (x3 [r4] (cs4 true false false)) == true
-- twin: true ==> false
-- guard B2.P4.fff
#guard b2 pAB QA (x3 [r4] (cs4 false false false)) == true
-- twin: true ==> false
-- guard B2.P8a
#guard b2 p0 QA (x3 [r3] [k3own]) == true
-- twin: true ==> false
-- guard B2.P8b
#guard b2 p0 QA (x3 [r3c] [k3cAbout]) == true
-- twin: true ==> false
-- guard B2.P8c
#guard b2 p0 QA (x3 [r3] [k3split]) == true
-- twin: true ==> false

/-! ## P8: the countable single cases -/

/-- P8's single-case form: a candidate without a reason to exclude it, under `prof`, satisfies
each of its own requirements. -/
def p8 (prof : Assurance.Profile → Candidate → Assurance.Profile) (p : Assurance.Profile)
    (q : Quality.Requirement) (c : Candidate) : Bool :=
  decide ((exclusions q (factsVia prof p c)).isEmpty → Assurance.check c.claims c.own == .met)

-- guard P8.a
#guard p8 (fun p c => c.profile p) p0 QA (x3 [r3] [k3own]) == true
-- twin: true ==> false
-- guard P8.b
#guard p8 (fun p c => c.profile p) p0 QA (x3 [r3c] [k3cAbout]) == true
-- twin: true ==> false
-- guard P8.c
#guard p8 (fun p c => c.profile p) p0 QA (x3 [r3] [k3split]) == true
-- twin: true ==> false

/-! ## The registered expected values, as checks of the reasons under a profile (W controls)

Each entry is a registered expected value of P3, P4 or P8, written as a check of the reasons
`exclusions q (factsVia prof p c)` of the one candidate: for a decision `refused` (P3(b),
P3(c) about) the reasons are not empty, for `chosen` (P3(a), P3(c) bare) they are empty (B2). With
`prof` the product's profile, each holds exactly when its guard holds (B1, B2). `mains/T5W.lean`
evaluates them under `profileM6`, `profileM7` and `profileM8`. -/

def reasonsVia (prof : Assurance.Profile → Candidate → Assurance.Profile) (p : Assurance.Profile)
    (q : Quality.Requirement) (c : Candidate) : List Exclusion :=
  exclusions q (factsVia prof p c)

def p4Via (prof : Assurance.Profile → Candidate → Assurance.Profile) (mr ma mb : Bool) :
    List Exclusion :=
  reasonsVia prof pAB QA (x3 [r4] (cs4 mr ma mb))

def expectations : List (String × ((Assurance.Profile → Candidate → Assurance.Profile) → Bool)) :=
  [("P3.a", fun prof => reasonsVia prof p0 QA (x3 [r3] [k3split]) == []),
   ("P3.b", fun prof => reasonsVia prof p0 QA (x3 [r3] [k3own]) == [.unmetAssurance [r3]]),
   ("P3.c.about", fun prof => !(reasonsVia prof p0 QA (x3 [r3c] [k3cAbout])).isEmpty),
   ("P3.c.bare", fun prof => (reasonsVia prof p0 QA (x3 [r3c] [k3cBare])).isEmpty),
   ("P4.ttt", fun prof => p4Via prof true true true == []),
   ("P4.ftt", fun prof => p4Via prof false true true == [.unmetAssurance [r4]]),
   ("P4.tft", fun prof => p4Via prof true false true == [.unmetAssurance [rA']]),
   ("P4.ttf", fun prof => p4Via prof true true false == [.unmetAssurance [rB]]),
   ("P4.fft", fun prof => p4Via prof false false true == [.unmetAssurance [r4, rA']]),
   ("P4.ftf", fun prof => p4Via prof false true false == [.unmetAssurance [r4, rB]]),
   ("P4.tff", fun prof => p4Via prof true false false == [.unmetAssurance [rA', rB]]),
   ("P4.fff", fun prof => p4Via prof false false false == [.unmetAssurance [r4, rA', rB]]),
   ("P8.a", fun prof => p8 prof p0 QA (x3 [r3] [k3own])),
   ("P8.b", fun prof => p8 prof p0 QA (x3 [r3c] [k3cAbout])),
   ("P8.c", fun prof => p8 prof p0 QA (x3 [r3] [k3split]))]

/-! ## Discrimination theorems -/

/-- The own requirements come first in the profile asked, exactly as written. -/
def OwnFirstAsWritten (prof : Assurance.Profile → Candidate → Assurance.Profile) : Prop :=
  ∀ p c, c.own <+: prof p c

/-- A candidate without a reason to exclude it satisfies each of its own requirements. -/
def OwnMet (prof : Assurance.Profile → Candidate → Assurance.Profile) : Prop :=
  ∀ p q c, (exclusions q (factsVia prof p c)).isEmpty → Assurance.check c.claims c.own = .met

theorem D0 : OwnFirstAsWritten (fun p c => c.profile p) := fun p c => by
  show c.own <+: c.profile p
  rw [Evidentc.Realization.Candidate.profile_eq]
  exact List.prefix_append _ _

theorem D0_P8 : OwnMet (fun p c => c.profile p) := fun p q c h => by
  have he : exclusions q (c.facts p) = [] := List.isEmpty_iff.1 h
  have hmet := (Evidentc.Realization.Candidate.meets_of_exclusions_nil he).2.2
  refine Assurance.check_met_iff.2 fun r hr => Assurance.check_met_iff.1 hmet r ?_
  rw [Evidentc.Realization.Candidate.profile_eq]
  exact List.mem_append_left _ hr

theorem D6 : ¬ OwnFirstAsWritten profileM6 := fun h => by
  have h1 := h [] (x3 [r3] [])
  simp [profileM6, x3] at h1

theorem D7 : ¬ OwnFirstAsWritten profileM7 := fun h => by
  have h1 := h pA (x3 [r3] [])
  simp [profileM7, x3, pA, rA, r3, ownReq, retarget] at h1

theorem D8 : ¬ OwnFirstAsWritten profileM8 := fun h => by
  have h1 := h [] (x3 [r3c] [])
  simp [profileM8, x3, r3c, retarget] at h1

/-- `k3own` is not about `rust: L_split` (the hypothesis of P3(b), as trial 4's proof writes it). -/
theorem k3own_not_about :
    ∀ k ∈ (x3 [r3] [k3own]).claims, k.id = r3.claim → k.subject ≠ some (about "rust" L_split) :=
  fun k hk _ => by
    simp only [x3, List.mem_singleton] at hk
    subst hk
    simp [k3own, issued, claimAt, about, L_direct, L_split]

theorem D6_P8 : ¬ OwnMet profileM6 := fun h => by
  have hmet := h p0 QA (x3 [r3] [k3own]) rfl
  exact Assurance.Requirement.not_satisfied_of_no_claim_about (r := r3)
    (s := about "rust" L_split) rfl k3own_not_about
    (Assurance.check_met_iff.1 hmet _ (List.mem_singleton.2 rfl))

theorem D8_P8 : ¬ OwnMet profileM8 := fun h => by
  have hmet := h p0 QA (x3 [r3c] [k3cAbout]) (by decide)
  exact Assurance.Requirement.not_satisfied_of_only_claims_about (r := r3c) rfl
    (fun k hk _ => by
      simp only [x3, List.mem_singleton] at hk
      subst hk
      simp [k3cAbout])
    (Assurance.check_met_iff.1 hmet _ (List.mem_singleton.2 rfl))

/-! ## N6-P3 (Amendment 1): the statement of `excluded_of_no_own_claim_about` is false under L6

The statement of `Candidate.excluded_of_no_own_claim_about` at E, with `factsVia profileM6` in
place of `c.facts p`, is false at `c = x3 [r3] [k3own]`, `r = r3`, `s = about "rust" L_split`,
`p = []`, `q = QA`. -/

theorem N6_P3 :
    ¬ ∀ (p : Assurance.Profile) (q : Quality.Requirement) {c : Candidate}
        {r : Assurance.Requirement}, r ∈ c.own → ∀ {s : String}, r.subject = some s →
        (∀ k ∈ c.claims, k.id = r.claim → k.subject ≠ some s) →
        exclusions q (factsVia profileM6 p c) ≠ [] := fun h =>
  h [] QA (c := x3 [r3] [k3own]) (r := r3) (List.mem_singleton.2 rfl)
    (s := about "rust" L_split) rfl k3own_not_about rfl

/-! ## F2 theorems (rule F, post hoc, not counted): `Candidate.profile_eq` is false under each
mutant definition -/

theorem F2_6 :
    ¬ ∀ p c, profileM6 p c = c.own ++ p.map (Selection.retarget c.subject) := fun h => by
  have h1 := h [] (x3 [r3] [])
  simp [profileM6, x3] at h1

theorem F2_7 :
    ¬ ∀ p c, profileM7 p c = c.own ++ p.map (Selection.retarget c.subject) := fun h => by
  have h1 := h pA (x3 [r3] [])
  simp [profileM7, x3, pA, rA, r3, ownReq, retarget] at h1

theorem F2_8 :
    ¬ ∀ p c, profileM8 p c = c.own ++ p.map (Selection.retarget c.subject) := fun h => by
  have h1 := h [] (x3 [r3c] [])
  simp [profileM8, x3, r3c, retarget] at h1

/-! ## P40: each restated theorem keeps its old guarantee for the inputs it was about -/

/-- The statement of `Candidate.facts_claims_perm` at main, for candidates without own
requirements, from the restated theorem. -/
theorem P40_facts_claims_perm {p : Assurance.Profile} {c c' : Candidate} (h0 : c.own = [])
    (h0' : c'.own = []) (hn : c.name = c'.name) (hs : c.subject = c'.subject)
    (hv : c.values = c'.values) (hc : c.claims.Perm c'.claims) :
    c.facts p = c'.facts p :=
  Evidentc.Realization.Candidate.facts_claims_perm hn hs hv (h0.trans h0'.symm) hc

/-- The statement of `selectWith_claims_perm` at main, for `f` and `ks` without own
requirements, from the restated theorem. -/
theorem P40_selectWith_claims_perm {p : Assurance.Profile} {q : Quality.Requirement}
    {ks : List Candidate} (f : Candidate → Candidate)
    (h0 : ∀ c ∈ ks, c.own = [] ∧ (f c).own = [])
    (h : ∀ c ∈ ks, (f c).name = c.name ∧ (f c).subject = c.subject ∧
      (f c).values = c.values ∧ (f c).claims.Perm c.claims) :
    selectWith p q (ks.map f) = selectWith p q ks :=
  selectWith_claims_perm f fun c hc =>
    ⟨(h c hc).1, (h c hc).2.1, (h c hc).2.2.1, (h0 c hc).2.trans (h0 c hc).1.symm,
      (h c hc).2.2.2⟩

/-- The statement of `SelectControls.realizesAbout_as_written` at main, for a candidate
without own requirements, from the restated theorem. -/
theorem P40_realizesAbout_as_written (c : Candidate) (h : c.own = []) :
    c.profile SelectControls.realizesAbout = SelectControls.realizesAbout :=
  SelectControls.realizesAbout_as_written c h

end OfferTrial
