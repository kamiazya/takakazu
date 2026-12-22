import OfferTrial.T6

/-!
# K3 (`c.own ++ c.own ++ p.map (retarget c.subject)`) against E′, independently of the trial

Run with the trial package of `ad89026` on top of E′ (`b64ae72`), as `lake env lean`. Nothing
here is part of the trial; it uses the trial's wrapper `factsVia`, `profileK3`, the `Stmt_j`
and the cases of trial 4, and E′'s library. No `sorry`, no `native_decide`, no axiom.

* `selectWithVia F` is the text of `selectWith` with `Candidate.facts` replaced by `F` (so
  `selectWithVia (factsVia profileK3)` is what `selectWith` becomes under the library mutation
  K3, as `factsVia profileK3` is what `Candidate.facts` becomes). The private `select` of
  `Select.lean` is reached by its kernel name with the term elaborator `priv%`.
-/

namespace K3Check
open Lean Elab Term in
/-- The private constant `n` of `Evidentc.Realization.Select`, by its kernel name. -/
elab "priv% " id:ident : term => do
  let n := Name.num (`_private ++ `Evidentc.Realization.Select) 0 ++ id.getId
  unless (← getEnv).contains n do throwError "no private constant {n}"
  mkConstWithLevelParams n

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Selection (Candidate Facts Record Decision Exclusion retarget)
open OfferTrial (factsVia profileK3 Stmt3x Stmt3m Stmt4a Stmt4b Stmt8)

/-! ## 0. Lemmas on `Assurance` (no `Select` in them) -/

theorem failing_append (cs : List Assurance.Claim) (a b : Assurance.Profile) :
    Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  List.filter_append ..

/-- Duplicating a block does not change whether `check` is `met`. -/
theorem check_dup_met_iff (cs : List Assurance.Claim) (o P : Assurance.Profile) :
    Assurance.check cs (o ++ o ++ P) = .met ↔ Assurance.check cs (o ++ P) = .met := by
  rw [Assurance.check_met_iff, Assurance.check_met_iff]
  constructor
  · intro h r hr
    rcases List.mem_append.1 hr with ho | hp
    · exact h r (List.mem_append_left _ (List.mem_append_left _ ho))
    · exact h r (List.mem_append_right _ hp)
  · intro h r hr
    rcases List.mem_append.1 hr with hoo | hp
    · rcases List.mem_append.1 hoo with ho | ho
      · exact h r (List.mem_append_left _ ho)
      · exact h r (List.mem_append_left _ ho)
    · exact h r (List.mem_append_right _ hp)

/-- The failing list under duplication: the failing own block once more, in front. -/
theorem failing_dup (cs : List Assurance.Claim) (o P : Assurance.Profile) :
    Assurance.failing cs (o ++ o ++ P) =
      Assurance.failing cs o ++ Assurance.failing cs (o ++ P) := by
  rw [failing_append, failing_append, failing_append, List.append_assoc]

/-! ## 1. K3's facts are E′'s facts of the candidate with its own requirements doubled -/

/-- The candidate with `own` written twice. Name, subject, values and claims unchanged. -/
def dbl (c : Candidate) : Candidate := { c with own := c.own ++ c.own }

theorem factsK3_eq (p : Assurance.Profile) (c : Candidate) :
    factsVia profileK3 p c = (dbl c).facts p := rfl

theorem factsK3_assurance (p : Assurance.Profile) (c : Candidate) :
    (factsVia profileK3 p c).assurance =
      Assurance.check c.claims (c.own ++ c.own ++ p.map (retarget c.subject)) := rfl

theorem factsE_assurance (p : Assurance.Profile) (c : Candidate) :
    (c.facts p).assurance = Assurance.check c.claims (c.own ++ p.map (retarget c.subject)) := rfl

theorem factsK3_met_iff (p : Assurance.Profile) (c : Candidate) :
    (factsVia profileK3 p c).assurance = .met ↔ (c.facts p).assurance = .met := by
  rw [factsK3_assurance, factsE_assurance]
  exact check_dup_met_iff ..

/-! ## 2. Exclusions: same emptiness; reasons related by `dupOwn` -/

/-- What K3 does to one reason of a candidate `c`: an assurance reason gets the failing own
requirements once more, in front; other reasons are unchanged. -/
def dupOwn (c : Candidate) : Exclusion → Exclusion
  | .unmetAssurance f => .unmetAssurance (Assurance.failing c.claims c.own ++ f)
  | e => e

theorem exclusions_eq_nil_iff {q : Quality.Requirement} {f : Facts} :
    exclusions q f = [] ↔
      ambiguities f = [] ∧ hardExclusions q f = [] ∧ assuranceExclusions f = [] := by
  unfold exclusions
  cases ha : ambiguities f with
  | nil =>
    cases hh : hardExclusions q f with
    | nil => simp
    | cons x xs => simp
  | cons x xs => simp

theorem ambiguities_values {f g : Facts} (h : f.values = g.values) :
    ambiguities f = ambiguities g := by
  simp only [ambiguities, h]

theorem hardExclusions_values {q : Quality.Requirement} {f g : Facts} (h : f.values = g.values) :
    hardExclusions q f = hardExclusions q g := by
  simp only [hardExclusions, Selection.Facts.value?, h]

/-- **Accept/reject is preserved per candidate.** -/
theorem exclusionsK3_eq_nil_iff (q : Quality.Requirement) (p : Assurance.Profile)
    (c : Candidate) :
    exclusions q (factsVia profileK3 p c) = [] ↔ exclusions q (c.facts p) = [] := by
  rw [exclusions_eq_nil_iff, exclusions_eq_nil_iff,
    ambiguities_values (f := factsVia profileK3 p c) (g := c.facts p) rfl,
    hardExclusions_values (f := factsVia profileK3 p c) (g := c.facts p) rfl,
    assuranceExclusions_eq_nil_iff, assuranceExclusions_eq_nil_iff, factsK3_met_iff]

/-- A candidate without a reason has the same facts under K3 and E′. -/
theorem factsK3_eq_of_nil {q : Quality.Requirement} {p : Assurance.Profile} {c : Candidate}
    (h : exclusions q (c.facts p) = []) : factsVia profileK3 p c = c.facts p := by
  have hf := (meets_of_exclusions_nil h).2.2
  have hg := (factsK3_met_iff p c).2 hf
  change Facts.mk c.name c.values (factsVia profileK3 p c).assurance =
    Facts.mk c.name c.values (c.facts p).assurance
  rw [hf, hg]

theorem map_dupOwn_ambiguities (c : Candidate) (f : Facts) :
    (ambiguities f).map (dupOwn c) = ambiguities f := by
  simp only [ambiguities, List.map_map]
  rfl

theorem map_dupOwn_hard (c : Candidate) (q : Quality.Requirement) (f : Facts) :
    (hardExclusions q f).map (dupOwn c) = hardExclusions q f := by
  simp only [hardExclusions, List.map_filterMap]
  congr 1
  funext b
  cases f.value? b.metric with
  | none => rfl
  | some v => by_cases hv : b.admits v <;> simp [hv, dupOwn]

/-- **The reasons under K3, exactly.** They are E′'s, with every assurance reason carrying the
failing own requirements once more, in front. -/
theorem exclusionsK3 (q : Quality.Requirement) (p : Assurance.Profile) (c : Candidate) :
    exclusions q (factsVia profileK3 p c) = (exclusions q (c.facts p)).map (dupOwn c) := by
  have ha := ambiguities_values (f := factsVia profileK3 p c) (g := c.facts p) rfl
  have hh := hardExclusions_values (q := q) (f := factsVia profileK3 p c) (g := c.facts p) rfl
  unfold exclusions
  rw [ha, hh]
  cases hA : ambiguities (c.facts p) with
  | cons x xs =>
    simp only [hA]
    rw [← hA, map_dupOwn_ambiguities]
  | nil =>
    simp only [hA]
    cases hH : hardExclusions q (c.facts p) with
    | cons x xs =>
      simp only [hH]
      rw [← hH, map_dupOwn_hard]
    | nil =>
      simp only [hH]
      show assuranceExclusions (factsVia profileK3 p c) =
        (assuranceExclusions (c.facts p)).map (dupOwn c)
      unfold assuranceExclusions
      rw [factsK3_assurance, factsE_assurance]
      cases hE : Assurance.check c.claims (c.own ++ p.map (retarget c.subject)) with
      | met =>
        rw [(check_dup_met_iff ..).2 hE]
        rfl
      | unmet F =>
        obtain ⟨hF, hne⟩ := Assurance.check_unmet_iff.1 hE
        have hK : Assurance.check c.claims (c.own ++ c.own ++ p.map (retarget c.subject)) =
            .unmet (Assurance.failing c.claims c.own ++ F) := by
          refine Assurance.check_unmet_iff.2 ⟨?_, ?_⟩
          · rw [failing_dup, ← hF]
          · intro h
            exact hne (List.append_eq_nil_iff.1 h).2
        rw [hK]
        rfl

/-- The number of reasons per candidate is preserved. -/
theorem exclusionsK3_length (q : Quality.Requirement) (p : Assurance.Profile) (c : Candidate) :
    (exclusions q (factsVia profileK3 p c)).length = (exclusions q (c.facts p)).length := by
  rw [exclusionsK3, List.length_map]

/-- When every own requirement is satisfied, the reasons are equal. -/
theorem exclusionsK3_of_own_met {q : Quality.Requirement} {p : Assurance.Profile} {c : Candidate}
    (h : Assurance.failing c.claims c.own = []) :
    exclusions q (factsVia profileK3 p c) = exclusions q (c.facts p) := by
  rw [exclusionsK3]
  conv => rhs; rw [← List.map_id (exclusions q (c.facts p))]
  congr 1
  funext e
  cases e <;> simp [dupOwn, h]

/-! ## 3. `selectWith` under K3 -/

/-- The text of `selectWith` with `Candidate.facts` replaced by `F`. -/
def selectWithVia (F : Assurance.Profile → Candidate → Facts) (p : Assurance.Profile)
    (q : Quality.Requirement) (cs : List Candidate) : Record :=
  if (cs.map (·.name)).Nodup ∧ ¬ (cs.map (·.subject)).Nodup then
    { profile := some p, considered := sortNames (cs.map (·.name)), excluded := [],
      comparison := [],
      decision := .duplicateSubjects (repeated (sortNames (cs.map (·.subject)))) }
  else { (priv% Evidentc.Realization.select) q (cs.map (F p)) with profile := some p }

/-- The copy is the product's `selectWith` at the product's facts (as trial 5's B1). -/
theorem selectWithVia_product : selectWithVia (fun p c => c.facts p) = selectWith := rfl

/-- **K3's selection is E′'s selection of the doubled candidates.** -/
theorem selectWithK3_eq (p : Assurance.Profile) (q : Quality.Requirement) (ks : List Candidate) :
    selectWithVia (factsVia profileK3) p q ks = selectWith p q (ks.map dbl) := by
  have hn : (ks.map dbl).map (·.name) = ks.map (·.name) := by rw [List.map_map]; rfl
  have hs : (ks.map dbl).map (·.subject) = ks.map (·.subject) := by rw [List.map_map]; rfl
  have hf : (ks.map dbl).map (Candidate.facts p) = ks.map (factsVia profileK3 p) := by
    rw [List.map_map]; rfl
  unfold selectWithVia selectWith
  rw [hn, hs, hf]

/-- Reproducibility: under K3 the record does not depend on the order of the candidates. -/
theorem selectWithK3_perm {p : Assurance.Profile} {q : Quality.Requirement}
    {ks ks' : List Candidate} (hp : ks.Perm ks') :
    selectWithVia (factsVia profileK3) p q ks = selectWithVia (factsVia profileK3) p q ks' := by
  rw [selectWithK3_eq, selectWithK3_eq]
  exact selectWith_perm (hp.map dbl)

/-- The survivors of `select` (private `survivors`), as its definition states. -/
theorem survivors_def (q : Quality.Requirement) (cs : List Facts) :
    (priv% Evidentc.Realization.survivors) q cs = cs.filter fun c => (exclusions q c).isEmpty :=
  rfl

/-- Sorting by name commutes with any map that keeps names. -/
theorem sortByName_map (g : Candidate → Facts) (hg : ∀ c, (g c).name = c.name)
    (ks : List Candidate) :
    sortByName (ks.map g) = (ks.mergeSort fun a b => decide (a.name ≤ b.name)).map g := by
  unfold sortByName
  rw [List.map_mergeSort]
  intro a _ b _
  rw [hg, hg]

theorem filter_map_K3 (q : Quality.Requirement) (p : Assurance.Profile) (l : List Candidate) :
    (l.map (factsVia profileK3 p)).filter (fun c => (exclusions q c).isEmpty) =
      (l.map (Candidate.facts p)).filter (fun c => (exclusions q c).isEmpty) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : exclusions q (c.facts p) = []
    · have hK := (exclusionsK3_eq_nil_iff q p c).2 h
      rw [factsK3_eq_of_nil h, ih]
    · have hK : ¬ exclusions q (factsVia profileK3 p c) = [] :=
        fun hk => h ((exclusionsK3_eq_nil_iff q p c).1 hk)
      simp only [List.isEmpty_iff, h, hK, if_false, ih]

/-- **The survivors, sorted by name, are the same list under K3 and E′.** -/
theorem survivorsK3 (q : Quality.Requirement) (p : Assurance.Profile) (ks : List Candidate) :
    (priv% Evidentc.Realization.survivors) q (sortByName (ks.map (factsVia profileK3 p))) =
      (priv% Evidentc.Realization.survivors) q (sortByName (ks.map (Candidate.facts p))) := by
  rw [survivors_def, survivors_def, sortByName_map _ (fun _ => rfl),
    sortByName_map _ (fun _ => rfl), filter_map_K3]

/-- **Every field of the record but `excluded` is the same under K3 and E′:** the profile, the
candidates considered, the steps of the comparison (the ranking) and the decision. -/
theorem selectWithK3_fields (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List Candidate) :
    { selectWithVia (factsVia profileK3) p q ks with excluded := [] } =
      { selectWith p q ks with excluded := [] } := by
  rw [← selectWithVia_product]
  unfold selectWithVia
  by_cases hc : (ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]
    have hnK : (ks.map (factsVia profileK3 p)).map (·.name) = ks.map (·.name) := by
      rw [List.map_map]; rfl
    have hnE : (ks.map (Candidate.facts p)).map (·.name) = ks.map (·.name) := by
      rw [List.map_map]; rfl
    by_cases hn : (ks.map (·.name)).Nodup
    · have hK : (priv% Evidentc.Realization.select) q (ks.map (factsVia profileK3 p)) =
          (priv% Evidentc.Realization.selectSorted) q (sortByName (ks.map (factsVia profileK3 p))) :=
        if_pos (hnK ▸ hn)
      have hE : (priv% Evidentc.Realization.select) q (ks.map (Candidate.facts p)) =
          (priv% Evidentc.Realization.selectSorted) q (sortByName (ks.map (Candidate.facts p))) :=
        if_pos (hnE ▸ hn)
      rw [hK, hE]
      have hcons : (sortByName (ks.map (factsVia profileK3 p))).map (·.name) =
          (sortByName (ks.map (Candidate.facts p))).map (·.name) := by
        rw [sortByName_map _ (fun _ => rfl), sortByName_map _ (fun _ => rfl), List.map_map,
          List.map_map]
        rfl
      have hsv := survivorsK3 q p ks
      show Record.mk (some p) ((sortByName (ks.map (factsVia profileK3 p))).map (·.name)) []
          ((priv% Evidentc.Realization.decideSurvivors) q.objectives
            ((priv% Evidentc.Realization.survivors) q
              (sortByName (ks.map (factsVia profileK3 p))))).1
          (applyTie q.tie ((priv% Evidentc.Realization.decideSurvivors) q.objectives
            ((priv% Evidentc.Realization.survivors) q
              (sortByName (ks.map (factsVia profileK3 p))))).2) =
        Record.mk (some p) ((sortByName (ks.map (Candidate.facts p))).map (·.name)) []
          ((priv% Evidentc.Realization.decideSurvivors) q.objectives
            ((priv% Evidentc.Realization.survivors) q
              (sortByName (ks.map (Candidate.facts p))))).1
          (applyTie q.tie ((priv% Evidentc.Realization.decideSurvivors) q.objectives
            ((priv% Evidentc.Realization.survivors) q
              (sortByName (ks.map (Candidate.facts p))))).2)
      rw [hcons, hsv]
    · have hK : (priv% Evidentc.Realization.select) q (ks.map (factsVia profileK3 p)) =
          { profile := none, considered := sortNames ((ks.map (factsVia profileK3 p)).map (·.name)),
            excluded := [], comparison := [],
            decision := .duplicateNames
              (repeated (sortNames ((ks.map (factsVia profileK3 p)).map (·.name)))) } :=
        if_neg (hnK ▸ hn)
      have hE : (priv% Evidentc.Realization.select) q (ks.map (Candidate.facts p)) =
          { profile := none, considered := sortNames ((ks.map (Candidate.facts p)).map (·.name)),
            excluded := [], comparison := [],
            decision := .duplicateNames
              (repeated (sortNames ((ks.map (Candidate.facts p)).map (·.name)))) } :=
        if_neg (hnE ▸ hn)
      rw [hK, hE, hnK, hnE]

theorem selectWithK3_decision (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List Candidate) :
    (selectWithVia (factsVia profileK3) p q ks).decision = (selectWith p q ks).decision := by
  have h := congrArg Record.decision (selectWithK3_fields p q ks)
  exact h

theorem selectWithK3_comparison (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List Candidate) :
    (selectWithVia (factsVia profileK3) p q ks).comparison = (selectWith p q ks).comparison := by
  have h := congrArg Record.comparison (selectWithK3_fields p q ks)
  exact h

/-- The excluded entries under K3: for distinct names and subjects, exactly the candidates
excluded at E′, each with E′'s reasons mapped by `dupOwn`. -/
theorem selectWithK3_excluded {p : Assurance.Profile} {q : Quality.Requirement}
    {ks : List Candidate} (hn : (ks.map (·.name)).Nodup) (hs : (ks.map (·.subject)).Nodup)
    {e : String × List Exclusion} :
    e ∈ (selectWithVia (factsVia profileK3) p q ks).excluded ↔
      ∃ c ∈ ks, e = (c.name, (exclusions q (c.facts p)).map (dupOwn c)) ∧
        exclusions q (c.facts p) ≠ [] := by
  have hn' : ((ks.map dbl).map (·.name)).Nodup := by rw [List.map_map]; exact hn
  have hs' : ((ks.map dbl).map (·.subject)).Nodup := by rw [List.map_map]; exact hs
  rw [selectWithK3_eq, selectWith_excluded hn' hs']
  constructor
  · rintro ⟨c', hc', he, hne⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    refine ⟨c, hc, ?_, ?_⟩
    · rw [he, ← factsK3_eq, exclusionsK3]; rfl
    · rw [← factsK3_eq] at hne
      exact fun h => hne ((exclusionsK3_eq_nil_iff q p c).2 h)
  · rintro ⟨c, hc, he, hne⟩
    refine ⟨dbl c, List.mem_map_of_mem hc, ?_, ?_⟩
    · rw [he, ← factsK3_eq, exclusionsK3]; rfl
    · rw [← factsK3_eq]
      exact fun h => hne ((exclusionsK3_eq_nil_iff q p c).1 h)

/-! ## 4. The five statements under K3 (Q7): direct proofs, without the five theorems -/

theorem K3_Stmt3x : Stmt3x (factsVia profileK3) := by
  intro q p c r hr hns he
  have hm := (factsK3_met_iff p c).2 (meets_of_exclusions_nil
    ((exclusionsK3_eq_nil_iff q p c).1 he)).2.2
  rw [factsK3_assurance] at hm
  exact hns (Assurance.check_met_iff.1 hm r (List.mem_append_left _ (List.mem_append_left _ hr)))

theorem K3_Stmt3m : Stmt3m (factsVia profileK3) := by
  intro p c hown hp
  rw [factsK3_assurance]
  apply Assurance.check_met_iff.2
  intro r hr
  rcases List.mem_append.1 hr with hoo | hm
  · rcases List.mem_append.1 hoo with ho | ho
    · exact hown r ho
    · exact hown r ho
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hm
    exact hp r' hr'

theorem K3_Stmt4a : Stmt4a (factsVia profileK3) := by
  intro p c f h
  rw [factsK3_assurance] at h
  obtain ⟨rfl, -⟩ := Assurance.check_unmet_iff.1 h
  rw [failing_append, failing_append, List.append_assoc]
  exact List.prefix_append _ _

theorem K3_Stmt4b : Stmt4b (factsVia profileK3) := by
  intro p c f h
  rw [factsK3_assurance] at h
  obtain ⟨rfl, -⟩ := Assurance.check_unmet_iff.1 h
  rw [failing_append]
  exact List.suffix_append _ _

theorem K3_Stmt8 : Stmt8 (factsVia profileK3) := by
  intro q p c he
  have hm := (meets_of_exclusions_nil he).2.2
  rw [factsK3_assurance] at hm
  apply Assurance.check_met_iff.2
  intro r hr
  exact Assurance.check_met_iff.1 hm r (List.mem_append_left _ (List.mem_append_left _ hr))

/-! ## 4'. The same five, through E′'s five theorems at the doubled candidate (cross-check) -/

theorem K3_Stmt3x' : Stmt3x (factsVia profileK3) := fun {q p c r} hr hns =>
  Candidate.excluded_of_own_unsatisfied (q := q) (p := p) (c := dbl c) (r := r)
    (List.mem_append_left _ hr) hns

theorem K3_Stmt3m' : Stmt3m (factsVia profileK3) := fun {p c} hown hp =>
  Candidate.assurance_met_of_satisfied (p := p) (c := dbl c)
    (fun r hr => (List.mem_append.1 hr).elim (hown r) (hown r)) hp

theorem K3_Stmt4a' : Stmt4a (factsVia profileK3) := fun {p c f} h => by
  have h2 := Candidate.unmet_own_first (p := p) (c := dbl c) (f := f) h
  change Assurance.failing c.claims (c.own ++ c.own) <+: f at h2
  rw [failing_append] at h2
  exact (List.prefix_append _ _).trans h2

theorem K3_Stmt4b' : Stmt4b (factsVia profileK3) := fun {p c f} h =>
  Candidate.unmet_profile_last (p := p) (c := dbl c) (f := f) h

theorem K3_Stmt8' : Stmt8 (factsVia profileK3) := fun {q p c} he => by
  have h2 := Candidate.own_met_of_exclusions_nil (q := q) (p := p) (c := dbl c) he
  change Assurance.check c.claims (c.own ++ c.own) = .met at h2
  exact Assurance.check_met_iff.2 fun r hr =>
    Assurance.check_met_iff.1 h2 r (List.mem_append_left _ hr)

/-! ## 5. Concrete counterexamples: what duplication changes -/

/-- A small own requirement that no claim meets. -/
def rq : Assurance.Requirement := { claim := "a", required := .proven, subject := some "s" }
def c0 : Candidate := { name := "x", subject := "s", values := [], claims := [], own := [rq] }
def q0 : Quality.Requirement := { hard := [], objectives := [] }

theorem ex_failing_K3 : (factsVia profileK3 [] c0).assurance = .unmet [rq, rq] := by decide
theorem ex_failing_E : (c0.facts []).assurance = .unmet [rq] := by decide
theorem ex_exclusions_K3 : exclusions q0 (factsVia profileK3 [] c0) = [.unmetAssurance [rq, rq]] := by
  decide
theorem ex_exclusions_E : exclusions q0 (c0.facts []) = [.unmetAssurance [rq]] := by decide
/-- The entry of `c0` in K3's record carries `rq` twice; E′'s record has no such entry. -/
theorem ex_excluded_K3 :
    ("x", [Exclusion.unmetAssurance [rq, rq]]) ∈
      (selectWithVia (factsVia profileK3) [] q0 [c0]).excluded := by
  refine (selectWithK3_excluded (by decide) (by decide)).2 ⟨c0, List.mem_singleton.2 rfl, ?_, ?_⟩
  · rw [ex_exclusions_E]; decide
  · rw [ex_exclusions_E]; exact List.cons_ne_nil _ _

theorem ex_excluded_E :
    ("x", [Exclusion.unmetAssurance [rq, rq]]) ∉ (selectWith [] q0 [c0]).excluded := by
  intro h
  obtain ⟨c, hc, he, -⟩ := (selectWith_excluded (by decide) (by decide)).1 h
  obtain rfl := List.mem_singleton.1 hc
  rw [ex_exclusions_E] at he
  exact absurd he (by decide)

theorem ex_record_differs :
    selectWithVia (factsVia profileK3) [] q0 [c0] ≠ selectWith [] q0 [c0] :=
  fun h => ex_excluded_E (h ▸ ex_excluded_K3)

theorem ex_decision_same :
    (selectWithVia (factsVia profileK3) [] q0 [c0]).decision = .refused ∧
      (selectWith [] q0 [c0]).decision = .refused := by
  have hE : (selectWith [] q0 [c0]).decision = .refused :=
    selectWith_refused_iff.2 ⟨by decide, by decide, fun c hc => by
      obtain rfl := List.mem_singleton.1 hc
      rw [ex_exclusions_E]; exact List.cons_ne_nil _ _⟩
  exact ⟨(selectWithK3_decision _ _ _).trans hE, hE⟩

-- The trial's NCOR-K3 input (`pAB`, `x3 [r4] []`), at the level of the verdict.
set_option maxRecDepth 8192 in
theorem ex_trial_K3 : (factsVia profileK3 OfferTrial.pAB (OfferTrial.x3 [OfferTrial.r4] [])).assurance =
    .unmet [OfferTrial.r4, OfferTrial.r4, OfferTrial.rA', OfferTrial.rB] := by decide
set_option maxRecDepth 8192 in
theorem ex_trial_E : ((OfferTrial.x3 [OfferTrial.r4] []).facts OfferTrial.pAB).assurance =
    .unmet [OfferTrial.r4, OfferTrial.rA', OfferTrial.rB] := by decide

-- Trial 4's guard P4.fff expects `[.unmetAssurance [r4, rA', rB]]` for `x3 [r4] []` under `pAB`
-- (`S.lean`, guard P4.fff). Under K3 the record holds `r4` twice instead.
set_option maxRecDepth 8192 in
theorem ex_trial_P4fff_E : exclusions OfferTrial.QA ((OfferTrial.x3 [OfferTrial.r4] []).facts OfferTrial.pAB) =
    [.unmetAssurance [OfferTrial.r4, OfferTrial.rA', OfferTrial.rB]] := by decide

theorem ex_trial_P4fff_K3 :
    ("x", [Exclusion.unmetAssurance [OfferTrial.r4, OfferTrial.r4, OfferTrial.rA', OfferTrial.rB]]) ∈
      (selectWithVia (factsVia profileK3) OfferTrial.pAB OfferTrial.QA
        [OfferTrial.x3 [OfferTrial.r4] []]).excluded := by
  refine (selectWithK3_excluded (by decide) (by decide)).2
    ⟨OfferTrial.x3 [OfferTrial.r4] [], List.mem_singleton.2 rfl, ?_, ?_⟩
  · rw [ex_trial_P4fff_E]
    show _ = (_, [Exclusion.unmetAssurance (Assurance.failing [] [OfferTrial.r4] ++ _)])
    have : Assurance.failing [] [OfferTrial.r4] = [OfferTrial.r4] := by
      set_option maxRecDepth 8192 in decide
    rw [this]
    rfl
  · rw [ex_trial_P4fff_E]; exact List.cons_ne_nil _ _

end K3Check

open K3Check in
#print axioms selectWithK3_fields
open K3Check in
#print axioms selectWithK3_excluded
open K3Check in
#print axioms exclusionsK3
#print axioms K3Check.K3_Stmt3x
#print axioms K3Check.K3_Stmt3m
#print axioms K3Check.K3_Stmt4a
#print axioms K3Check.K3_Stmt4b
#print axioms K3Check.K3_Stmt8
#print axioms K3Check.K3_Stmt3x'
#print axioms K3Check.K3_Stmt3m'
#print axioms K3Check.K3_Stmt4a'
#print axioms K3Check.K3_Stmt4b'
#print axioms K3Check.K3_Stmt8'
#print axioms K3Check.ex_record_differs
#print axioms K3Check.ex_trial_K3
#print axioms K3Check.selectWithK3_perm
#print axioms K3Check.selectWithK3_decision
#print axioms K3Check.selectWithK3_comparison
#print axioms K3Check.selectWithK3_eq
#print axioms K3Check.survivorsK3
#print axioms K3Check.exclusionsK3_eq_nil_iff
#print axioms K3Check.exclusionsK3_length
#print axioms K3Check.exclusionsK3_of_own_met
#print axioms K3Check.factsK3_eq_of_nil
#print axioms K3Check.ex_exclusions_K3
#print axioms K3Check.ex_exclusions_E
#print axioms K3Check.ex_excluded_K3
#print axioms K3Check.ex_excluded_E
#print axioms K3Check.ex_decision_same
#print axioms K3Check.ex_trial_E
#print axioms K3Check.selectWithVia_product
#print axioms K3Check.ex_trial_P4fff_K3
