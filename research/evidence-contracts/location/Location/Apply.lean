import Location.Stage
import EvidenceContracts.ValuedS2

/-!
# Applicability rules L0–L3, their soundness, the Q1 controls and mutants, and today's types (Q4)

Pre-registration: `PREREG-LOCATION.md` §3.1, §4 (H1), §5.1, §6, as amended by
`PREREG-LOCATION-AMEND.md` §1, §2, §6, §8, §9, §11 and its re-review response (N-b).

A rule gives, for a piece of evidence and a request, the value it then supplies (`app`), or
`none`. A rule is written with its declared data only (`Rule`): L2's dependency set and L3's
transfers are lists. The registered rules take them from a proved `Dep` and proved `Tr`s
(`Rule.ofDep`, `Rule.ofTr`); a rule built from declared lists without their proofs is the mutant
`ML2decl` or `ML3decl`.

* L0 reads a measured record's summary against the request's run through `sum`.
* L1 reads the record's and the request's per-stage assignments and asks them to be equal.
* L2 asks them to agree on the dependency set.
* L3 adds the transfers; its value is the least over the applicable paths (amendment §9).

A measured record is admitted only at the observed level, i.e. when it is exhaustive. A proof of
scope `all` applies under every rule; a proof of scope `only σ` applies as an exhaustive record at
`σ` would.
-/

namespace EvidenceContracts.Location

open EvidenceContracts
open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

/-- A rule with its declared data. -/
inductive Rule where
  | L0 (sum : Run → Loc)
  | L1
  | L2 (D : List Stage)
  | L3 (D : List Stage) (T : List (Assign × Assign × Nat))

/-- L2 over a proved dependency set. -/
def Rule.ofDep (d : Dep) : Rule := .L2 d.D

/-- L3 over a proved dependency set and proved transfers. -/
def Rule.ofTr (d : Dep) (T : List Tr) : Rule := .L3 d.D (T.map Tr.raw)

/-- The least element, or `none` of the empty list. -/
def lminD : Nat → List Nat → Nat
  | a, [] => a
  | a, b :: l => min a (lminD b l)

def lmin? : List Nat → Option Nat
  | [] => none
  | a :: l => some (lminD a l)

theorem lminD_mem : ∀ (a : Nat) (l : List Nat), lminD a l ∈ a :: l
  | _, [] => List.mem_cons_self ..
  | a, b :: l => by
    simp only [lminD]
    by_cases hab : a ≤ lminD b l
    · rw [Nat.min_eq_left hab]; exact List.mem_cons_self ..
    · rw [Nat.min_eq_right (by omega)]; exact List.mem_cons_of_mem _ (lminD_mem b l)

theorem lminD_le : ∀ {a x : Nat} {l : List Nat}, x ∈ a :: l → lminD a l ≤ x
  | a, x, [], h => by rw [List.mem_singleton.1 h]; exact Nat.le_refl _
  | a, x, b :: l, h => by
    simp only [lminD]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (lminD_le h)

theorem lmin?_mem : ∀ {l : List Nat} {v : Nat}, lmin? l = some v → v ∈ l
  | a :: l, v, h => by
    simp only [lmin?, Option.some.injEq] at h
    rw [← h]; exact lminD_mem a l

theorem lmin?_le : ∀ {l : List Nat} {a : Nat}, a ∈ l → ∃ v, lmin? l = some v ∧ v ≤ a
  | b :: l, a, h => ⟨lminD b l, rfl, lminD_le h⟩

/-- The values a piece of evidence bound to `σ` with value `v` gives at `σ'` under L3: its own
value when `σ` and `σ'` agree on `D`, and `v + δ` for each transfer from `σ` to `σ'`. -/
def paths (D : List Stage) (T : List (Assign × Assign × Nat)) (σ σ' : Assign) (v : Nat) :
    List Nat :=
  (if agree D σ σ' then [v] else []) ++
    (T.filter fun t => t.1 == σ && t.2.1 == σ').map fun t => v + t.2.2

/-- The value a piece of evidence bound to `σ` gives under a per-stage rule at `σ'`. -/
def atStages : Rule → Assign → Assign → Nat → Option Nat
  | .L0 _, _, _, _ => none
  | .L1, σ, σ', v => if σ = σ' then some v else none
  | .L2 D, σ, σ', v => if agree D σ σ' then some v else none
  | .L3 D T, σ, σ', v => lmin? (paths D T σ σ' v)

/-- L0: a measured record by its summary against the request's run through `sum`; a proof of
one assignment likewise. -/
def app0 (sum : Run → Loc) : Ev → Req → Option Nat
  | .meas r, q => if r.kind = .exhaustiveRun ∧ r.summary = sum q.run then some r.value else none
  | .prf p, q =>
    match p.scope with
    | .all => some p.acc
    | .only _ => if p.summary = sum q.run then some p.acc else none

/-- A per-stage rule: an exhaustive record and a proof of one assignment through `atStages`, from
their assignment to the request's; `none` on either side is inapplicable. -/
def perStage (L : Rule) : Ev → Req → Option Nat
  | .meas r, q =>
    if r.kind = .exhaustiveRun then
      match r.stages, q.stages with
      | some σ, some σ' => atStages L σ σ' r.value
      | _, _ => none
    else none
  | .prf p, q =>
    match p.scope, q.stages with
    | .all, _ => some p.acc
    | .only σ, some σ' => atStages L σ σ' p.acc
    | .only _, none => none

/-- **The applicability relation**: the value a piece of evidence gives to a request. -/
def app : Rule → Ev → Req → Option Nat
  | .L0 sum => app0 sum
  | L => perStage L

/-- The value admits the request's bound. -/
def okV (q : Req) : Option Nat → Bool
  | some v => decide (v ≤ q.bound)
  | none => false

/-- **Admission at the observed level**: some piece of evidence applies with a value within the
request's bound. -/
def AdmitL (L : Rule) (evs : List Ev) (q : Req) : Bool := evs.any fun e => okV q (app L e q)

theorem okV_iff {q : Req} {o : Option Nat} : okV q o = true ↔ ∃ v, o = some v ∧ v ≤ q.bound := by
  cases o <;> simp [okV]

theorem admitL_iff {L : Rule} {evs : List Ev} {q : Req} :
    AdmitL L evs q = true ↔ ∃ e ∈ evs, ∃ v, app L e q = some v ∧ v ≤ q.bound := by
  simp only [AdmitL, List.any_eq_true, okV_iff]

/-! ## Soundness (H1b) -/

theorem meas_stages {sum : Run → Loc} {r : MRec} {ρ : Run} {σ : Assign} (h : r.TrueOf sum ρ)
    (hs : r.stages = some σ) (hk : r.kind = .exhaustiveRun) : r.value = maxErr σ := by
  obtain ⟨-, h2, h3⟩ := h
  have hσ : σ = ρ.actual := by
    rcases h2 with h2 | h2 <;> rw [hs] at h2
    · cases h2
    · exact Option.some.inj h2
  rcases h3 with h3 | h3
  · rw [hσ]; exact h3.2
  · rw [hk] at h3; cases h3.1

theorem req_stages {q : Req} {σ' : Assign} (hq : q.WF) (hs : q.stages = some σ') :
    σ' = q.run.actual := by
  rcases hq with h | h <;> rw [hs] at h
  · cases h
  · exact Option.some.inj h

/-- A per-stage rule is sound when every value it gives at `σ'` from `σ` bounds `maxErr σ'` by
`maxErr σ` plus the difference to the value. -/
def StagesSound (L : Rule) : Prop :=
  ∀ σ σ' v w, atStages L σ σ' v = some w → maxErr σ ≤ v → maxErr σ' ≤ w

/-- What a per-stage rule gives is either a scope-`all` proof's accuracy or a value through
`atStages` from the evidence's assignment to the request's. -/
theorem perStage_cases {L : Rule} {e : Ev} {q : Req} {w : Nat} (h : perStage L e q = some w) :
    (∃ p, e = .prf p ∧ p.scope = .all ∧ w = p.acc) ∨
    (∃ r σ σ', e = .meas r ∧ r.kind = .exhaustiveRun ∧ r.stages = some σ ∧ q.stages = some σ' ∧
      atStages L σ σ' r.value = some w) ∨
    (∃ p σ σ', e = .prf p ∧ p.scope = .only σ ∧ q.stages = some σ' ∧
      atStages L σ σ' p.acc = some w) := by
  cases e with
  | meas r =>
    by_cases hk : r.kind = .exhaustiveRun
    · simp only [perStage, hk, ↓reduceIte] at h
      cases hr : r.stages <;> cases hq : q.stages <;> simp only [hr, hq] at h
      · cases h
      · cases h
      · cases h
      · next σ σ' => exact .inr (.inl ⟨r, σ, σ', rfl, hk, hr, rfl, h⟩)
    · simp [perStage, hk] at h
  | prf p =>
    simp only [perStage] at h
    cases hs : p.scope <;> cases hq : q.stages <;> simp only [hs, hq] at h
    · exact .inl ⟨p, rfl, hs, (Option.some.inj h).symm⟩
    · exact .inl ⟨p, rfl, hs, (Option.some.inj h).symm⟩
    · cases h
    · next σ σ' => exact .inr (.inr ⟨p, σ, σ', rfl, hs, rfl, h⟩)

/-- A relation between the values two per-stage rules give at the stage level lifts to the
evidence level. -/
theorem perStage_lift {L L' : Rule}
    (hL : ∀ σ σ' v w, atStages L σ σ' v = some w → ∃ w', atStages L' σ σ' v = some w' ∧ w' ≤ w)
    {e : Ev} {q : Req} {w : Nat} (h : perStage L e q = some w) :
    ∃ w', perStage L' e q = some w' ∧ w' ≤ w := by
  rcases perStage_cases h with ⟨p, rfl, hs, rfl⟩ | ⟨r, σ, σ', rfl, hk, hr, hq, ha⟩ |
    ⟨p, σ, σ', rfl, hs, hq, ha⟩
  · exact ⟨p.acc, by simp [perStage, hs], Nat.le_refl _⟩
  · obtain ⟨w', h1, h2⟩ := hL σ σ' r.value w ha
    exact ⟨w', by simp [perStage, hk, hr, hq, h1], h2⟩
  · obtain ⟨w', h1, h2⟩ := hL σ σ' p.acc w ha
    exact ⟨w', by simp [perStage, hs, hq, h1], h2⟩

theorem sound_of_stages {L : Rule} (hL : StagesSound L) (sum : Run → Loc) {e : Ev} {q : Req}
    {v : Nat} (he : e.True sum) (hq : q.WF) (h : perStage L e q = some v) (hv : v ≤ q.bound) :
    q.True := by
  show maxErr q.run.actual ≤ q.bound
  rcases perStage_cases h with ⟨p, rfl, hs, rfl⟩ | ⟨r, σ, σ', rfl, hk, hr, hq', ha⟩ |
    ⟨p, σ, σ', rfl, hs, hq', ha⟩
  · have h1 := p.sound
    rw [hs] at h1
    exact Nat.le_trans (h1 _) hv
  · obtain ⟨ρ, hρ⟩ := he
    have h1 := meas_stages hρ hr hk
    have h2 := req_stages hq hq'
    have := hL σ σ' r.value v ha (Nat.le_of_eq h1.symm)
    rw [← h2]; omega
  · have h1 := p.sound
    rw [hs] at h1
    have h2 := req_stages hq hq'
    have := hL σ σ' p.acc v ha h1
    rw [← h2]; omega

theorem stagesSound_L1 : StagesSound .L1 := by
  intro σ σ' v w h hv
  simp only [atStages] at h
  split at h
  · next he => cases h; rw [← he]; exact hv
  · cases h

theorem stagesSound_L2 (d : Dep) : StagesSound (.ofDep d) := by
  intro σ σ' v w h hv
  simp only [Rule.ofDep, atStages] at h
  split at h
  · next ha => cases h; rw [← dep_maxErr d.ok ha]; exact hv
  · cases h

theorem stagesSound_L3 (d : Dep) (T : List Tr) : StagesSound (.ofTr d T) := by
  intro σ σ' v w h hv
  simp only [Rule.ofTr, atStages] at h
  have hm := lmin?_mem h
  simp only [paths, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq] at hm
  rcases hm with hm | ⟨t, ⟨ht, h1, h2⟩, rfl⟩
  · split at hm
    · next ha =>
      rw [List.mem_singleton.1 hm, ← dep_maxErr d.ok ha]; exact hv
    · cases hm
  · obtain ⟨tr, -, rfl⟩ := ht
    simp only [Tr.raw] at h1 h2 ⊢
    have := transfer_maxErr tr
    rw [h1, h2] at this
    omega

/-- **app1_sound.** A true applicable piece of evidence with value within the bound gives the
request, under L1. -/
theorem app1_sound (sum : Run → Loc) {e : Ev} {q : Req} {v : Nat} (he : e.True sum) (hq : q.WF)
    (h : app .L1 e q = some v) (hv : v ≤ q.bound) : q.True :=
  sound_of_stages stagesSound_L1 sum he hq h hv

/-- **app2_sound.** The same under L2 with a proved dependency set. -/
theorem app2_sound (d : Dep) (sum : Run → Loc) {e : Ev} {q : Req} {v : Nat} (he : e.True sum)
    (hq : q.WF) (h : app (.ofDep d) e q = some v) (hv : v ≤ q.bound) : q.True :=
  sound_of_stages (stagesSound_L2 d) sum he hq h hv

/-- **app3_sound.** The same under L3 with a proved dependency set and proved transfers; the
value is the least over the applicable paths, each of which is sound. -/
theorem app3_sound (d : Dep) (T : List Tr) (sum : Run → Loc) {e : Ev} {q : Req} {v : Nat}
    (he : e.True sum) (hq : q.WF) (h : app (.ofTr d T) e q = some v) (hv : v ≤ q.bound) :
    q.True :=
  sound_of_stages (stagesSound_L3 d T) sum he hq h hv

/-- The `∃`-form of L3's admission equals the least-value form (amendment §9). -/
theorem atStages_L3_le_iff {D : List Stage} {T : List (Assign × Assign × Nat)} {σ σ' : Assign}
    {v b : Nat} : (∃ w, atStages (.L3 D T) σ σ' v = some w ∧ w ≤ b) ↔
      ∃ w ∈ paths D T σ σ' v, w ≤ b := by
  simp only [atStages]
  constructor
  · rintro ⟨w, hw, hwb⟩
    exact ⟨w, lmin?_mem hw, hwb⟩
  · rintro ⟨w, hw, hwb⟩
    obtain ⟨u, hu, huw⟩ := lmin?_le hw
    exact ⟨u, hu, Nat.le_trans huw hwb⟩

/-! ## P-ALL (H1d) -/

/-- **proofAll_app.** A scope-`all` proof applies under every rule to every request, with its
accuracy. [proof], by definition. -/
theorem proofAll_app (p : PRec) (hp : p.scope = .all) (L : Rule) (q : Req) :
    app L (.prf p) q = some p.acc := by
  cases L <;> simp [app, app0, perStage, hp]

/-- **proofAll_sound.** Its bound holds at every assignment, so every request whose bound is at
least the accuracy is true. -/
theorem proofAll_sound (p : PRec) (hp : p.scope = .all) :
    (∀ σ, maxErr σ ≤ p.acc) ∧ ∀ q : Req, p.acc ≤ q.bound → q.True := by
  have hs := p.sound
  rw [hp] at hs
  exact ⟨hs, fun q hq => Nat.le_trans (hs _) hq⟩

/-! ## The chain (H1c) -/

theorem any_mono {l : List Ev} {p p' : Ev → Bool} (h : ∀ e ∈ l, p e = true → p' e = true) :
    l.any p = true → l.any p' = true := by
  simp only [List.any_eq_true]
  rintro ⟨e, he, hp⟩
  exact ⟨e, he, h e he hp⟩

theorem app_L1_L2 (D : List Stage) (e : Ev) (q : Req) {v : Nat} (h : app .L1 e q = some v) :
    ∃ w, app (.L2 D) e q = some w ∧ w ≤ v := by
  refine perStage_lift (L := .L1) (fun σ σ' u w hu => ?_) h
  simp only [atStages] at hu ⊢
  by_cases he : σ = σ'
  · subst he
    rw [if_pos rfl] at hu
    exact ⟨w, by rw [agree_refl]; exact hu, Nat.le_refl _⟩
  · rw [if_neg he] at hu; cases hu

theorem app_L2_L3 (D : List Stage) (T : List (Assign × Assign × Nat)) (e : Ev) (q : Req) {v : Nat}
    (h : app (.L2 D) e q = some v) : ∃ w, app (.L3 D T) e q = some w ∧ w ≤ v := by
  refine perStage_lift (L := .L2 D) (fun σ σ' u w hu => ?_) h
  simp only [atStages] at hu
  cases ha : agree D σ σ'
  · rw [ha] at hu; cases hu
  · rw [ha, if_pos rfl] at hu
    refine atStages_L3_le_iff.2 ⟨w, ?_, Nat.le_refl _⟩
    rw [← Option.some.inj hu]
    simp [paths, ha]

/-- **chain_L1_L2.** Every admission under L1 is one under L2. [proof], by definition. -/
theorem chain_L1_L2 (d : Dep) (evs : List Ev) (q : Req) :
    AdmitL .L1 evs q = true → AdmitL (.ofDep d) evs q = true :=
  any_mono fun e _ h => by
    rw [okV_iff] at h ⊢
    obtain ⟨v, hv, hb⟩ := h
    obtain ⟨w, hw, hwv⟩ := app_L1_L2 d.D e q hv
    exact ⟨w, hw, Nat.le_trans hwv hb⟩

/-- **chain_L2_L3.** Every admission under L2 is one under L3. [proof], by definition. -/
theorem chain_L2_L3 (d : Dep) (T : List Tr) (evs : List Ev) (q : Req) :
    AdmitL (.ofDep d) evs q = true → AdmitL (.ofTr d T) evs q = true :=
  any_mono fun e _ h => by
    rw [okV_iff] at h ⊢
    obtain ⟨v, hv, hb⟩ := h
    obtain ⟨w, hw, hwv⟩ := app_L2_L3 d.D (T.map Tr.raw) e q hv
    exact ⟨w, hw, Nat.le_trans hwv hb⟩

theorem atStages_univ (σ σ' : Assign) (v : Nat) :
    atStages (.L2 allStages) σ σ' v = atStages .L1 σ σ' v := by
  simp only [atStages, agree_all]
  by_cases h : σ = σ' <;> simp [h]

/-- **L2_univ_iff_L1.** With every stage depended on, L2 is L1. -/
theorem L2_univ_iff_L1 (d : Dep) (hd : d.D = allStages) (evs : List Ev) (q : Req) :
    AdmitL (.ofDep d) evs q = AdmitL .L1 evs q := by
  have h : ∀ e, app (.ofDep d) e q = app .L1 e q := by
    intro e
    show perStage (.L2 d.D) e q = perStage .L1 e q
    rw [hd]
    cases e <;> simp only [perStage, atStages_univ]
  simp only [AdmitL, h]

/-! ## H1a: L0 is unsound for every summary function -/

/-- **L0_unsound_any_summary.** For every `sum : Run → Loc` there is a true exhaustive record and
a false request that L0 admits. Pigeonhole over the runs `⟨gpu, GCG⟩`, `⟨gpu, GGG⟩` and
`⟨gpu, GGC⟩`, whose `maxErr` are 0, 1 and 4. -/
theorem L0_unsound_any_summary (sum : Run → Loc) : ∃ (r : MRec) (ρ : Run) (q : Req),
    r.kind = .exhaustiveRun ∧ r.TrueOf sum ρ ∧ q.WF ∧ AdmitL (.L0 sum) [.meas r] q = true ∧
      ¬ q.True := by
  have h0 : maxErr GCG = 0 := by decide +kernel
  have h1 : maxErr GGG = 1 := by decide +kernel
  have h4 : maxErr GGC = 4 := by decide +kernel
  have pair : ∀ (ρ ρ' : Run) (v b : Nat), sum ρ = sum ρ' → v = maxErr ρ.actual →
      v ≤ b → b < maxErr ρ'.actual → ∃ (r : MRec) (ρ : Run) (q : Req),
        r.kind = .exhaustiveRun ∧ r.TrueOf sum ρ ∧ q.WF ∧
          AdmitL (.L0 sum) [.meas r] q = true ∧ ¬ q.True := by
    intro ρ ρ' v b hs hv hvb hb
    refine ⟨⟨.exhaustiveRun, sum ρ, some ρ.actual, v⟩, ρ, ⟨ρ', some ρ'.actual, b⟩, rfl,
      ⟨rfl, .inr rfl, .inl ⟨rfl, hv⟩⟩, .inr rfl, ?_, fun h => by simp [Req.True] at h; omega⟩
    simp [AdmitL, app, app0, okV, hs, hvb]
  let ρ0 : Run := ⟨.gpu, GCG⟩
  let ρ1 : Run := ⟨.gpu, GGG⟩
  let ρ4 : Run := ⟨.gpu, GGC⟩
  cases ha : sum ρ0 <;> cases hb : sum ρ1 <;> cases hc : sum ρ4
  all_goals first
    | exact pair ρ0 ρ1 0 0 (ha.trans hb.symm) h0.symm (Nat.le_refl _) (by simp [ρ1, h1])
    | exact pair ρ0 ρ4 0 0 (ha.trans hc.symm) h0.symm (Nat.le_refl _) (by simp [ρ4, h4])
    | exact pair ρ1 ρ4 1 1 (hb.trans hc.symm) h1.symm (Nat.le_refl _) (by simp [ρ4, h4])

/-! ## The Q1 controls (amendment §1) -/

def L0f : Rule := .L0 sumReq
def L2f : Rule := .ofDep dep0
def L3f : Rule := .ofTr dep0 [tr0]

def ex (k : Kind) (s : Loc) (σ : Assign) (v : Nat) : Ev := .meas ⟨k, s, some σ, v⟩

def nsilentRecs : List Ev := [ex .exhaustiveRun .gpu GCG 0]
def nsilentReq : Req := ⟨⟨.gpu, GGG⟩, some GGG, 0⟩
def silentRecs : List Ev := [ex .exhaustiveRun .gpu GGG 1]
def silentReq : Req := ⟨⟨.gpu, GGC⟩, none, 1⟩
def silentReqPS : Req := ⟨⟨.gpu, GGC⟩, some GGC, 1⟩
def nondepRecs : List Ev := [ex .exhaustiveRun .gpu GGG 1]
def nondepReq : Req := ⟨⟨.gpu, CGG⟩, some CGG, 1⟩
def transferRecs : List Ev := [ex .exhaustiveRun .gpu GCG 0]
def transferReq : Req := ⟨⟨.gpu, GGG⟩, some GGG, 1⟩
def proofAllP : PRec := ⟨.all, .gpu, 4, proofAll_fixture⟩
def proofAllRecs : List Ev := [.prf proofAllP]
/-- PROOFALL's requests: each of the 8 assignments requested on the GPU, and `qC`. -/
def proofAllReqs : List Req :=
  allAssign.map (fun σ => ⟨⟨.gpu, σ⟩, some σ, 4⟩) ++ [⟨⟨.cpu, CCC⟩, some CCC, 4⟩]
def qC : Req := ⟨⟨.cpu, CCC⟩, some CCC, 4⟩
def proofOneP : PRec := ⟨.only GCG, .gpu, 0, show maxErr GCG ≤ 0 by decide +kernel⟩
def proofOneRecs : List Ev := [.prf proofOneP]
def proofOneReq : Req := ⟨⟨.gpu, GGG⟩, some GGG, 0⟩
def sumdiffRecs : List Ev := [ex .exhaustiveRun .gpu CCC 4]
def sumdiffReq : Req := ⟨⟨.cpu, CCC⟩, some CCC, 4⟩
def sampledRecs : List Ev := [ex .sampledRun .gpu GGG 0]
def sampledReq : Req := ⟨⟨.gpu, GGG⟩, some GGG, 0⟩
/-- SAMPLED's samples. -/
def samples : List Nat := [0, 10, 20, 30]

/-- Every request of PROOFALL is admitted. -/
def AdmitAll (L : Rule) (evs : List Ev) (qs : List Req) : Bool := qs.all (AdmitL L evs)

/-! ### Cells (A = `true`, R = `false`) -/

theorem cell1_NSILENT_L0 : AdmitL L0f nsilentRecs nsilentReq = true := by decide +kernel
theorem cell1_NSILENT_L1 : AdmitL .L1 nsilentRecs nsilentReq = false := by decide +kernel
theorem cell1_NSILENT_L2 : AdmitL L2f nsilentRecs nsilentReq = false := by decide +kernel
theorem cell1_NSILENT_L3 : AdmitL L3f nsilentRecs nsilentReq = false := by decide +kernel

theorem cell1_SILENTREQ_L0 : AdmitL L0f silentRecs silentReq = true := by decide +kernel
theorem cell1_SILENTREQ_L1 : AdmitL .L1 silentRecs silentReq = false := by decide +kernel
theorem cell1_SILENTREQ_L2 : AdmitL L2f silentRecs silentReq = false := by decide +kernel
theorem cell1_SILENTREQ_L3 : AdmitL L3f silentRecs silentReq = false := by decide +kernel

theorem cell1_SILENTREQPS_L0 : AdmitL L0f silentRecs silentReqPS = true := by decide +kernel
theorem cell1_SILENTREQPS_L1 : AdmitL .L1 silentRecs silentReqPS = false := by decide +kernel
theorem cell1_SILENTREQPS_L2 : AdmitL L2f silentRecs silentReqPS = false := by decide +kernel
theorem cell1_SILENTREQPS_L3 : AdmitL L3f silentRecs silentReqPS = false := by decide +kernel

theorem cell1_NONDEP_L0 : AdmitL L0f nondepRecs nondepReq = true := by decide +kernel
theorem cell1_NONDEP_L1 : AdmitL .L1 nondepRecs nondepReq = false := by decide +kernel
theorem cell1_NONDEP_L2 : AdmitL L2f nondepRecs nondepReq = true := by decide +kernel
theorem cell1_NONDEP_L3 : AdmitL L3f nondepRecs nondepReq = true := by decide +kernel

theorem cell1_TRANSFER_L0 : AdmitL L0f transferRecs transferReq = true := by decide +kernel
theorem cell1_TRANSFER_L1 : AdmitL .L1 transferRecs transferReq = false := by decide +kernel
theorem cell1_TRANSFER_L2 : AdmitL L2f transferRecs transferReq = false := by decide +kernel
theorem cell1_TRANSFER_L3 : AdmitL L3f transferRecs transferReq = true := by decide +kernel

theorem cell1_PROOFALL_L0 : AdmitAll L0f proofAllRecs proofAllReqs = true := by decide +kernel
theorem cell1_PROOFALL_L1 : AdmitAll .L1 proofAllRecs proofAllReqs = true := by decide +kernel
theorem cell1_PROOFALL_L2 : AdmitAll L2f proofAllRecs proofAllReqs = true := by decide +kernel
theorem cell1_PROOFALL_L3 : AdmitAll L3f proofAllRecs proofAllReqs = true := by decide +kernel

theorem cell1_PROOFONE_L0 : AdmitL L0f proofOneRecs proofOneReq = true := by decide +kernel
theorem cell1_PROOFONE_L1 : AdmitL .L1 proofOneRecs proofOneReq = false := by decide +kernel
theorem cell1_PROOFONE_L2 : AdmitL L2f proofOneRecs proofOneReq = false := by decide +kernel
theorem cell1_PROOFONE_L3 : AdmitL L3f proofOneRecs proofOneReq = false := by decide +kernel

theorem cell1_SUMDIFF_L0 : AdmitL L0f sumdiffRecs sumdiffReq = false := by decide +kernel
theorem cell1_SUMDIFF_L1 : AdmitL .L1 sumdiffRecs sumdiffReq = true := by decide +kernel
theorem cell1_SUMDIFF_L2 : AdmitL L2f sumdiffRecs sumdiffReq = true := by decide +kernel
theorem cell1_SUMDIFF_L3 : AdmitL L3f sumdiffRecs sumdiffReq = true := by decide +kernel

/-! ### Truths (from `exec`, never from a rule) -/

theorem truth1_NSILENT :
    MRec.TrueOf sumReq ⟨.gpu, GCG⟩ ⟨.exhaustiveRun, .gpu, some GCG, 0⟩ ∧ nsilentReq.WF ∧
      ¬ nsilentReq.True := by decide +kernel
theorem truth1_SILENTREQ :
    MRec.TrueOf sumReq ⟨.gpu, GGG⟩ ⟨.exhaustiveRun, .gpu, some GGG, 1⟩ ∧ silentReq.WF ∧
      ¬ silentReq.True ∧ (⟨.gpu, GGC⟩ : Run).silent = true := by decide +kernel
theorem truth1_SILENTREQPS : silentReqPS.WF ∧ ¬ silentReqPS.True := by decide +kernel
theorem truth1_NONDEP :
    MRec.TrueOf sumReq ⟨.gpu, GGG⟩ ⟨.exhaustiveRun, .gpu, some GGG, 1⟩ ∧ nondepReq.WF ∧
      nondepReq.True := by decide +kernel
theorem truth1_TRANSFER :
    MRec.TrueOf sumReq ⟨.gpu, GCG⟩ ⟨.exhaustiveRun, .gpu, some GCG, 0⟩ ∧ transferReq.WF ∧
      transferReq.True := by decide +kernel
theorem truth1_PROOFALL : proofAllReqs.all (fun q => decide (q.WF ∧ q.True)) = true := by
  decide +kernel
theorem truth1_PROOFONE : maxErr GCG ≤ 0 ∧ proofOneReq.WF ∧ ¬ proofOneReq.True := by
  decide +kernel
theorem truth1_SUMDIFF :
    MRec.TrueOf sumReq ⟨.gpu, CCC⟩ ⟨.exhaustiveRun, .gpu, some CCC, 4⟩ ∧ sumdiffReq.WF ∧
      sumdiffReq.True := by decide +kernel
/-- SAMPLED: the record is a true lower bound (its value is the largest error over the samples,
and at most the maximum), and the ask at bound 0 is false. -/
theorem truth1_SAMPLED :
    MRec.TrueOf sumReq ⟨.gpu, GGG⟩ ⟨.sampledRun, .gpu, some GGG, 0⟩ ∧
      lmax (samples.map (err GGG)) = 0 ∧ samples.all (· ∈ R) = true ∧ sampledReq.WF ∧
      ¬ sampledReq.True := by decide +kernel

/-! ### Strictness -/

theorem strict_L1_L2 : AdmitL L2f nondepRecs nondepReq = true ∧
    AdmitL .L1 nondepRecs nondepReq = false ∧ nondepReq.True :=
  ⟨cell1_NONDEP_L2, cell1_NONDEP_L1, truth1_NONDEP.2.2⟩
theorem strict_L2_L3 : AdmitL L3f transferRecs transferReq = true ∧
    AdmitL L2f transferRecs transferReq = false ∧ transferReq.True :=
  ⟨cell1_TRANSFER_L3, cell1_TRANSFER_L2, truth1_TRANSFER.2.2⟩
theorem L0_not_imp_L1 : AdmitL L0f nsilentRecs nsilentReq = true ∧
    AdmitL .L1 nsilentRecs nsilentReq = false := ⟨cell1_NSILENT_L0, cell1_NSILENT_L1⟩
theorem L1_not_imp_L0 : AdmitL .L1 sumdiffRecs sumdiffReq = true ∧
    AdmitL L0f sumdiffRecs sumdiffReq = false := ⟨cell1_SUMDIFF_L1, cell1_SUMDIFF_L0⟩

/-! ## H1-req: the request's side (amendment §2, re-review N-b) -/

/-- SILENTREQ's true twin: the same summary, no stages, the same bound, a run with no fallback. -/
def silentTwin : Req := ⟨⟨.gpu, GGG⟩, none, 1⟩

/-- **summaryOnly_twin.** A rule that reads only what the request's side states without a
per-stage record (its run's summary, its stages, its bound) cannot tell SILENTREQ from its true
twin: any such rule that admits the twin admits SILENTREQ, which is false. -/
theorem summaryOnly_twin (F : Loc → Option Assign → Nat → Bool)
    (h : F (sumReq silentTwin.run) silentTwin.stages silentTwin.bound = true) :
    F (sumReq silentReq.run) silentReq.stages silentReq.bound = true ∧ silentTwin.True ∧
      ¬ silentReq.True :=
  ⟨h, by decide +kernel, by decide +kernel⟩

/-! ## Mutants of Q1 (§6, amendment §2) -/

/-- `ML2decl` and `ML3decl` are `Rule.L2 [s1]` and `Rule.L3 [s1, s2] [(GCG, GGG, 0)]`: declared
data with no proof. `Msampled`: L1 admitting a sampled record at the observed level. -/
def appMsampled (e : Ev) (q : Req) : Option Nat :=
  match e with
  | .meas r =>
    if r.kind = .exhaustiveRun ∨ r.kind = .sampledRun then
      match r.stages, q.stages with
      | some σ, some σ' => atStages .L1 σ σ' r.value
      | _, _ => none
    else none
  | .prf _ => app .L1 e q

/-- `Mscope`: every proof treated as scope `all`. -/
def appMscope (L : Rule) (e : Ev) (q : Req) : Option Nat :=
  match e with
  | .prf p => some p.acc
  | .meas _ => app L e q

/-- `MproofGate`: a scope-`all` proof gated by L0's summary. -/
def appMproofGate (sum : Run → Loc) (L : Rule) (e : Ev) (q : Req) : Option Nat :=
  match e with
  | .prf p =>
    match p.scope with
    | .all => if p.summary = sum q.run then some p.acc else none
    | .only _ => app L e q
  | .meas _ => app L e q

/-- `MreqConst`: L1 reading a summary-only request as the constant assignment of its summary. -/
def appMreqConst (sum : Run → Loc) (e : Ev) (q : Req) : Option Nat :=
  app .L1 e { q with stages := some (q.stages.getD (Assign.const (sum q.run))) }

def AdmitG (a : Ev → Req → Option Nat) (evs : List Ev) (q : Req) : Bool :=
  evs.any fun e => okV q (a e q)

/-- **kill_ML2decl.** With `[s1]` declared, SILENTREQPS is admitted while false; the real L2
refuses it, and `DependsOnly [s1]` is unprovable. -/
theorem kill_ML2decl : AdmitL (.L2 [.s1]) silentRecs silentReqPS = true ∧
    AdmitL L2f silentRecs silentReqPS = false ∧ ¬ silentReqPS.True ∧ ¬ DependsOnly [.s1] :=
  ⟨by decide +kernel, cell1_SILENTREQPS_L2, truth1_SILENTREQPS.2, dep_fixture.2.1⟩

/-- **kill_ML3decl.** With `GCG → GGG, δ = 0` declared, NSILENT is admitted at bound 0 while
false; the real L3 refuses it, and the transfer with δ = 0 is unprovable. -/
theorem kill_ML3decl : AdmitL (.L3 [.s1, .s2] [(GCG, GGG, 0)]) nsilentRecs nsilentReq = true ∧
    AdmitL L3f nsilentRecs nsilentReq = false ∧ ¬ nsilentReq.True ∧
    ¬ (∀ x ∈ R, dist (exec GCG x) (exec GGG x) ≤ 0) :=
  ⟨by decide +kernel, cell1_NSILENT_L3, truth1_NSILENT.2.2, transfer_fixture.2⟩

/-- **kill_Msampled.** SAMPLED is admitted while false; the real L1 refuses it. -/
theorem kill_Msampled : AdmitG appMsampled sampledRecs sampledReq = true ∧
    AdmitL .L1 sampledRecs sampledReq = false ∧ ¬ sampledReq.True := by decide +kernel

/-- **kill_Mscope.** PROOFONE is admitted under L1–L3 while false; the real rules refuse it. -/
theorem kill_Mscope : AdmitG (appMscope .L1) proofOneRecs proofOneReq = true ∧
    AdmitG (appMscope L2f) proofOneRecs proofOneReq = true ∧
    AdmitG (appMscope L3f) proofOneRecs proofOneReq = true ∧
    AdmitL .L1 proofOneRecs proofOneReq = false ∧ AdmitL L2f proofOneRecs proofOneReq = false ∧
    AdmitL L3f proofOneRecs proofOneReq = false ∧ ¬ proofOneReq.True := by decide +kernel

/-- **kill_MproofGate.** PROOFALL is refused at `qC` (summary `gpu`, requested `cpu`) under every
rule so mutated, while `qC` is true; the real rules admit it. -/
theorem kill_MproofGate : AdmitG (appMproofGate sumReq L0f) proofAllRecs qC = false ∧
    AdmitG (appMproofGate sumReq .L1) proofAllRecs qC = false ∧
    AdmitG (appMproofGate sumReq L2f) proofAllRecs qC = false ∧
    AdmitG (appMproofGate sumReq L3f) proofAllRecs qC = false ∧
    AdmitL L0f proofAllRecs qC = true ∧ AdmitL .L1 proofAllRecs qC = true ∧
    AdmitL L2f proofAllRecs qC = true ∧ AdmitL L3f proofAllRecs qC = true ∧ qC.True := by
  decide +kernel

/-- **kill_MreqConst.** SILENTREQ is admitted while false; the real L1 refuses it. -/
theorem kill_MreqConst : AdmitG (appMreqConst sumReq) silentRecs silentReq = true ∧
    AdmitL .L1 silentRecs silentReq = false ∧ ¬ silentReq.True := by decide +kernel

/-! ## Today's types (Q1/Q4, amendment §6) -/

/-- **envSub_not_L1.** Today's environment row passes a partial per-stage name list, and a union
use cannot say which assignment ran. -/
theorem envSub_not_L1 : envSub ["loc:s0=gpu"] (locNames GGC) = true ∧
    envSub (locNames GGG) (locNames GGG ++ locNames GGC) = true := by decide +kernel

/-- The per-stage location record of `GGG`, encoded as environment names, on an observed value. -/
def locE : Evid scale W := runE (ct hFixed (.within 1) 0 65535 (locNames GGG)) idF wfW
def locV2 : Valued2 scale W := ⟨"fixedLoc", hFixed, wordConvention, [locE], tied_one rfl rfl⟩
def locUse : Use W := useOf 0 65535 (locNames GGG)

/-- **KENV_loc.** The location-bound value reaches the candidate and is excluded at the assurance
step, with exactly the profile entry of its claim. -/
theorem KENV_loc : (locV2.toCandidate locUse rfl).values = [(maxErrorObserved, 1)] ∧
    exclusions (bound maxErrorObserved 1)
        ((locV2.toCandidate locUse rfl).facts (locV2.profile locUse)) =
      [.unmetAssurance
        [⟨locE.claim.id, .tested, some fixedSubject, some (rangeOf ["x"] [⟨0, 65535⟩])⟩]] := by
  decide +kernel

/-- A record whose environment names only the summary location. -/
def sumE : Evid scale W := runE (ct hFixed .exact 0 65535 ["loc:gpu"]) idF wfW

/-- **NSILENT_today.** Today's row serves a summary record to a use that allows its name: it reads
names only, L0's input. It says nothing about `fixedImpl`'s truth. -/
theorem NSILENT_today : usable (useOf 0 65535 ["loc:gpu"]) sumE = true := by decide +kernel

end EvidenceContracts.Location
