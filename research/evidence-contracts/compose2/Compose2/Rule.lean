import Compose

/-!
# The claim reading, the corrected rule, part truth by kind, admission (§3, §6, §5.5)

Pre-registration: `PREREG-COMPOSE2.md` §3, §5.5 and §6, with its "Review response" section.
`issue2` is COMPOSE's `issue` with the assumption list replaced: only proof and exhaustive parts
chain into a bound, a separable estimate is tagged `tool:separable`, and every other issued
composite is tagged `est:no-bound`, a claim with scope and a number that asserts no bound. The
gate, range, conditions, value and metric are COMPOSE's components, imported unchanged.

`reading2` makes tier 1's reading of a claim a function of the claim alone; `tier1B` is the
decidable tier-1 check on one input. The universal form of tier 1 is `issue2_sound_by_kind`.
-/

namespace EvidenceContracts.Compose2

open EvidenceContracts EvidenceContracts.Location EvidenceContracts.Compose

/-! ## The reading (§3.1) -/

/-- The claim asserts no bound. -/
def noBound : String := "est:no-bound"

/-- Used only by the rival `RlowerOnly`: the claim states a lower bound. -/
def lowerTag : String := "est:lower"

inductive Reading where
  | bound
  | boundSep
  | lower
  | observed
  | nothing
  deriving DecidableEq, Repr

def reading2 (d : DClaim) : Reading :=
  if d.metric = mProven then .bound
  else if d.metric = mObserved then .observed
  else if noBound ∈ d.assumptions then .nothing
  else if lowerTag ∈ d.assumptions then .lower
  else if toolSep ∈ d.assumptions then .boundSep
  else .bound

/-- At every condition of the set, the value is at most the composite's maximum over the range. -/
def lowerB (ex : Assign → Nat → Nat) (m : Nat → Nat) (d : DClaim) : Bool :=
  allAssign.all fun σ => !d.cond σ || decide (d.value ≤ maxAt ex m d.range σ)

/-- At every condition of the set, the value is the composite's maximum over the range. -/
def obsB (ex : Assign → Nat → Nat) (m : Nat → Nat) (d : DClaim) : Bool :=
  allAssign.all fun σ => !d.cond σ || d.value == maxAt ex m d.range σ

/-- Tier 1 on one input: the issued claim is sound under its reading. -/
def tier1B (ex : Assign → Nat → Nat) (fI gI : Loc → Nat → Nat) (m : Nat → Nat) :
    Option DClaim → Bool
  | none => true
  | some d => match reading2 d with
    | .bound => holdsB ex m d
    | .boundSep => !sepB ex fI gI d || holdsB ex m d
    | .lower => lowerB ex m d
    | .observed => obsB ex m d
    | .nothing => true

/-! ## The corrected rule (§3.2) -/

/-- The kinds that supply a `BoundOn` premise. -/
def boundKind : Kind → Bool
  | .proof => true
  | .exhaustiveRun => true
  | _ => false

def dAssm2 (pf pg : Part) (sn : Sens) : List String :=
  if sn.kind = .proven ∧ boundKind pf.kind ∧ boundKind pg.kind then dAssm pf pg else [noBound]

/-- **The corrected rule.** -/
def issue2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) (dAssm2 pf pg sn)

/-! ## Part truth by kind (§3.3) -/

/-- COMPOSE §3.2's truth of a part, as a definition. A sampled part's truth is a lower bound on
its stage's maximum and no upper bound. -/
def PartTrue (impl : Loc → Nat → Nat) (m : Nat → Nat) (s : Stage) (p : Part) : Prop :=
  match p.kind with
  | .proof => ∀ σ : Assign, p.cond σ = true → BoundOn (impl (σ.at s)) m p.range p.value
  | .exhaustiveRun => ∀ σ : Assign, p.cond σ = true → ExhTrue impl m (σ.at s) p.range p.value
  | .sampledRun => ∀ σ : Assign, p.cond σ = true → ∃ P : Rng, (∀ x ∈ P, x ∈ p.range) ∧
      p.value = lmax (P.map fun x => dist (impl (σ.at s) x) (m x))
  | .estimate => True

/-! ## Admission (§3.5) -/

def issueFor2 (o : Option DClaim) (q : DReq) : Bool :=
  match o with
  | some d => (reading2 d == .bound || reading2 d == .boundSep) && issueFor (some d) q
  | none => false

def admitQ2 (ρ : RRule) (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) (refs : List PRef)
    (q : DReq) : Bool :=
  issueFor2 (issue2 mf mg pf pg sn) q && refs.all fun r => !blocks ρ mf pf.value pg.value q r

/-! ## Universal properties of `issue2` (§6) -/

/-- **issue2_eq** ([proof], by definition). -/
theorem issue2_eq (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) :
    issue2 mf mg pf pg sn =
      (issue mf mg pf pg sn).map fun d => { d with assumptions := dAssm2 pf pg sn } := by
  unfold issue2 issue assemble
  by_cases hc : (gate sn.kind && !(dRange mf pf pg sn).isEmpty &&
      !(allAssign.filter (dCond pf pg)).isEmpty) = true
  · rw [if_pos hc, if_pos hc]
    rfl
  · rw [if_neg hc, if_neg hc]
    rfl

theorem issue2_issue {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue2 mf mg pf pg sn = some d) :
    ∃ d', issue mf mg pf pg sn = some d' ∧ d = { d' with assumptions := dAssm2 pf pg sn } := by
  rw [issue2_eq] at h
  obtain ⟨d', h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨d', h1, h2.symm⟩

theorem issue2_some {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue2 mf mg pf pg sn = some d) :
    gate sn.kind = true ∧ d.range = dRange mf pf pg sn ∧ d.cond = dCond pf pg ∧
      d.value = dValue mf mg pf pg sn ∧ d.metric = dMetric KD pf pg sn ∧
      d.assumptions = dAssm2 pf pg sn ∧ d.range ≠ [] := by
  obtain ⟨d', h1, rfl⟩ := issue2_issue h
  obtain ⟨hg, hr, hc, hv, hm, -, hne⟩ := issue_some h1
  exact ⟨hg, hr, hc, hv, hm, rfl, hne⟩

/-- **issue2_agrees_bound** ([proof], by definition). Under a proven premise, with both parts of
a kind that supplies a bound, `issue2` is `issue`. -/
theorem issue2_agrees_bound {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens}
    (hk : sn.kind = .proven) (hf : boundKind pf.kind = true) (hg : boundKind pg.kind = true) :
    issue2 mf mg pf pg sn = issue mf mg pf pg sn := by
  have h : dAssm2 pf pg sn = dAssm pf pg := if_pos ⟨hk, hf, hg⟩
  unfold issue2 issue
  rw [h]

/-- The reading as a function of a metric and an assumption list; `reading2` is it on a claim. -/
def readingOf (μ : Metric) (as : List String) : Reading :=
  if μ = mProven then .bound
  else if μ = mObserved then .observed
  else if noBound ∈ as then .nothing
  else if lowerTag ∈ as then .lower
  else if toolSep ∈ as then .boundSep
  else .bound

theorem reading2_eq_readingOf (d : DClaim) : reading2 d = readingOf d.metric d.assumptions := rfl

def metricK (sk : SensKind) (a b : Kind) : Metric :=
  match sk with
  | .proven => KD a b
  | _ => mEstimated

def assmK (sk : SensKind) (a b : Kind) : List String :=
  if sk = .proven ∧ boundKind a ∧ boundKind b then
    (if isRun a || isRun b then [toolSep] else []) else [noBound]

theorem dMetric_eq_metricK (pf pg : Part) (sn : Sens) :
    dMetric KD pf pg sn = metricK sn.kind pf.kind pg.kind := by
  unfold dMetric metricK
  cases sn.kind <;> rfl

theorem dAssm2_eq_assmK (pf pg : Part) (sn : Sens) :
    dAssm2 pf pg sn = assmK sn.kind pf.kind pg.kind := rfl

/-- **issue2_reading_table.** Which kinds chain into a bound, a separable estimate, or a claim
that asserts nothing; `issue2` never issues a lower or an observed reading. -/
theorem issue2_reading_table {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue2 mf mg pf pg sn = some d) :
    (reading2 d = .bound ↔ pf.kind = .proof ∧ pg.kind = .proof ∧ sn.kind = .proven) ∧
    (reading2 d = .boundSep ↔ sn.kind = .proven ∧ boundKind pf.kind = true ∧
      boundKind pg.kind = true ∧ (pf.kind = .exhaustiveRun ∨ pg.kind = .exhaustiveRun)) ∧
    (reading2 d = .nothing ↔
      ¬ (sn.kind = .proven ∧ boundKind pf.kind = true ∧ boundKind pg.kind = true)) ∧
    reading2 d ≠ .lower ∧ reading2 d ≠ .observed := by
  obtain ⟨-, -, -, -, hm, ha, -⟩ := issue2_some h
  rw [reading2_eq_readingOf, hm, ha, dMetric_eq_metricK, dAssm2_eq_assmK]
  generalize sn.kind = sk
  generalize pf.kind = a
  generalize pg.kind = b
  cases sk <;> cases a <;> cases b <;> decide +kernel

/-- A part that is true by its kind, of a kind that supplies a bound, gives the per-stage bound
premise of COMPOSE's soundness theorems. -/
theorem partTrue_bound {impl : Loc → Nat → Nat} {m : Nat → Nat} {s : Stage} {p : Part}
    (h : PartTrue impl m s p) (hb : boundKind p.kind = true) :
    ∀ σ : Assign, p.cond σ = true → BoundOn (impl (σ.at s)) m p.range p.value := by
  obtain ⟨k, v, r, c⟩ := p
  cases k
  · exact h
  · exact fun σ hσ => exh_bound (h σ hσ)
  · simp [boundKind] at hb
  · simp [boundKind] at hb

/-- **issue2_sound_by_kind.** Tier 1 for `issue2`, universally: with both parts true by their
kind, a valid premise and `Separable`, a claim that reads `bound` or `boundSep` bounds the
executed composite at every condition of its set and every input of its range. No `BoundOn`
premise is asked of a sampled part. -/
theorem issue2_sound_by_kind {execC : Assign → Nat → Nat} {fI gI : Loc → Nat → Nat}
    {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue2 mf mg pf pg sn = some d) (hpf : PartTrue fI mf .s1 pf)
    (hpg : PartTrue gI mg .s2 pg) (hs : sn.Valid mg)
    (hr : reading2 d = .bound ∨ reading2 d = .boundSep) (hsep : Separable execC fI gI d) :
    ∀ σ, d.cond σ = true → ∀ x ∈ d.range, dist (execC σ x) (mg (mf x)) ≤ d.value := by
  obtain ⟨hb, hbs, -, -, -⟩ := issue2_reading_table h
  have hc : sn.kind = .proven ∧ boundKind pf.kind = true ∧ boundKind pg.kind = true := by
    rcases hr with hr | hr
    · obtain ⟨h1, h2, h3⟩ := hb.1 hr
      exact ⟨h3, by rw [h1]; rfl, by rw [h2]; rfl⟩
    · obtain ⟨h1, h2, h3, -⟩ := hbs.1 hr
      exact ⟨h1, h2, h3⟩
  obtain ⟨d', h1, rfl⟩ := issue2_issue h
  exact measComp_sound_under (d := d') h1 hsep (partTrue_bound hpf hc.2.1)
    (partTrue_bound hpg hc.2.2)
    hc.1 hs

/-! ## COMPOSE's results restated over `issue2` (§5.5), each through `issue2_issue` -/

/-- **issuePP2_sound** (`issuePP_sound`, same premises). -/
theorem issuePP2_sound {fI gI : Loc → Nat → Nat} {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens}
    {d : DClaim} (h : issue2 mf mg pf pg sn = some d)
    (hf : ∀ σ, pf.cond σ = true → BoundOn (fI σ.s1) mf pf.range pf.value)
    (hg : ∀ σ, pg.cond σ = true → BoundOn (gI σ.s2) mg pg.range pg.value)
    (hk : sn.kind = .proven) (hs : sn.Valid mg) :
    ∀ σ, d.cond σ = true → ∀ x ∈ d.range, dist (gI σ.s2 (fI σ.s1 x)) (mg (mf x)) ≤ d.value := by
  obtain ⟨d', h1, rfl⟩ := issue2_issue h
  exact issuePP_sound (d := d') h1 hf hg hk hs

/-- **measComp2_sound_under** (`measComp_sound_under`, same premises). -/
theorem measComp2_sound_under {execC : Assign → Nat → Nat} {fI gI : Loc → Nat → Nat}
    {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue2 mf mg pf pg sn = some d) (hsep : Separable execC fI gI d)
    (hf : ∀ σ, pf.cond σ = true → BoundOn (fI σ.s1) mf pf.range pf.value)
    (hg : ∀ σ, pg.cond σ = true → BoundOn (gI σ.s2) mg pg.range pg.value)
    (hk : sn.kind = .proven) (hs : sn.Valid mg) :
    ∀ σ, d.cond σ = true → ∀ x ∈ d.range, dist (execC σ x) (mg (mf x)) ≤ d.value := by
  obtain ⟨d', h1, rfl⟩ := issue2_issue h
  exact measComp_sound_under (d := d') h1 hsep hf hg hk hs

/-- **observed_never_derived2** (`observed_never_derived`). -/
theorem observed_never_derived2 {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue2 mf mg pf pg sn = some d) : d.metric ≠ mObserved := by
  obtain ⟨d', h1, rfl⟩ := issue2_issue h
  exact observed_never_derived (d := d') h1

/-- **kind_no_promotion2** (`kind_no_promotion`). -/
theorem kind_no_promotion2 {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue2 mf mg pf pg sn = some d) :
    mrank d.metric ≤ mrank (metricOf pf.kind) ∧ mrank d.metric ≤ mrank (metricOf pg.kind) := by
  obtain ⟨d', h1, rfl⟩ := issue2_issue h
  exact kind_no_promotion (d := d') h1

/-- **scope_inter_sound2** ([proof], by definition; `scope_inter_sound`). -/
theorem scope_inter_sound2 {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue2 mf mg pf pg sn = some d) :
    (∀ σ, d.cond σ = true ↔ pf.cond σ = true ∧ pg.cond σ = true) ∧
    (∀ x ∈ d.range, x ∈ pf.range ∧ ∀ z, dist z (mf x) ≤ pf.value → z ∈ pg.range ∧ z ∈ sn.S) ∧
    d.range ≠ [] := by
  obtain ⟨d', h1, rfl⟩ := issue2_issue h
  exact scope_inter_sound (d := d') h1

/-- **whole_ref_some_premise2** (`whole_ref_some_premise`). -/
theorem whole_ref_some_premise2 {execC : Assign → Nat → Nat} {fI gI : Loc → Nat → Nat}
    {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim} {σ : Assign} {x : Nat}
    (h : issue2 mf mg pf pg sn = some d) (hsep : Separable execC fI gI d) (hk : sn.kind = .proven)
    (hc : d.cond σ = true) (hx : x ∈ d.range) (hw : d.value < dist (execC σ x) (mg (mf x))) :
    ¬ ((∀ σ, pf.cond σ = true → BoundOn (fI σ.s1) mf pf.range pf.value) ∧
      (∀ σ, pg.cond σ = true → BoundOn (gI σ.s2) mg pg.range pg.value) ∧ sn.Valid mg) := by
  obtain ⟨d', h1, rfl⟩ := issue2_issue h
  exact whole_ref_some_premise (d := d') h1 hsep hk hc hx hw

/-- **admitQ2_eq_on_bound.** When `issue2`'s claim reads `bound` or `boundSep`, `admitQ2` is
COMPOSE's `admitQ`, for every rule, refutation list and request. -/
theorem admitQ2_eq_on_bound {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue2 mf mg pf pg sn = some d) (hr : reading2 d = .bound ∨ reading2 d = .boundSep)
    (ρ : RRule) (refs : List PRef) (q : DReq) :
    admitQ2 ρ mf mg pf pg sn refs q = admitQ ρ mf mg pf pg sn refs q := by
  have hb : (reading2 d == .bound || reading2 d == .boundSep) = true := by
    rcases hr with hr | hr <;> simp [hr]
  obtain ⟨d', h1, h2⟩ := issue2_issue h
  simp only [admitQ2, admitQ, issueFor2, h, h1, hb, Bool.true_and]
  subst h2
  rfl

/-- **admit_nothing_refused** ([proof], by definition). Against a claim that asserts nothing,
`admitQ2` admits no request. -/
theorem admit_nothing_refused {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue2 mf mg pf pg sn = some d) (hr : reading2 d = .nothing)
    (ρ : RRule) (refs : List PRef) (q : DReq) : admitQ2 ρ mf mg pf pg sn refs q = false := by
  simp [admitQ2, issueFor2, h, hr]

end EvidenceContracts.Compose2
