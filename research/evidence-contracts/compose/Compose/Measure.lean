import Compose.Stage

/-!
# Measured parts do not compose into a proven bound (Q2)

Pre-registration: `PREREG-COMPOSE.md` §3.3 and §5.2, as amended by `PREREG-COMPOSE-AMEND.md` §5,
§7 and §11 and the re-review response. A per-stage exhaustive record states the maximum over its
measured range at its location. `Separable` (named `tool:separable`) says that the executed
composite equals the composition of the stages as each was run alone; nothing observes it.

The two-stage rule `issue` reads two parts, so in STAGECOND and FUSE `f` is LOCATION's stage `s1`
and `g` its stage `s2`. Stage `s0` changes no value on `R` (LOCATION's `dep_fixture`), and its
record (value 0) is not read by the two-stage rule: the condition set is `cyl s1 gpu ∩ cyl s2 gpu`,
the two assignments `GGG` and `CGG`, not `{GGG}` as registered (a deviation, reported).
-/

namespace EvidenceContracts.Compose

open EvidenceContracts EvidenceContracts.Location

/-! ## Separability and true exhaustive records -/

/-- `tool:separable` for a claim: on its conditions and range the executed composite is the
composition of the stages as run alone. -/
def Separable (execC : Assign → Nat → Nat) (fI gI : Loc → Nat → Nat) (d : DClaim) : Prop :=
  ∀ σ, d.cond σ = true → ∀ x ∈ d.range, execC σ x = gI σ.s2 (fI σ.s1 x)

def sepB (execC : Assign → Nat → Nat) (fI gI : Loc → Nat → Nat) (d : DClaim) : Bool :=
  allAssign.all fun σ => !d.cond σ || d.range.all fun x => execC σ x == gI σ.s2 (fI σ.s1 x)

theorem separable_iff {execC : Assign → Nat → Nat} {fI gI : Loc → Nat → Nat} {d : DClaim} :
    Separable execC fI gI d ↔ sepB execC fI gI d = true := by
  unfold Separable sepB
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h σ _
    cases hc : d.cond σ
    · exact .inl rfl
    · exact .inr (h σ hc)
  · intro h σ hc x hx
    rcases h σ (mem_allAssign σ) with h1 | h1
    · rw [hc] at h1; cases h1
    · exact h1 x hx

/-- An exhaustive record at location `l` over `X` is true: its value is the largest error there. -/
abbrev ExhTrue (impl : Loc → Nat → Nat) (m : Nat → Nat) (l : Loc) (X : Rng) (v : Nat) : Prop :=
  v = lmax (X.map fun x => dist (impl l x) (m x))

theorem exh_bound {impl : Loc → Nat → Nat} {m : Nat → Nat} {l : Loc} {X : Rng} {v : Nat}
    (h : ExhTrue impl m l X v) : BoundOn (impl l) m X v := fun x hx => by
  rw [h]
  exact le_lmax (List.mem_map.2 ⟨x, hx, rfl⟩)

/-- A true exhaustive record of stage `s1` at `l`, with the cylinder of its per-stage record,
gives the per-stage premise of `issuePP_sound` and `measComp_sound_under`. -/
theorem exh_premise_s1 {impl : Loc → Nat → Nat} {m : Nat → Nat} {l : Loc} {X : Rng} {v : Nat}
    (h : ExhTrue impl m l X v) :
    ∀ σ, cyl .s1 l σ = true → BoundOn (impl σ.s1) m X v := fun σ hσ => by
  have : σ.s1 = l := by simpa [cyl, Assign.at] using hσ
  rw [this]
  exact exh_bound h

theorem exh_premise_s2 {impl : Loc → Nat → Nat} {m : Nat → Nat} {l : Loc} {X : Rng} {v : Nat}
    (h : ExhTrue impl m l X v) :
    ∀ σ, cyl .s2 l σ = true → BoundOn (impl σ.s2) m X v := fun σ hσ => by
  have : σ.s2 = l := by simpa [cyl, Assign.at] using hσ
  rw [this]
  exact exh_bound h

/-! ## The universal property -/

/-- **measComp_sound_under.** Under `Separable`, with per-stage bounds at the parts' own
conditions (which a proof gives at every condition of its set and a true exhaustive record at its
one location) and a proven sensitivity premise, the issued value bounds the executed composite at
every condition of its set and every input of its (pulled-back) range. -/
theorem measComp_sound_under {execC : Assign → Nat → Nat} {fI gI : Loc → Nat → Nat}
    {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue mf mg pf pg sn = some d) (hsep : Separable execC fI gI d)
    (hf : ∀ σ, pf.cond σ = true → BoundOn (fI σ.s1) mf pf.range pf.value)
    (hg : ∀ σ, pg.cond σ = true → BoundOn (gI σ.s2) mg pg.range pg.value)
    (hk : sn.kind = .proven) (hs : sn.Valid mg) :
    ∀ σ, d.cond σ = true → ∀ x ∈ d.range, dist (execC σ x) (mg (mf x)) ≤ d.value := by
  intro σ hσ x hx
  rw [hsep σ hσ x hx]
  exact issuePP_sound h hf hg hk hs σ hσ x hx

/-! ## The fixtures of §5.2 -/

/-- LOCATION's stage `s1` model, and `s2`'s. -/
def m1 (x : Nat) : Nat := 7 * x / 10
def m2 (y : Nat) : Nat := y

/-- STAGECOND's per-stage exhaustive records at gpu. -/
def pfSC : Part := ⟨.exhaustiveRun, 1, R, cyl .s1 .gpu⟩
def pgSC : Part := ⟨.exhaustiveRun, 0, List.range 46, cyl .s2 .gpu⟩
def snSC : Sens := .lip .proven 1 R

/-- FUSE: the executed composite departs from the stages' composition at `GGG`, x = 10. -/
def execF (σ : Assign) (x : Nat) : Nat := if σ = GGG ∧ x = 10 then exec σ x + 2 else exec σ x

/-- RUNCOVER: Q1 RANGE's stages, as exhaustive records at gpu. -/
def pfRC : Part := ⟨.exhaustiveRun, 1, R16, cyl .s1 .gpu⟩
def pgRC : Part := ⟨.exhaustiveRun, 0, List.range 8, cyl .s2 .gpu⟩

/-- CANCEL. -/
def fc (x : Nat) : Nat := x / 2 + 1
def gc (y : Nat) : Nat := 3 * y - 3
def r18 : Rng := List.range' 1 8
def pfCA : Part := ⟨.exhaustiveRun, 1, R16, cyl .s1 .gpu⟩
def pgCA : Part := ⟨.exhaustiveRun, 3, r18, cyl .s2 .gpu⟩
def snCA : Sens := .lip .proven 3 R16

/-- SAMPF: `f` sampled at even x. -/
def evens16 : Rng := R16.filter fun x => x % 2 == 0
def pfSF : Part := ⟨.sampledRun, 0, R16, cyl .s1 .gpu⟩

/-! ## Truths -/

/-- STAGECOND: the records are true (s0's too); `maxErr` is 1 at `GGG` and `CGG`, 4 at `GGC`. -/
theorem truth2_STAGECOND : ExhTrue f0 (fun x => x) .gpu R 0 ∧ ExhTrue f1 m1 .gpu R 1 ∧
    ExhTrue f2 m2 .gpu (List.range 46) 0 ∧ LipOn m2 R 1 ∧
    maxErr GGG = 1 ∧ maxErr CGG = 1 ∧ maxErr GGC = 4 := by decide +kernel

/-- FUSE: the composite's error at `GGG`, x = 10, is 2; everywhere else `execF` is `exec`. -/
theorem truth2_FUSE : dist (execF GGG 10) (model 10) = 2 ∧ dist (exec GGG 10) (model 10) = 0 ∧
    (allAssign.all fun σ => R.all fun x => (σ == GGG && x == 10) || execF σ x == exec σ x) =
      true := by decide +kernel

/-- RUNCOVER: the records are true; the composite holds 3 on `[0, 13]`; error 53 at x = 15. -/
theorem truth2_RUNCOVER : ExhTrue cfI cmf .gpu R16 1 ∧ ExhTrue (fun _ => gr) cmg .gpu
      (List.range 8) 0 ∧
    maxAt (comp cfI fun _ => gr) cM (List.range 14) GGG = 3 ∧
    dist (gr (cfI .gpu 15)) (cM 15) = 53 := by decide +kernel

/-- CANCEL: the records are true (1 and 3), and the composite is exact: maximum 0. -/
theorem truth2_CANCEL : ExhTrue (fun _ => fc) cmf .gpu R16 1 ∧ ExhTrue (fun _ => gc) cmg .gpu r18 3 ∧
    maxAt (comp (fun _ => fc) fun _ => gc) cM R16 GGG = 0 := by decide +kernel

/-- SAMPF: the sampled value 0 is the maximum over the even inputs, a true lower bound on the
exhaustive maximum 1; COMPOK's maximum is 4. -/
theorem truth2_SAMPF : lmax (evens16.map fun x => dist (cfI .gpu x) (cmf x)) = 0 ∧
    ExhTrue cfI cmf .gpu R16 1 ∧ 0 ≤ 1 ∧ maxAt (comp cfI cgI) cM R16 GGG = 4 := by decide +kernel

/-! ## Counterexamples and the positive instance -/

/-- **inst_measComp.** STAGECOND's records with `execC = exec`: `Separable` holds, and the issued
value 1 at `GGG` is tight (`maxErr GGG = 1`). -/
theorem inst_measComp : (issue m1 m2 pfSC pgSC snSC).map DClaim.view =
      some ⟨mEstimated, 1, R, [GGG, CGG], [toolSep]⟩ ∧
    (issue m1 m2 pfSC pgSC snSC).map (sepB exec f1 f2) = some true ∧
    (issue m1 m2 pfSC pgSC snSC).map (holdsB exec model) = some true ∧ maxErr GGG = 1 := by
  decide +kernel

/-- **sep_needed** (FUSE): with true records, `Separable` fails and the composed value 1 is not
an upper bound of the executed composite. -/
theorem sep_needed : (issue m1 m2 pfSC pgSC snSC).map (sepB execF f1 f2) = some false ∧
    (issue m1 m2 pfSC pgSC snSC).map (holdsB execF model) = some false := by decide +kernel

/-- **cond_needed** (STAGECOND): with the stages separable at every assignment, the composed
value 1 is false at `GGC`, outside the records' conditions. -/
theorem cond_needed : (allAssign.all fun σ => R.all fun x => exec σ x == f2 σ.s2 (f1 σ.s1 x)) =
      true ∧ 1 < maxErr GGC := by decide +kernel

/-- **runcover_needed** (RUNCOVER): separable by construction, the composed value 3 is false at
x = 15, outside the measured range's coverage. -/
theorem runcover_needed : (issue cmf cmg pfRC pgRC snP).map DClaim.view =
      some ⟨mEstimated, 3, List.range 14, [GGG, CGG], [toolSep]⟩ ∧
    15 ∉ List.range 14 ∧ 3 < dist (comp cfI (fun _ => gr) GGG 15) (cM 15) := by decide +kernel

/-- **cancel_not_observed** (CANCEL): the composed value is 6, while the composite's exhaustive
maximum over the issued range, and over `[0, 15]`, is 0. It is not the observed maximum, and not a
lower bound on it. -/
theorem cancel_not_observed : (issue cmf cmg pfCA pgCA snCA).map (·.value) = some 6 ∧
    (issue cmf cmg pfCA pgCA snCA).map (fun d => maxAt (comp (fun _ => fc) fun _ => gc) cM
      d.range GGG) = some 0 ∧ ¬ (6 ≤ 0) := by decide +kernel

/-- **sampled_not_bound** (SAMPF): the composed value 1 is below the composite's maximum 4, at a
condition of the claim's set, with the stages separable by construction. -/
theorem sampled_not_bound : (issue cmf cmg pfSF pgP snP).map DClaim.view =
      some ⟨mEstimated, 1, R16, [GGG, GGC, CGG, CGC], [toolSep]⟩ ∧
    (issue cmf cmg pfSF pgP snP).map (holdsB (comp cfI cgI) cM) = some false := by
  decide +kernel

/-! ## Mutants of Q2 -/

/-- `MsepDrop`: the claim without `tool:separable`. -/
def MsepDrop (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) []

/-- `Mcond`: the per-stage conditions dropped. -/
def Mcond (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) allC (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) (dAssm pf pg)

/-- `MrunImage`: a measured `g` range checked at the exact intermediate (`Mimage` on run parts). -/
def MrunImage (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  Mimage mf mg pf pg sn

/-- `Mobs`: an exhaustive ∘ exhaustive composite labelled as the observed maximum. -/
def Mobs (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric (fun kf kg => if kf = .exhaustiveRun ∧ kg = .exhaustiveRun then mObserved
      else KD kf kg) pf pg sn) (dAssm pf pg)

/-- `MsmpAsObs`: a sampled part read as exhaustive. -/
def MsmpAsObs (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  let relabel (p : Part) : Part := if p.kind = .sampledRun then { p with kind := .exhaustiveRun } else p
  issue mf mg (relabel pf) (relabel pg) sn

/-- **kill_MsepDrop** (FUSE). The real claim carries `tool:separable`, which FUSE violates; the
mutant's claim names no assumption, so it is an unconditional upper bound (re-review reading),
and it is false. -/
theorem kill_MsepDrop : (issue m1 m2 pfSC pgSC snSC).map (·.assumptions) = some [toolSep] ∧
    (issue m1 m2 pfSC pgSC snSC).map (sepB execF f1 f2) = some false ∧
    (MsepDrop m1 m2 pfSC pgSC snSC).map DClaim.view = some ⟨mEstimated, 1, R, [GGG, CGG], []⟩ ∧
    (MsepDrop m1 m2 pfSC pgSC snSC).map (holdsB execF model) = some false := by decide +kernel

/-- **kill_Mcond** (STAGECOND). The mutant's claim carries `tool:separable`, `Separable` holds
for it, and it is false at `GGC`; the real claim holds. -/
theorem kill_Mcond : (issue m1 m2 pfSC pgSC snSC).map (holdsB exec model) = some true ∧
    (Mcond m1 m2 pfSC pgSC snSC).map DClaim.view =
      some ⟨mEstimated, 1, R, allAssign, [toolSep]⟩ ∧
    (Mcond m1 m2 pfSC pgSC snSC).map (sepB exec f1 f2) = some true ∧
    (Mcond m1 m2 pfSC pgSC snSC).map (holdsB exec model) = some false := by decide +kernel

/-- **kill_MrunImage** (RUNCOVER). The mutant issues over `[0, 15]` with `tool:separable`, which
holds by construction, and the claim is false at x = 15; the real claim holds. -/
theorem kill_MrunImage : (issue cmf cmg pfRC pgRC snP).map (holdsB (comp cfI fun _ => gr) cM) =
      some true ∧
    (MrunImage cmf cmg pfRC pgRC snP).map DClaim.view =
      some ⟨mEstimated, 3, R16, [GGG, CGG], [toolSep]⟩ ∧
    (MrunImage cmf cmg pfRC pgRC snP).map (holdsB (comp cfI fun _ => gr) cM) = some false := by
  decide +kernel

/-- **kill_Mobs** (CANCEL). The mutant labels 6 as the observed maximum; the maximum is 0. -/
theorem kill_Mobs : (issue cmf cmg pfCA pgCA snCA).map (·.metric) = some mEstimated ∧
    (Mobs cmf cmg pfCA pgCA snCA).map (fun d => (d.metric, d.value)) = some (mObserved, 6) ∧
    (Mobs cmf cmg pfCA pgCA snCA).map (fun d => maxAt (comp (fun _ => fc) fun _ => gc) cM
      d.range GGG) = some 0 := by decide +kernel

/-- **kill_MsmpAsObs** (SAMPF). NOT killed against the registered rule. The mutant issues a claim
carrying `tool:separable` that is false while `Separable` holds; but the registered `issue` names
`tool:separable` whenever a run kind is a part (§3.2), the sampled kind included, so on SAMPF it
issues the same claim, field for field. The registered rule therefore also issues a false claim
carrying the assumption. -/
theorem kill_MsmpAsObs : (MsmpAsObs cmf cmg pfSF pgP snP).map DClaim.view =
      some ⟨mEstimated, 1, R16, [GGG, GGC, CGG, CGC], [toolSep]⟩ ∧
    (MsmpAsObs cmf cmg pfSF pgP snP).map (sepB (comp cfI cgI) cfI cgI) = some true ∧
    (MsmpAsObs cmf cmg pfSF pgP snP).map (holdsB (comp cfI cgI) cM) = some false ∧
    (MsmpAsObs cmf cmg pfSF pgP snP).map DClaim.view =
      (issue cmf cmg pfSF pgP snP).map DClaim.view := by decide +kernel

/-- Post hoc. Under the amendment's tier 1 ("an estimated claim that carries `tool:separable` is
a true upper bound whenever `Separable` holds"), the registered rule fails on SAMPF: its claim
carries the assumption, `Separable` holds, and the claim is false. -/
theorem registered_fails_tier1_SAMPF :
    (issue cmf cmg pfSF pgP snP).map (fun d => decide (toolSep ∈ d.assumptions)) = some true ∧
    (issue cmf cmg pfSF pgP snP).map (sepB (comp cfI cgI) cfI cgI) = some true ∧
    (issue cmf cmg pfSF pgP snP).map (holdsB (comp cfI cgI) cM) = some false := by decide +kernel

end EvidenceContracts.Compose
