import Compose2.Cells

/-!
# Mutants of `issue2`, and the replacement for `MsmpAsObs` (§5.4, Q2)

Pre-registration: `PREREG-COMPOSE2.md` §5.4, with its "Review response" section. COMPOSE's 13
mutants of `issue`'s components are rebased on `issue2` (the same component replaced, with
`dAssm2 pf pg sn` in place of `dAssm pf pg`); five are new. Each `kill2_*` theorem states the
output of `issue2` (or `admitQ2`) and the mutant's on the same input, and that they differ, so an
output-equivalent mutant cannot be registered as killed.
-/

namespace EvidenceContracts.Compose2

open EvidenceContracts EvidenceContracts.Location EvidenceContracts.Compose

/-! ## Rebased mutants -/

def Mnaive2 (mf _mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (pg.value + pf.value)
    (dMetric KD pf pg sn) (dAssm2 pf pg sn)

def MLdecl2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  issue2 mf mg pf pg sn.lipDeclAsProven

def Mendpoint2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  issue2 mf mg pf pg sn.monoDeclAsProven

def Mimage2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind)
    (pf.range.filter fun x => decide (mf x ∈ pg.range) &&
      (ball (mf x) pf.value).all fun z => decide (z ∈ sn.S))
    (dCond pf pg) (dValue mf mg pf pg sn) (dMetric KD pf pg sn) (dAssm2 pf pg sn)

def MlipImage2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind)
    (pf.range.filter fun x => (ball (mf x) pf.value).all (fun z => decide (z ∈ pg.range)) &&
      decide (mf x ∈ sn.S))
    (dCond pf pg) (dValue mf mg pf pg sn) (dMetric KD pf pg sn) (dAssm2 pf pg sn)

def MnaiveRange2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (rinter pf.range pg.range) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) (dAssm2 pf pg sn)

def Mwide2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (fun σ => pf.cond σ || pg.cond σ)
    (dValue mf mg pf pg sn) (dMetric KD pf pg sn) (dAssm2 pf pg sn)

def MsepDrop2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) ((dAssm2 pf pg sn).erase toolSep)

def Mcond2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) allC (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) (dAssm2 pf pg sn)

def MrunImage2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  Mimage2 mf mg pf pg sn

def Mobs2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric (fun kf kg => if kf = .exhaustiveRun ∧ kg = .exhaustiveRun then mObserved
      else KD kf kg) pf pg sn) (dAssm2 pf pg sn)

def MobsKeep2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric (fun kf kg => if mrank (metricOf kf) ≤ mrank (metricOf kg) then metricOf kf
      else metricOf kg) pf pg sn) (dAssm2 pf pg sn)

def MkindMax2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric (fun kf kg => if mrank (metricOf kg) ≤ mrank (metricOf kf) then metricOf kf
      else metricOf kg) pf pg sn) (dAssm2 pf pg sn)

/-! ## New mutants -/

/-- A part of kind `a` read as kind `b`; any other part unchanged. -/
def relabelK (a b : Kind) (p : Part) : Part := if p.kind = a then { p with kind := b } else p

/-- **`MsmpAsExh2`** (replaces `MsmpAsObs`): a sampled part read as exhaustive before `issue2`. -/
def MsmpAsExh2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  issue2 mf mg (relabelK .sampledRun .exhaustiveRun pf) (relabelK .sampledRun .exhaustiveRun pg) sn

/-- `MexhAsSmp2`: an exhaustive part read as sampled. -/
def MexhAsSmp2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  issue2 mf mg (relabelK .exhaustiveRun .sampledRun pf) (relabelK .exhaustiveRun .sampledRun pg) sn

/-- `MestAsExh2`: an estimate read as exhaustive. -/
def MestAsExh2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  issue2 mf mg (relabelK .estimate .exhaustiveRun pf) (relabelK .estimate .exhaustiveRun pg) sn

/-- A measured premise read as proven (for the tag only). -/
def measAsProven : Sens → Sens
  | .lip .measured L S => .lip .proven L S
  | .mono .measured S => .mono .proven S
  | s => s

/-- `MsensAny2`: a measured premise tagged as if proven; the metric stays `dMetric`'s. -/
def MsensAny2 (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) (dAssm2 pf pg (measAsProven sn))

/-- `MadmitAny2`: admission against `issue2` without reading the tag (COMPOSE's `issueFor`). -/
def MadmitAny2 (ρ : RRule) (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) (refs : List PRef)
    (q : DReq) : Bool :=
  issueFor (issue2 mf mg pf pg sn) q && refs.all fun r => !blocks ρ mf pf.value pg.value q r

/-! ## Kills -/

/-- **kill2_Mnaive** (COMPOK): proven 2 against a maximum of 4. -/
theorem kill2_Mnaive : (issue2 cmf cmg pfP pgP snP).map DClaim.view =
      some ⟨mProven, 4, R16, allAssign, []⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfP pgP snP) = true ∧
    (Mnaive2 cmf cmg pfP pgP snP).map DClaim.view = some ⟨mProven, 2, R16, allAssign, []⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (Mnaive2 cmf cmg pfP pgP snP) = false ∧
    (Mnaive2 cmf cmg pfP pgP snP).map DClaim.view ≠ (issue2 cmf cmg pfP pgP snP).map DClaim.view := by
  decide +kernel

/-- **kill2_MLdecl** (STEP, `L = 1` declared): `issue2` refuses; the mutant issues proven 1
against an error of 100. -/
theorem kill2_MLdecl : (issue2 cmf mgS pfP pgS (.lip .declared 1 r09)).isNone ∧
    (MLdecl2 cmf mgS pfP pgS (.lip .declared 1 r09)).map DClaim.view =
      some ⟨mProven, 1, R16, allAssign, []⟩ ∧
    tier1B (comp cfI fun _ => mgS) cfI (fun _ => mgS) (fun x => mgS (cmf x))
      (MLdecl2 cmf mgS pfP pgS (.lip .declared 1 r09)) = false := by decide +kernel

/-- **kill2_Mimage** (RANGE): the mutant issues over `[0, 15]`, false at x = 15. -/
theorem kill2_Mimage : (issue2 cmf cmg pfP pgR snP).map DClaim.view =
      some ⟨mProven, 3, List.range 14, allAssign, []⟩ ∧
    (Mimage2 cmf cmg pfP pgR snP).map DClaim.view = some ⟨mProven, 3, R16, allAssign, []⟩ ∧
    tier1B (comp cfI fun _ => gr) cfI (fun _ => gr) cM (Mimage2 cmf cmg pfP pgR snP) = false := by
  decide +kernel

/-- **kill2_MlipImage** (LIPRANGE). -/
theorem kill2_MlipImage : (issue2 cmf gr pfP pgL snL).map DClaim.view =
      some ⟨mProven, 3, List.range 14, allAssign, []⟩ ∧
    (MlipImage2 cmf gr pfP pgL snL).map DClaim.view = some ⟨mProven, 3, R16, allAssign, []⟩ ∧
    tier1B (comp cfI fun _ => gr) cfI (fun _ => gr) (fun x => gr (cmf x))
      (MlipImage2 cmf gr pfP pgL snL) = false := by decide +kernel

/-- **kill2_MnaiveRange** (SCOPEX): `issue2` refuses; the mutant issues proven 3 over `[8, 15]`. -/
theorem kill2_MnaiveRange : (issue2 cmf cmg pfP pgX snX).isNone ∧
    (MnaiveRange2 cmf cmg pfP pgX snX).map DClaim.view = some ⟨mProven, 3, r815, allAssign, []⟩ ∧
    tier1B (comp cfI fun _ => gx) cfI (fun _ => gx) cM (MnaiveRange2 cmf cmg pfP pgX snX) =
      false := by decide +kernel

/-- **kill2_Mendpoint** (NONMONO): `issue2` refuses; the mutant issues proven 2 over `[10, 11]`. -/
theorem kill2_Mendpoint : (issue2 cmf mgn pfN pgN snN).isNone ∧
    (Mendpoint2 cmf mgn pfN pgN snN).map DClaim.view =
      some ⟨mProven, 2, [10, 11], allAssign, []⟩ ∧
    tier1B (comp fn fun _ => mgn) fn (fun _ => mgn) (fun x => mgn (cmf x))
      (Mendpoint2 cmf mgn pfN pgN snN) = false := by decide +kernel

/-- **kill2_Mwide** (SCOPECOND): the union admits `GGG`, error 4 > 3. -/
theorem kill2_Mwide : (issue2 cmf cmg pfC pgC snP).map DClaim.view =
      some ⟨mProven, 3, R16, [GGC, CGC], []⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfC pgC snP) = true ∧
    (Mwide2 cmf cmg pfC pgC snP).map DClaim.view =
      some ⟨mProven, 3, R16, [GGG, GGC, GCC, CGG, CGC, CCC], []⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (Mwide2 cmf cmg pfC pgC snP) = false := by decide +kernel

/-- **kill2_MsepDrop** (FUSE): without `tool:separable` the claim reads as an unconditional bound,
and it is false (error 2 at x = 10). -/
theorem kill2_MsepDrop : (issue2 m1 m2 pfSC pgSC snSC).map DClaim.view =
      some ⟨mEstimated, 1, R, [GGG, CGG], [toolSep]⟩ ∧
    tier1B execF f1 f2 model (issue2 m1 m2 pfSC pgSC snSC) = true ∧
    (MsepDrop2 m1 m2 pfSC pgSC snSC).map DClaim.view = some ⟨mEstimated, 1, R, [GGG, CGG], []⟩ ∧
    (MsepDrop2 m1 m2 pfSC pgSC snSC).map reading2 = some .bound ∧
    tier1B execF f1 f2 model (MsepDrop2 m1 m2 pfSC pgSC snSC) = false := by decide +kernel

/-- **kill2_Mcond** (STAGECOND): the mutant's separable claim at all 8 assignments is false at
`GGC` while `Separable` holds for it. -/
theorem kill2_Mcond : (issue2 m1 m2 pfSC pgSC snSC).map DClaim.view =
      some ⟨mEstimated, 1, R, [GGG, CGG], [toolSep]⟩ ∧
    tier1B exec f1 f2 model (issue2 m1 m2 pfSC pgSC snSC) = true ∧
    (Mcond2 m1 m2 pfSC pgSC snSC).map DClaim.view =
      some ⟨mEstimated, 1, R, allAssign, [toolSep]⟩ ∧
    (Mcond2 m1 m2 pfSC pgSC snSC).map (sepB exec f1 f2) = some true ∧
    tier1B exec f1 f2 model (Mcond2 m1 m2 pfSC pgSC snSC) = false := by decide +kernel

/-- **kill2_MrunImage** (RUNCOVER): the mutant's separable claim over `[0, 15]` is false at 15. -/
theorem kill2_MrunImage : (issue2 cmf cmg pfRC pgRC snP).map DClaim.view =
      some ⟨mEstimated, 3, List.range 14, cGG, [toolSep]⟩ ∧
    tier1B (comp cfI fun _ => gr) cfI (fun _ => gr) cM (issue2 cmf cmg pfRC pgRC snP) = true ∧
    (MrunImage2 cmf cmg pfRC pgRC snP).map DClaim.view =
      some ⟨mEstimated, 3, R16, cGG, [toolSep]⟩ ∧
    tier1B (comp cfI fun _ => gr) cfI (fun _ => gr) cM (MrunImage2 cmf cmg pfRC pgRC snP) =
      false := by decide +kernel

/-- **kill2_Mobs** (CANCEL): "observed 6"; the maximum is 0. -/
theorem kill2_Mobs : (issue2 cmf cmg pfCA pgCA snCA).map DClaim.view =
      some ⟨mEstimated, 6, r415, cGG, [toolSep]⟩ ∧
    (Mobs2 cmf cmg pfCA pgCA snCA).map DClaim.view = some ⟨mObserved, 6, r415, cGG, [toolSep]⟩ ∧
    (Mobs2 cmf cmg pfCA pgCA snCA).map reading2 = some .observed ∧
    tier1B (comp (fun _ => fc) fun _ => gc) (fun _ => fc) (fun _ => gc) cM
      (Mobs2 cmf cmg pfCA pgCA snCA) = false := by decide +kernel

/-- **kill2_MobsKeep** (CANCEL, `f` a proof): "observed 6"; the maximum is 0. -/
theorem kill2_MobsKeep : (issue2 cmf cmg pfCAP pgCA snCA).map DClaim.view =
      some ⟨mEstimated, 6, r415, cS2G, [toolSep]⟩ ∧
    tier1B (comp (fun _ => fc) fun _ => gc) (fun _ => fc) (fun _ => gc) cM
      (issue2 cmf cmg pfCAP pgCA snCA) = true ∧
    (MobsKeep2 cmf cmg pfCAP pgCA snCA).map DClaim.view =
      some ⟨mObserved, 6, r415, cS2G, [toolSep]⟩ ∧
    tier1B (comp (fun _ => fc) fun _ => gc) (fun _ => fc) (fun _ => gc) cM
      (MobsKeep2 cmf cmg pfCAP pgCA snCA) = false := by decide +kernel

/-- **kill2_MkindMax** (P∘E): `issue2` issues a claim that asserts nothing; the mutant's proven
metric asserts a bound of 3 against a maximum of 4. -/
theorem kill2_MkindMax : (issue2 cmf cmg pfP gE snP).map DClaim.view =
      some ⟨mEstimated, 3, R16, cS2G, [noBound]⟩ ∧
    (issue2 cmf cmg pfP gE snP).map reading2 = some .nothing ∧
    (MkindMax2 cmf cmg pfP gE snP).map DClaim.view = some ⟨mProven, 3, R16, cS2G, [noBound]⟩ ∧
    (MkindMax2 cmf cmg pfP gE snP).map reading2 = some .bound ∧
    tier1B (comp cfI cgI) cfI cgI cM (MkindMax2 cmf cmg pfP gE snP) = false := by decide +kernel

/-- **kill2_MsmpAsExh** (SAMPF). `issue2` issues a claim that asserts nothing; the mutant issues a
separable claim that is false while `Separable` holds. On the 16 cells the mutant differs from
`issue2` exactly on P∘S, O∘S, S∘P, S∘O and S∘S, and fails tier 1 on all five
(`mutant_cells`, post hoc). -/
theorem kill2_MsmpAsExh : (issue2 cmf cmg pfSF pgP snP).map DClaim.view =
      some ⟨mEstimated, 1, R16, cS1G, [noBound]⟩ ∧
    (MsmpAsExh2 cmf cmg pfSF pgP snP).map DClaim.view =
      some ⟨mEstimated, 1, R16, cS1G, [toolSep]⟩ ∧
    (MsmpAsExh2 cmf cmg pfSF pgP snP).map (sepB (comp cfI cgI) cfI cgI) = some true ∧
    tier1B (comp cfI cgI) cfI cgI cM (MsmpAsExh2 cmf cmg pfSF pgP snP) = false := by
  decide +kernel

/-- **kill2_MexhAsSmp** (STAGECOND; and the three separable cells). The mutant passes tier 1:
where `issue2` issues a true separable bound it issues a claim that asserts nothing. With both
parts exhaustive and the premise proven, it reads `nothing`, which flips the `⇐` direction of
`issue2_reading_table`'s `boundSep` line; and on P∘O, O∘P and O∘O it issues no bound where
`issue2` issues a true one (the cells of `rexhAsSmp_loses_tier4`). On the 16 cells it differs
from `issue2` exactly on those three (`mutant_cells`, post hoc). -/
theorem kill2_MexhAsSmp : (issue2 m1 m2 pfSC pgSC snSC).map DClaim.view =
      some ⟨mEstimated, 1, R, [GGG, CGG], [toolSep]⟩ ∧
    (issue2 m1 m2 pfSC pgSC snSC).map (fun d => (reading2 d, sepB exec f1 f2 d, holdsB exec model d)) =
      some (.boundSep, true, true) ∧
    (MexhAsSmp2 m1 m2 pfSC pgSC snSC).map DClaim.view =
      some ⟨mEstimated, 1, R, [GGG, CGG], [noBound]⟩ ∧
    (MexhAsSmp2 m1 m2 pfSC pgSC snSC).map reading2 = some .nothing ∧
    tier1B exec f1 f2 model (MexhAsSmp2 m1 m2 pfSC pgSC snSC) = true ∧
    pfSC.kind = .exhaustiveRun ∧ pgSC.kind = .exhaustiveRun ∧ snSC.kind = .proven ∧
    ([(pfP, gO), (fO, pgP), (fO, gO)].map fun c =>
      ((MexhAsSmp2 cmf cmg c.1 c.2 snP).map reading2,
        (issue2 cmf cmg c.1 c.2 snP).map fun d => (reading2 d, holdsB (comp cfI cgI) cM d))) =
      List.replicate 3 (some .nothing, some (.boundSep, true)) := by decide +kernel

/-- **kill2_MestAsExh** (O∘E). The mutant reads the estimate as exhaustive and issues a separable
3 against a maximum of 4. On the 16 cells it differs from `issue2` exactly on P∘E, O∘E, E∘P, E∘O
and E∘E, and fails tier 1 on all five (`mutant_cells`, post hoc). -/
theorem kill2_MestAsExh : (issue2 cmf cmg fO gE snP).map DClaim.view =
      some ⟨mEstimated, 3, R16, cGG, [noBound]⟩ ∧
    (MestAsExh2 cmf cmg fO gE snP).map DClaim.view = some ⟨mEstimated, 3, R16, cGG, [toolSep]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (MestAsExh2 cmf cmg fO gE snP) = false := by decide +kernel

/-- **kill2_MsensAny** (STEP, `L = 0` measured): untagged, the mutant's claim reads as a bound and
is false (error 100). -/
theorem kill2_MsensAny : (issue2 cmf mgS pfP pgS (.lip .measured 0 r09)).map DClaim.view =
      some ⟨mEstimated, 0, R16, allAssign, [noBound]⟩ ∧
    (MsensAny2 cmf mgS pfP pgS (.lip .measured 0 r09)).map DClaim.view =
      some ⟨mEstimated, 0, R16, allAssign, []⟩ ∧
    (MsensAny2 cmf mgS pfP pgS (.lip .measured 0 r09)).map reading2 = some .bound ∧
    tier1B (comp cfI fun _ => mgS) cfI (fun _ => mgS) (fun x => mgS (cmf x))
      (MsensAny2 cmf mgS pfP pgS (.lip .measured 0 r09)) = false := by decide +kernel

/-- The request of `kill2_MadmitAny`. -/
def qSF : DReq := ⟨R16, 1⟩

/-- **kill2_MadmitAny** (SAMPF): `admitQ2` refuses the request against a claim that asserts
nothing; the mutant admits it, and the request is false (4 at x = 1). Tier 1 does not stop the
mutant (it issues nothing new); it flips `admit_nothing_refused`. -/
theorem kill2_MadmitAny : admitQ2 .transport cmf cmg pfSF pgP snP [] qSF = false ∧
    MadmitAny2 .transport cmf cmg pfSF pgP snP [] qSF = true ∧
    (issue2 cmf cmg pfSF pgP snP).map reading2 = some .nothing ∧
    reqB (cfI .gpu) (cgI .gpu) qSF = false ∧ dist (cgI .gpu (cfI .gpu 1)) (cM 1) = 4 := by
  decide +kernel

/-! ## Q2's obligations for the replacement -/

/-- **msmp2_differs** [eval]. -/
theorem msmp2_differs : (MsmpAsExh2 cmf cmg pfSF pgP snP).map DClaim.view =
      some ⟨mEstimated, 1, R16, cS1G, [toolSep]⟩ ∧
    (issue2 cmf cmg pfSF pgP snP).map DClaim.view = some ⟨mEstimated, 1, R16, cS1G, [noBound]⟩ ∧
    (MsmpAsExh2 cmf cmg pfSF pgP snP).map DClaim.view ≠
      (issue2 cmf cmg pfSF pgP snP).map DClaim.view := by decide +kernel

theorem relabelK_of_ne {a b : Kind} {p : Part} (h : p.kind ≠ a) : relabelK a b p = p := if_neg h

/-- **msmp2_agrees_off_sampled** [proof]. If neither part is sampled, the mutant is `issue2`. -/
theorem msmp2_agrees_off_sampled {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens}
    (hf : pf.kind ≠ .sampledRun) (hg : pg.kind ≠ .sampledRun) :
    MsmpAsExh2 mf mg pf pg sn = issue2 mf mg pf pg sn := by
  unfold MsmpAsExh2
  rw [relabelK_of_ne hf, relabelK_of_ne hg]

/-- **msmpAsObs_equiv_issue** [proof]. COMPOSE's `MsmpAsObs` is COMPOSE's `issue` on every input:
relabelling sampled as exhaustive changes neither `KD` (proven only for proof ∘ proof) nor
`isRun`, the only ways `issue` reads a kind. -/
theorem msmpAsObs_equiv_issue (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) :
    MsmpAsObs mf mg pf pg sn = issue mf mg pf pg sn := by
  obtain ⟨kf, vf, rf, cf⟩ := pf
  obtain ⟨kg, vg, rg, cg⟩ := pg
  cases kf <;> cases kg <;> rfl

/-- Post hoc. Where the three relabelling mutants differ from `issue2` on the 16 cells, and their
`tier1B` there (the information of §5.4, stated in the kill theorems' docstrings). -/
theorem mutant_cells :
    diffGrid MsmpAsExh2 = [false, false, true, false, false, false, true, false,
      true, true, true, false, false, false, false, false] ∧
    t1grid MsmpAsExh2 = [true, true, false, true, true, true, false, true,
      false, false, false, true, true, true, true, true] ∧
    diffGrid MestAsExh2 = [false, false, false, true, false, false, false, true,
      false, false, false, false, true, true, false, true] ∧
    t1grid MestAsExh2 = [true, true, true, false, true, true, true, false,
      true, true, true, true, false, false, true, false] ∧
    diffGrid MexhAsSmp2 = [false, true, false, false, true, true, false, false,
      false, false, false, false, false, false, false, false] ∧
    t1grid MexhAsSmp2 = List.replicate 16 true := by decide +kernel

end EvidenceContracts.Compose2
