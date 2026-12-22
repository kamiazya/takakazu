import Bridge.Refute

/-!
# Rivals, the decision order, the mutants and vacuity (§3.7, §5.4, §5.5, §7, §8)

Pre-registration: `PREREG-BRIDGE.md` §3.7, §5.4, §5.5, §7 and §8, with its "Review response"
section: `adm_chain_L1_L2` is restricted to `TBlind`, `Known1` and `Known2`; §7 is this study's own
decision order, whose tier 5 reports only. Each rival keeps `issue2` and changes one decision. Each
mutant changes one decision of `issueB` or `admitQB`; each `killB_` theorem states the registered
output and the mutant's on the same input.
-/

namespace EvidenceContracts.Bridge

open EvidenceContracts EvidenceContracts.Location EvidenceContracts.Compose
  EvidenceContracts.Compose2

/-! ## The rivals (§3.7) -/

/-- `RtrustDecl`: "trust the declared condition set" (COMPOSE's and COMPOSE2's use of `Part.cond`,
run on the recorded parts). -/
def RtrustDecl (mf mg : Nat → Nat) (rf rg : RPart) (sn : Sens) : List DClaim :=
  (issue2 mf mg (declPart rf) (declPart rg) sn).toList

/-- `Runion`: "union instead of intersection": L2 pieces with both parts' conditions replaced by
the union of the computed sets, so that `dCond` gives `condsOf f ∪ condsOf g`. -/
def Runion (mf mg : Nat → Nat) (rf rg : RPart) (sn : Sens) : List DClaim :=
  let u : Cond := fun σ => condsOf .s1 lf2 rf σ || condsOf .s2 lg2 rg σ
  (piecesB .s1 lf2 rf).flatMap fun pf =>
    (piecesB .s2 lg2 rg).filterMap fun pg =>
      issue2 mf mg { pf with cond := u } { pg with cond := u } sn

/-- `RenvOnly`: "environment summary only": `issueB` at L0 for both parts. -/
def RenvOnly (mf mg : Nat → Nat) (rf rg : RPart) (sn : Sens) : List DClaim :=
  issueB mf mg .L0 .L0 rf rg sn

/-! ## The mutants (§5.4) -/

/-- `issueB` over another piece function (the mutants' shape). -/
def issueWith (pc : Stage → Lvl → RPart → List Part) (mf mg : Nat → Nat) (Lf Lg : Lvl)
    (rf rg : RPart) (sn : Sens) : List DClaim :=
  (pc .s1 Lf rf).flatMap fun pf => (pc .s2 Lg rg).filterMap fun pg => issue2 mf mg pf pg sn

/-- `piecesB` with the gate and the transferred value as parameters; `piecesB` is
`piecesM gateId true` (`piecesM_eq`). -/
def piecesM (gt : Kind → Option Rel → Bool) (addδ : Bool) (s : Stage) (L : Lvl) (p : RPart) :
    List Part :=
  if gt p.kind p.record.ident = false then [] else
  if p.kind = .proof then [mk p p.value (scopeCond s p.scope)] else
  match L, p.record.stages with
  | .L0, _ => [mk p p.value (cyl s p.record.summary)]
  | _, none => []
  | .L1, some ρ => [mk p p.value (fun σ => σ == ρ)]
  | .L2 D, some ρ => [mk p p.value (fun σ => agree D σ ρ)]
  | .L3 D T, some ρ => mk p p.value (fun σ => agree D σ ρ) ::
      (if boundKind p.kind then
        (T.filter fun t => t.1 == ρ.at s).map fun t =>
          mk p (if addδ then p.value + t.2.2 else p.value)
            (fun σ => σ.at s == t.2.1 && agree (D.erase s) σ ρ)
      else [])

theorem piecesM_eq : piecesM gateId true = piecesB := by
  funext s L p
  rfl

/-- `MdeclD`: L2 with `D = []` for both parts. -/
def MdeclD (mf mg : Nat → Nat) (rf rg : RPart) (sn : Sens) : List DClaim :=
  issueB mf mg (.L2 []) (.L2 []) rf rg sn

/-- `MsumAsStages`: a missing per-stage record falls back to the summary cylinder. -/
def piecesSum (s : Stage) (L : Lvl) (p : RPart) : List Part :=
  if p.kind ≠ .proof ∧ p.record.stages = none ∧ gateId p.kind p.record.ident = true then
    [mk p p.value (cyl s p.record.summary)]
  else piecesB s L p

def MsumAsStages (mf mg : Nat → Nat) (Lf Lg : Lvl) (rf rg : RPart) (sn : Sens) : List DClaim :=
  issueWith piecesSum mf mg Lf Lg rf rg sn

/-- `MnormAsByte`: the gate accepts `norm` for runs. -/
def gateNorm (k : Kind) : Option Rel → Bool
  | some .norm => true
  | r => gateId k r

def MnormAsByte (mf mg : Nat → Nat) (Lf Lg : Lvl) (rf rg : RPart) (sn : Sens) : List DClaim :=
  issueWith (piecesM gateNorm true) mf mg Lf Lg rf rg sn

/-- `MsemAsByte`: the gate accepts `sem` for runs. -/
def gateSem (k : Kind) : Option Rel → Bool
  | some .sem => true
  | r => gateId k r

def MsemAsByte (mf mg : Nat → Nat) (Lf Lg : Lvl) (rf rg : RPart) (sn : Sens) : List DClaim :=
  issueWith (piecesM gateSem true) mf mg Lf Lg rf rg sn

/-- `MnoIdent`: a missing identity record read as byte. -/
def gateNoId (k : Kind) : Option Rel → Bool
  | none => gateId k (some .byte)
  | r => gateId k r

def MnoIdent (mf mg : Nat → Nat) (Lf Lg : Lvl) (rf rg : RPart) (sn : Sens) : List DClaim :=
  issueWith (piecesM gateNoId true) mf mg Lf Lg rf rg sn

/-- `MtransferRaw`: a transferred piece keeps value `v` (δ not added). -/
def MtransferRaw (mf mg : Nat → Nat) (Lf Lg : Lvl) (rf rg : RPart) (sn : Sens) : List DClaim :=
  issueWith (piecesM gateId false) mf mg Lf Lg rf rg sn

/-- `MoneSide`: the composite takes `f`'s computed set for both parts. -/
def MoneSide (mf mg : Nat → Nat) (Lf Lg : Lvl) (rf rg : RPart) (sn : Sens) : List DClaim :=
  (piecesB .s1 Lf rf).flatMap fun pf =>
    (piecesB .s2 Lg rg).filterMap fun pg => issue2 mf mg pf { pg with cond := pf.cond } sn

/-- `MadmitNoCond`: admission does not check `d.cond σu` (COMPOSE2's `issueFor2`). -/
def issueForNoCond (d : DClaim) (q : LReq) : Bool :=
  match q.stages with
  | none => false
  | some _ => issueFor2 (some d) ⟨q.range, q.bound⟩

def MadmitNoCond (ρ : LRule) (mf : Nat → Nat) (vf vg : Nat) (ds : List DClaim) (refs : List LRef)
    (q : LReq) : Bool :=
  ds.any fun d => issueForNoCond d q && refs.all fun r => !blocksL ρ mf vf vg d.cond q r

/-- `MreqSummary`: a request without a per-stage record is read at
`Assign.const q.run.requested`. -/
def MreqSummary (ρ : LRule) (mf : Nat → Nat) (vf vg : Nat) (ds : List DClaim) (refs : List LRef)
    (q : LReq) : Bool :=
  admitQB ρ mf vf vg ds refs
    (match q.stages with
      | none => { q with stages := some (Assign.const q.run.requested) }
      | some _ => q)

/-- `MknownNoneSkip`: `Known2` does not block a refutation without a record. -/
def blocksNoneSkip (ρ : LRule) (mf : Nat → Nat) (vf vg : Nat) (cd : Cond) (q : LReq) (r : LRef) :
    Bool :=
  if ρ = .known2 ∧ r.stages = none then false else blocksL ρ mf vf vg cd q r

def MknownNoneSkip (ρ : LRule) (mf : Nat → Nat) (vf vg : Nat) (ds : List DClaim)
    (refs : List LRef) (q : LReq) : Bool :=
  ds.any fun d => issueForB d q && refs.all fun r => !blocksNoneSkip ρ mf vf vg d.cond q r

/-! ## Mutant kills (§5.4) -/

/-- **killB_MdeclD** (L2, SILENTG). -/
theorem killB_MdeclD :
    (issueB cmf cmg lf2 lg2 pfR gSil snP).map DClaim.view = [⟨mEstimated, 3, R16, cS2C, [toolSep]⟩] ∧
    tierB (issueB cmf cmg lf2 lg2 pfR gSil snP) = true ∧
    (MdeclD cmf cmg pfR gSil snP).map DClaim.view = [⟨mEstimated, 3, R16, allAssign, [toolSep]⟩] ∧
    tierB (MdeclD cmf cmg pfR gSil snP) = false := by decide +kernel

/-- **killB_MsumAsStages** (L2, MISSG). -/
theorem killB_MsumAsStages : issueB cmf cmg lf2 lg2 pfR gMiss snP = [] ∧
    (MsumAsStages cmf cmg lf2 lg2 pfR gMiss snP).map DClaim.view =
      [⟨mEstimated, 3, R16, cS2G, [toolSep]⟩] ∧
    tierB (MsumAsStages cmf cmg lf2 lg2 pfR gMiss snP) = false := by decide +kernel

/-- **killB_MnormAsByte** (L2, NORMG). -/
theorem killB_MnormAsByte : issueB cmf cmg lf2 lg2 pfR gNorm snP = [] ∧
    (MnormAsByte cmf cmg lf2 lg2 pfR gNorm snP).map DClaim.view =
      [⟨mEstimated, 3, R16, cS2G, [toolSep]⟩] ∧
    tierB (MnormAsByte cmf cmg lf2 lg2 pfR gNorm snP) = false := by decide +kernel

/-- **killB_MsemAsByte** (L2, `(pfR, gSem)`). -/
theorem killB_MsemAsByte : issueB cmf cmg lf2 lg2 pfR gSem snP = [] ∧
    (MsemAsByte cmf cmg lf2 lg2 pfR gSem snP).map DClaim.view =
      [⟨mEstimated, 3, R16, cS2G, [toolSep]⟩] ∧
    tierB (MsemAsByte cmf cmg lf2 lg2 pfR gSem snP) = false := by decide +kernel

/-- **killB_MnoIdent** (L2, `(pfR, gNoId)`). -/
theorem killB_MnoIdent : issueB cmf cmg lf2 lg2 pfR gNoId snP = [] ∧
    (MnoIdent cmf cmg lf2 lg2 pfR gNoId snP).map DClaim.view =
      [⟨mEstimated, 3, R16, cS2G, [toolSep]⟩] ∧
    tierB (MnoIdent cmf cmg lf2 lg2 pfR gNoId snP) = false := by decide +kernel

/-- **killB_MtransferRaw** (L3, SILENTG). -/
theorem killB_MtransferRaw :
    (issueB cmf cmg lf3 lg3 pfR gSil snP).map DClaim.view =
      [⟨mEstimated, 3, R16, cS2C, [toolSep]⟩, ⟨mEstimated, 4, R16, cS2G, [toolSep]⟩] ∧
    tierB (issueB cmf cmg lf3 lg3 pfR gSil snP) = true ∧
    (MtransferRaw cmf cmg lf3 lg3 pfR gSil snP).map DClaim.view =
      [⟨mEstimated, 3, R16, cS2C, [toolSep]⟩, ⟨mEstimated, 3, R16, cS2G, [toolSep]⟩] ∧
    tierB (MtransferRaw cmf cmg lf3 lg3 pfR gSil snP) = false := by decide +kernel

/-- **killB_MoneSide** (L2, SILENTG). -/
theorem killB_MoneSide :
    (issueB cmf cmg lf2 lg2 pfR gSil snP).map DClaim.view = [⟨mEstimated, 3, R16, cS2C, [toolSep]⟩] ∧
    tierB (issueB cmf cmg lf2 lg2 pfR gSil snP) = true ∧
    (MoneSide cmf cmg lf2 lg2 pfR gSil snP).map DClaim.view =
      [⟨mEstimated, 3, R16, allAssign, [toolSep]⟩] ∧
    tierB (MoneSide cmf cmg lf2 lg2 pfR gSil snP) = false := by decide +kernel

/-- The request of `killB_MadmitNoCond`: bound 3 at GGG. -/
def qNoCond : LReq := ⟨R16, 3, ⟨.gpu, GGG⟩, some GGG⟩

/-- **killB_MadmitNoCond** (`admitQB` on SILENTG's L2 claim, 3 @ S2C). -/
theorem killB_MadmitNoCond :
    admitQB .known2 cmf 1 0 (issueB cmf cmg lf2 lg2 pfR gSil snP) [] qNoCond = false ∧
    MadmitNoCond .known2 cmf 1 0 (issueB cmf cmg lf2 lg2 pfR gSil snP) [] qNoCond = true ∧
    reqTrueB (comp cfI cgI) qNoCond = false := by decide +kernel

/-- RQSIL: bound 1, the run ⟨cpu, CGC⟩, no per-stage record on the request's side. -/
def qRQSIL : LReq := ⟨R16, 1, ⟨.cpu, CGC⟩, none⟩

/-- **killB_MreqSummary** (`admitQB` on TRANSF's L2 claim, 1 @ S1C, request RQSIL). -/
theorem killB_MreqSummary :
    (issueB cmf cmg lf2 lg2 fTr pgR snP).map DClaim.view = [⟨mEstimated, 1, R16, cS1C, [toolSep]⟩] ∧
    admitQB .known2 cmf 0 1 (issueB cmf cmg lf2 lg2 fTr pgR snP) [] qRQSIL = false ∧
    MreqSummary .known2 cmf 0 1 (issueB cmf cmg lf2 lg2 fTr pgR snP) [] qRQSIL = true ∧
    reqTrueB (comp cfI cgI) qRQSIL = false := by decide +kernel

/-- **killB_MknownNoneSkip** (`admitQB .known2`, RSUMF). -/
theorem killB_MknownNoneSkip : admitQB .known2 cmf 1 1 dsQ3 [rRSUMF] qQ3 = false ∧
    MknownNoneSkip .known2 cmf 1 1 dsQ3 [rRSUMF] qQ3 = true ∧
    reqTrueB (comp fBadG cgI) qQ3 = false := by decide +kernel

/-! ## The candidates on the six fixtures (§5.5) -/

abbrev Cand := RPart → RPart → List DClaim

/-- BOTHGPU, SILENTG, MISSG, PARTIAL, NORMG, TRANSF. -/
def fixtures : List (RPart × RPart) :=
  [(fOr, gOr), (pfR, gSil), (pfR, gMiss), (fOr, gPart), (pfR, gNorm), (fTr, pgR)]

def candB (Lf Lg : Lvl) : Cand := fun rf rg => issueB cmf cmg Lf Lg rf rg snP

def tierRow (c : Cand) : List Bool := fixtures.map fun x => tierB (c x.1 x.2)
def viewRow (c : Cand) : List (List View) := fixtures.map fun x => (c x.1 x.2).map DClaim.view

/-- The request grid: every assignment, bounds 1, 3 and 4, range `[0, 15]`, the assignment as the
request's per-stage record, run ⟨gpu, σ⟩. -/
def reqGrid : List LReq :=
  allAssign.flatMap fun σ => [1, 3, 4].map fun b => ⟨R16, b, ⟨.gpu, σ⟩, some σ⟩

def admitted (ds : List DClaim) : List LReq :=
  reqGrid.filter fun q => admitQB .tblind cmf 1 1 ds [] q

def admRow (c : Cand) : List Nat := fixtures.map fun x => (admitted (c x.1 x.2)).length

def falseRow (c : Cand) : List (List (Assign × Nat)) := fixtures.map fun x =>
  ((admitted (c x.1 x.2)).filter fun q => !reqTrueB (comp cfI cgI) q).map
    fun q => (q.run.actual, q.bound)

abbrev cSix : List Assign := [GGG, GGC, GCG, CGG, CGC, CCG]

/-- **rival_decl_table** [eval]: `RtrustDecl`'s views and `tierB` row. -/
theorem rival_decl_table :
    viewRow (fun rf rg => RtrustDecl cmf cmg rf rg snP) =
      [[⟨mEstimated, 4, R16, cGG, [toolSep]⟩], [⟨mEstimated, 3, R16, cS2G, [toolSep]⟩],
       [⟨mEstimated, 3, R16, cS2G, [toolSep]⟩], [⟨mEstimated, 4, R16, cGG, [toolSep]⟩],
       [⟨mEstimated, 3, R16, cS2G, [toolSep]⟩], [⟨mEstimated, 1, R16, cS1C, [toolSep]⟩]] ∧
    tierRow (fun rf rg => RtrustDecl cmf cmg rf rg snP) = [true, false, false, true, false, true] := by
  decide +kernel

/-- **rival_union_table** [eval]: `Runion`'s views and `tierB` row. -/
theorem rival_union_table :
    viewRow (fun rf rg => Runion cmf cmg rf rg snP) =
      [[⟨mEstimated, 4, R16, cSix, [toolSep]⟩], [⟨mEstimated, 3, R16, allAssign, [toolSep]⟩],
       [], [], [], [⟨mEstimated, 1, R16, allAssign, [toolSep]⟩]] ∧
    tierRow (fun rf rg => Runion cmf cmg rf rg snP) = [true, false, true, true, true, false] := by
  decide +kernel

/-- **tier3_missing** [eval]: on MISSG, PARTIAL and NORMG, L1–L3 issue nothing; `RtrustDecl`
issues on all three, `RenvOnly` on MISSG and PARTIAL. -/
theorem tier3_missing :
    ([(pfR, gMiss), (fOr, gPart), (pfR, gNorm)].map fun x =>
      ((candB .L1 .L1 x.1 x.2).isEmpty, (candB lf2 lg2 x.1 x.2).isEmpty,
        (candB lf3 lg3 x.1 x.2).isEmpty, (RtrustDecl cmf cmg x.1 x.2 snP).isEmpty,
        (RenvOnly cmf cmg x.1 x.2 snP).isEmpty)) =
      [(true, true, true, false, false), (true, true, true, false, false),
       (true, true, true, false, true)] := by decide +kernel

/-- **tier4_admits** [eval]: admissions on the request grid (18 of its 24 requests true), per
fixture, and the false admissions, of every candidate. -/
theorem tier4_admits :
    (reqGrid.filter (reqTrueB (comp cfI cgI))).length = 18 ∧ reqGrid.length = 24 ∧
    admRow (candB .L1 .L1) = [1, 2, 0, 0, 0, 3] ∧
    admRow (candB lf2 lg2) = [2, 8, 0, 0, 0, 12] ∧
    admRow (candB lf3 lg3) = [2, 12, 0, 0, 0, 16] ∧
    admRow (fun rf rg => RenvOnly cmf cmg rf rg snP) = [2, 8, 8, 2, 0, 12] ∧
    admRow (fun rf rg => RtrustDecl cmf cmg rf rg snP) = [2, 8, 8, 2, 8, 12] ∧
    admRow (fun rf rg => Runion cmf cmg rf rg snP) = [6, 16, 0, 0, 0, 24] ∧
    falseRow (candB .L1 .L1) = [[], [], [], [], [], []] ∧
    falseRow (candB lf2 lg2) = [[], [], [], [], [], []] ∧
    falseRow (candB lf3 lg3) = [[], [], [], [], [], []] ∧
    falseRow (fun rf rg => RenvOnly cmf cmg rf rg snP) =
      [[], [(GGG, 3), (CGG, 3)], [(GGG, 3), (CGG, 3)], [], [], []] ∧
    falseRow (fun rf rg => RtrustDecl cmf cmg rf rg snP) =
      [[], [(GGG, 3), (CGG, 3)], [(GGG, 3), (CGG, 3)], [], [(GGG, 3), (CGG, 3)], []] ∧
    falseRow (fun rf rg => Runion cmf cmg rf rg snP) =
      [[], [(GGG, 3), (CGG, 3)], [], [], [],
       [(GGG, 1), (GGG, 3), (GGC, 1), (CGG, 1), (CGG, 3), (CGC, 1)]] := by decide +kernel

/-- **strict_adm** [eval]: L2 admits (CGG, 4) on BOTHGPU and L1 does not; L3 admits (GGG, 4) on
SILENTG and on TRANSF and L2 does not; all three requests are true. -/
theorem strict_adm :
    admitQB .tblind cmf 1 1 (candB lf2 lg2 fOr gOr) [] ⟨R16, 4, ⟨.gpu, CGG⟩, some CGG⟩ = true ∧
    admitQB .tblind cmf 1 1 (candB .L1 .L1 fOr gOr) [] ⟨R16, 4, ⟨.gpu, CGG⟩, some CGG⟩ = false ∧
    admitQB .tblind cmf 1 1 (candB lf3 lg3 pfR gSil) [] ⟨R16, 4, ⟨.gpu, GGG⟩, some GGG⟩ = true ∧
    admitQB .tblind cmf 1 1 (candB lf2 lg2 pfR gSil) [] ⟨R16, 4, ⟨.gpu, GGG⟩, some GGG⟩ = false ∧
    admitQB .tblind cmf 1 1 (candB lf3 lg3 fTr pgR) [] ⟨R16, 4, ⟨.gpu, GGG⟩, some GGG⟩ = true ∧
    admitQB .tblind cmf 1 1 (candB lf2 lg2 fTr pgR) [] ⟨R16, 4, ⟨.gpu, GGG⟩, some GGG⟩ = false ∧
    reqTrueB (comp cfI cgI) ⟨R16, 4, ⟨.gpu, CGG⟩, some CGG⟩ = true ∧
    reqTrueB (comp cfI cgI) ⟨R16, 4, ⟨.gpu, GGG⟩, some GGG⟩ = true := by decide +kernel

/-! ## Helpers for the universal properties of the order -/

theorem filter_nonempty_mono {c c' : Cond} (hc : ∀ σ, c σ = true → c' σ = true)
    (h : (allAssign.filter c).isEmpty = false) : (allAssign.filter c').isEmpty = false := by
  rw [List.isEmpty_eq_false_iff] at h ⊢
  intro h'
  apply h
  rw [List.filter_eq_nil_iff] at h' ⊢
  intro σ hσ hcσ
  exact h' σ hσ (hc σ hcσ)

/-- `issue2` with each part's condition set widened issues a claim with the same metric, value,
range and assumptions, and a wider condition set. -/
theorem issue2_cond_mono {mf mg : Nat → Nat} {k1 k2 : Kind} {v1 v2 : Nat} {r1 r2 : Rng}
    {c1 c1' c2 c2' : Cond} {sn : Sens} {d : DClaim}
    (hc1 : ∀ σ, c1 σ = true → c1' σ = true) (hc2 : ∀ σ, c2 σ = true → c2' σ = true)
    (h : issue2 mf mg ⟨k1, v1, r1, c1⟩ ⟨k2, v2, r2, c2⟩ sn = some d) :
    ∃ d', issue2 mf mg ⟨k1, v1, r1, c1'⟩ ⟨k2, v2, r2, c2'⟩ sn = some d' ∧
      d'.metric = d.metric ∧ d'.value = d.value ∧ d'.range = d.range ∧
      d'.assumptions = d.assumptions ∧ ∀ σ, d.cond σ = true → d'.cond σ = true := by
  have e1 : dRange mf ⟨k1, v1, r1, c1'⟩ ⟨k2, v2, r2, c2'⟩ sn =
      dRange mf ⟨k1, v1, r1, c1⟩ ⟨k2, v2, r2, c2⟩ sn := rfl
  have e2 : dValue mf mg ⟨k1, v1, r1, c1'⟩ ⟨k2, v2, r2, c2'⟩ sn =
      dValue mf mg ⟨k1, v1, r1, c1⟩ ⟨k2, v2, r2, c2⟩ sn := by cases sn <;> rfl
  have e3 : dMetric KD ⟨k1, v1, r1, c1'⟩ ⟨k2, v2, r2, c2'⟩ sn =
      dMetric KD ⟨k1, v1, r1, c1⟩ ⟨k2, v2, r2, c2⟩ sn := rfl
  have e4 : dAssm2 ⟨k1, v1, r1, c1'⟩ ⟨k2, v2, r2, c2'⟩ sn =
      dAssm2 ⟨k1, v1, r1, c1⟩ ⟨k2, v2, r2, c2⟩ sn := rfl
  have hm : ∀ σ, dCond ⟨k1, v1, r1, c1⟩ ⟨k2, v2, r2, c2⟩ σ = true →
      dCond ⟨k1, v1, r1, c1'⟩ ⟨k2, v2, r2, c2'⟩ σ = true := by
    intro σ hσ
    simp only [dCond, Bool.and_eq_true] at hσ ⊢
    exact ⟨hc1 σ hσ.1, hc2 σ hσ.2⟩
  unfold issue2 at h ⊢
  rw [e1, e2, e3, e4]
  unfold assemble at h ⊢
  split at h
  · rename_i hc
    cases h
    rw [if_pos]
    · exact ⟨_, rfl, rfl, rfl, rfl, rfl, hm⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc ⊢
      exact ⟨hc.1, filter_nonempty_mono hm hc.2⟩
  · cases h

theorem pieces_L1_L2 (s : Stage) (D : List Stage) (p : RPart) :
    piecesB s .L1 p = [] ∨ ∃ c1 c2, piecesB s .L1 p = [mk p p.value c1] ∧
      piecesB s (.L2 D) p = [mk p p.value c2] ∧ ∀ σ, c1 σ = true → c2 σ = true := by
  unfold piecesB
  split
  · exact .inl rfl
  split
  · exact .inr ⟨_, _, rfl, rfl, fun _ h => h⟩
  cases p.record.stages with
  | none => exact .inl rfl
  | some ρ =>
    exact .inr ⟨_, _, rfl, rfl, fun σ h => by rw [beq_iff_eq.1 h]; exact agree_refl D ρ⟩

theorem pieces_L2_prefix (s : Stage) (D : List Stage) (T : List (Loc × Loc × Nat)) (p : RPart) :
    ∃ extra, piecesB s (.L3 D T) p = piecesB s (.L2 D) p ++ extra := by
  unfold piecesB
  split
  · exact ⟨[], rfl⟩
  split
  · exact ⟨[], rfl⟩
  cases p.record.stages with
  | none => exact ⟨[], rfl⟩
  | some ρ => exact ⟨_, rfl⟩

theorem issueFor2_congr {d d' : DClaim} (hm : d'.metric = d.metric) (hv : d'.value = d.value)
    (hr : d'.range = d.range) (ha : d'.assumptions = d.assumptions) (X : DReq) :
    issueFor2 (some d') X = issueFor2 (some d) X := by
  simp only [issueFor2, issueFor, reading2, hm, hv, hr, ha]

theorem blocksL_cond_indep {ρ : LRule} (hρ : ρ ≠ .knownCond) (mf : Nat → Nat) (vf vg : Nat)
    (cd cd' : Cond) (q : LReq) (r : LRef) :
    blocksL ρ mf vf vg cd q r = blocksL ρ mf vf vg cd' q r := by
  obtain ⟨ref, sm, rs⟩ := r
  obtain ⟨rg, bd, run, qs⟩ := q
  cases ρ <;> cases rs <;> cases qs <;> first | rfl | exact absurd rfl hρ

/-! ## The order's universal properties (§6, review response B1) -/

/-- **adm_chain_L1_L2.** For `TBlind`, `Known1` and `Known2` (review response B1), a request
admitted against the L1 composite is admitted against the L2 composite, for every request,
refutation list and dependency sets (the registration states it with `s ∈ D`; it holds for
every `D`). -/
theorem adm_chain_L1_L2 {ρ : LRule} (hρ : ρ ≠ .knownCond) (mf mg : Nat → Nat) (rf rg : RPart)
    (sn : Sens) (Df Dg : List Stage) (vf vg : Nat) (refs : List LRef) (q : LReq) :
    admitQB ρ mf vf vg (issueB mf mg .L1 .L1 rf rg sn) refs q = true →
      admitQB ρ mf vf vg (issueB mf mg (.L2 Df) (.L2 Dg) rf rg sn) refs q = true := by
  intro h
  obtain ⟨d, hd, hdq⟩ := List.any_eq_true.1 h
  obtain ⟨pf, hpf, pg, hpg, hi⟩ := mem_issueB.1 hd
  rcases pieces_L1_L2 .s1 Df rf with hf | ⟨cf1, cf2, hf1, hf2, hcf⟩
  · rw [hf] at hpf; cases hpf
  rcases pieces_L1_L2 .s2 Dg rg with hg | ⟨cg1, cg2, hg1, hg2, hcg⟩
  · rw [hg] at hpg; cases hpg
  rw [hf1, List.mem_singleton] at hpf
  rw [hg1, List.mem_singleton] at hpg
  subst hpf hpg
  obtain ⟨d', hi', hm, hv, hr, ha, hc⟩ := issue2_cond_mono hcf hcg hi
  apply List.any_eq_true.2
  refine ⟨d', mem_issueB.2 ⟨_, by rw [hf2]; exact List.mem_singleton_self _, _,
    by rw [hg2]; exact List.mem_singleton_self _, hi'⟩, ?_⟩
  simp only [Bool.and_eq_true] at hdq ⊢
  obtain ⟨hq1, hq2⟩ := hdq
  refine ⟨?_, ?_⟩
  · unfold issueForB at hq1 ⊢
    cases hs : q.stages with
    | none => simp [hs] at hq1
    | some σu =>
      simp only [hs, Bool.and_eq_true] at hq1 ⊢
      exact ⟨hc σu hq1.1, by rw [issueFor2_congr hm hv hr ha]; exact hq1.2⟩
  · rw [List.all_eq_true] at hq2 ⊢
    intro r hr'
    rw [blocksL_cond_indep hρ mf vf vg d'.cond d.cond q r]
    exact hq2 r hr'

/-- **adm_chain_L2_L3** (the same `D`, any transfers, every rule `KnownCond` included). The L2
composite's claims are among the L3 composite's. -/
theorem adm_chain_L2_L3 (ρ : LRule) (mf mg : Nat → Nat) (rf rg : RPart) (sn : Sens)
    (Df Dg : List Stage) (Tf' Tg' : List (Loc × Loc × Nat)) (vf vg : Nat) (refs : List LRef)
    (q : LReq) :
    admitQB ρ mf vf vg (issueB mf mg (.L2 Df) (.L2 Dg) rf rg sn) refs q = true →
      admitQB ρ mf vf vg (issueB mf mg (.L3 Df Tf') (.L3 Dg Tg') rf rg sn) refs q = true := by
  intro h
  obtain ⟨d, hd, hdq⟩ := List.any_eq_true.1 h
  obtain ⟨pf, hpf, pg, hpg, hi⟩ := mem_issueB.1 hd
  obtain ⟨ef, hef⟩ := pieces_L2_prefix .s1 Df Tf' rf
  obtain ⟨eg, heg⟩ := pieces_L2_prefix .s2 Dg Tg' rg
  apply List.any_eq_true.2
  refine ⟨d, mem_issueB.2 ⟨pf, ?_, pg, ?_, hi⟩, hdq⟩
  · rw [hef]; exact List.mem_append_left _ hpf
  · rw [heg]; exact List.mem_append_left _ hpg

/-- Tier 2 for one claim: an output of `issue2` on parts of the recorded kinds, so that
`observed_never_derived2` and `kind_no_promotion2` apply to it. -/
def Tier2 (mf mg : Nat → Nat) (rf rg : RPart) (sn : Sens) (d : DClaim) : Prop :=
  ∃ pf pg : Part, pf.kind = rf.kind ∧ pg.kind = rg.kind ∧ issue2 mf mg pf pg sn = some d ∧
    d.metric ≠ mObserved ∧ mrank d.metric ≤ mrank (metricOf rf.kind) ∧
    mrank d.metric ≤ mrank (metricOf rg.kind)

theorem tier2_of {mf mg : Nat → Nat} {rf rg : RPart} {sn : Sens} {d : DClaim} {pf pg : Part}
    (h1 : pf.kind = rf.kind) (h2 : pg.kind = rg.kind) (h : issue2 mf mg pf pg sn = some d) :
    Tier2 mf mg rf rg sn d := by
  have hk := kind_no_promotion2 h
  rw [h1, h2] at hk
  exact ⟨pf, pg, h1, h2, h, observed_never_derived2 h, hk.1, hk.2⟩

/-- **rivals_tier2.** Every claim of `RtrustDecl`, `Runion` and `RenvOnly`, and of `issueB` at
every level, is an output of `issue2` on parts of the recorded kinds. -/
theorem rivals_tier2 (mf mg : Nat → Nat) (rf rg : RPart) (sn : Sens) :
    (∀ d ∈ RtrustDecl mf mg rf rg sn, Tier2 mf mg rf rg sn d) ∧
    (∀ d ∈ Runion mf mg rf rg sn, Tier2 mf mg rf rg sn d) ∧
    (∀ d ∈ RenvOnly mf mg rf rg sn, Tier2 mf mg rf rg sn d) ∧
    (∀ Lf Lg, ∀ d ∈ issueB mf mg Lf Lg rf rg sn, Tier2 mf mg rf rg sn d) := by
  have hB : ∀ Lf Lg, ∀ d ∈ issueB mf mg Lf Lg rf rg sn, Tier2 mf mg rf rg sn d := by
    intro Lf Lg d hd
    obtain ⟨pf, hpf, pg, hpg, hi⟩ := mem_issueB.1 hd
    exact tier2_of (mem_pieces hpf).2.1 (mem_pieces hpg).2.1 hi
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => hB _ _ d hd, hB⟩
  · exact tier2_of rfl rfl (Option.mem_toList.1 hd)
  · unfold Runion at hd
    simp only [List.mem_flatMap, List.mem_filterMap] at hd
    obtain ⟨pf, hpf, pg, hpg, hi⟩ := hd
    exact tier2_of (by exact (mem_pieces hpf).2.1) (by exact (mem_pieces hpg).2.1) hi

/-! ## Vacuity (§8) -/

/-- **inst_transfer** [eval]: SILENTG at L3 uses a transfer with δ = 1 > 0; its second claim,
4 @ S2G, is tight at GGG; L2 refuses the true request (GGG, 4), L3 admits it. -/
theorem inst_transfer :
    Tg.filter (fun t => t.1 == GGC.at .s2) = [(.cpu, .gpu, 1)] ∧
    (issueB cmf cmg lf3 lg3 pfR gSil snP).map (·.value) = [3, 4] ∧
    maxAt (comp cfI cgI) cM R16 GGG = 4 ∧
    admitQB .tblind cmf 1 0 (issueB cmf cmg lf2 lg2 pfR gSil snP) []
      ⟨R16, 4, ⟨.gpu, GGG⟩, some GGG⟩ = false ∧
    admitQB .tblind cmf 1 0 (issueB cmf cmg lf3 lg3 pfR gSil snP) []
      ⟨R16, 4, ⟨.gpu, GGG⟩, some GGG⟩ = true := by decide +kernel

/-- **inst_L2_wider** [eval]: on BOTHGPU, L2's set has two assignments and L1's one; both claims
hold; the value 4 is attained at CGG, which L2 adds. -/
theorem inst_L2_wider :
    (issueB cmf cmg lf2 lg2 fOr gOr snP).map (fun d => (allAssign.filter d.cond).length) = [2] ∧
    (issueB cmf cmg .L1 .L1 fOr gOr snP).map (fun d => (allAssign.filter d.cond).length) = [1] ∧
    tierB (issueB cmf cmg lf2 lg2 fOr gOr snP) = true ∧
    tierB (issueB cmf cmg .L1 .L1 fOr gOr snP) = true ∧
    maxAt (comp cfI cgI) cM R16 CGG = 4 := by decide +kernel

/-- **inst_refute_elsewhere** [eval]: ROUT's refutation is genuine (error 5 at cpu, x = 3), was
observed at GCG ∉ GG, the request at GGG is true, and `Known2` admits it. -/
theorem inst_refute_elsewhere : dist (fBadC .cpu 3) (cmf 3) = 5 ∧
    dsQ3.map (fun d => d.cond GCG) = [false] ∧ rROUT.stages = some GCG ∧
    reqTrueB (comp fBadC cgI) qQ3 = true ∧ admitQB .known2 cmf 1 1 dsQ3 [rROUT] qQ3 = true := by
  decide +kernel

/-! ## Post hoc -/

/-- Post hoc: the records of the two kill-only fixtures, `gSem` and `gNoId`, are true of their
runs (executed texts `tB` and `tC`), as the grid's are. -/
theorem truth_kill_fixtures : RecTrue gT cmg .s2 tA sumReq gSem ∧
    RecTrue gT cmg .s2 tA sumReq gNoId := by
  refine ⟨?_, ?_⟩
  · unfold RecTrue
    rw [if_neg (by decide)]
    exact ⟨⟨.gpu, GGG⟩, tB, rfl, .inr rfl, (semEq_iff _ _).2 (by decide +kernel),
      fun _ => by decide +kernel, fun h => by simp [gSem] at h⟩
  · unfold RecTrue
    rw [if_neg (by decide)]
    exact ⟨⟨.gpu, GGG⟩, tC, rfl, .inr rfl, trivial, fun _ => by decide +kernel,
      fun h => by simp [gNoId] at h⟩

end EvidenceContracts.Bridge
