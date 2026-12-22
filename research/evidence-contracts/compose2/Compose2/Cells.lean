import Compose2.Rule

/-!
# `issue2` on the 16 kind cells, on COMPOSE's earlier fixtures and on CANCELS (§5.1, §5.2)

Pre-registration: `PREREG-COMPOSE2.md` §3.4, §5.1, §5.2, §5.5 (`cell4_carry`) and §8. All of
this file is [eval]: `decide +kernel` over the named fixtures. Truth comes from the stage
functions and the executed composites (`comp`, `exec`, `execF`), never from a rule.

The cells use COMPOSE's common stages, `snP` (`L = 3` proven on `[0, 8]`), the composite
`comp cfI cgI` and the model `cM`. Each fixture theorem uses the executed composite and model that
COMPOSE's truth theorem for that control uses.
-/

namespace EvidenceContracts.Compose2

open EvidenceContracts EvidenceContracts.Location EvidenceContracts.Compose

/-! ## The 16 kind cells (rows: `f`'s kind; columns: `g`'s kind; P, O, S, E) -/

theorem cell2_P_P : (issue2 cmf cmg pfP pgP snP).map DClaim.view =
      some ⟨mProven, 4, R16, allAssign, []⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfP pgP snP) = true := by decide +kernel
theorem cell2_P_O : (issue2 cmf cmg pfP gO snP).map DClaim.view =
      some ⟨mEstimated, 4, R16, cS2G, [toolSep]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfP gO snP) = true := by decide +kernel
theorem cell2_P_S : (issue2 cmf cmg pfP gS snP).map DClaim.view =
      some ⟨mEstimated, 3, R16, cS2G, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfP gS snP) = true := by decide +kernel
theorem cell2_P_E : (issue2 cmf cmg pfP gE snP).map DClaim.view =
      some ⟨mEstimated, 3, R16, cS2G, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfP gE snP) = true := by decide +kernel
theorem cell2_O_P : (issue2 cmf cmg fO pgP snP).map DClaim.view =
      some ⟨mEstimated, 4, R16, cS1G, [toolSep]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg fO pgP snP) = true := by decide +kernel
theorem cell2_O_O : (issue2 cmf cmg fO gO snP).map DClaim.view =
      some ⟨mEstimated, 4, R16, cGG, [toolSep]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg fO gO snP) = true := by decide +kernel
theorem cell2_O_S : (issue2 cmf cmg fO gS snP).map DClaim.view =
      some ⟨mEstimated, 3, R16, cGG, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg fO gS snP) = true := by decide +kernel
theorem cell2_O_E : (issue2 cmf cmg fO gE snP).map DClaim.view =
      some ⟨mEstimated, 3, R16, cGG, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg fO gE snP) = true := by decide +kernel
theorem cell2_S_P : (issue2 cmf cmg pfSF pgP snP).map DClaim.view =
      some ⟨mEstimated, 1, R16, cS1G, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfSF pgP snP) = true := by decide +kernel
theorem cell2_S_O : (issue2 cmf cmg pfSF gO snP).map DClaim.view =
      some ⟨mEstimated, 1, R16, cGG, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfSF gO snP) = true := by decide +kernel
theorem cell2_S_S : (issue2 cmf cmg pfSF gS snP).map DClaim.view =
      some ⟨mEstimated, 0, R16, cGG, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfSF gS snP) = true := by decide +kernel
theorem cell2_S_E : (issue2 cmf cmg pfSF gE snP).map DClaim.view =
      some ⟨mEstimated, 0, R16, cGG, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfSF gE snP) = true := by decide +kernel
theorem cell2_E_P : (issue2 cmf cmg fE pgP snP).map DClaim.view =
      some ⟨mEstimated, 1, R16, cS1G, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg fE pgP snP) = true := by decide +kernel
theorem cell2_E_O : (issue2 cmf cmg fE gO snP).map DClaim.view =
      some ⟨mEstimated, 1, R16, cGG, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg fE gO snP) = true := by decide +kernel
theorem cell2_E_S : (issue2 cmf cmg fE gS snP).map DClaim.view =
      some ⟨mEstimated, 0, R16, cGG, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg fE gS snP) = true := by decide +kernel
theorem cell2_E_E : (issue2 cmf cmg fE gE snP).map DClaim.view =
      some ⟨mEstimated, 0, R16, cGG, [noBound]⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg fE gE snP) = true := by decide +kernel

/-! ## Grids over the 16 cells, used by the mutant and rival tables -/

/-- A two-stage rule's signature. -/
abbrev Rule := (Nat → Nat) → (Nat → Nat) → Part → Part → Sens → Option DClaim

def fParts : List Part := [pfP, fO, pfSF, fE]
def gParts : List Part := [pgP, gO, gS, gE]

/-- A property of a rule's output on each of the 16 cells, rows `f`, columns `g`. -/
def grid (r : Rule) (k : Option DClaim → Bool) : List Bool :=
  fParts.flatMap fun pf => gParts.map fun pg => k (r cmf cmg pf pg snP)

/-- `tier1B` on each of the 16 cells. -/
def t1grid (r : Rule) : List Bool := grid r (tier1B (comp cfI cgI) cfI cgI cM)

/-- On each cell, whether the rule's view differs from `issue2`'s. -/
def diffGrid (r : Rule) : List Bool :=
  fParts.flatMap fun pf => gParts.map fun pg =>
    decide ((r cmf cmg pf pg snP).map DClaim.view ≠ (issue2 cmf cmg pf pg snP).map DClaim.view)

/-! ## COMPOSE's earlier fixtures under `issue2` (§5.2) -/

theorem fix2_COMPOK : (issue2 cmf cmg pfP pgP snP).map DClaim.view =
      (issue cmf cmg pfP pgP snP).map DClaim.view ∧
    (issue2 cmf cmg pfP pgP snP).map DClaim.view = some ⟨mProven, 4, R16, allAssign, []⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfP pgP snP) = true := by decide +kernel

/-- STEP: refused with `L = 1` declared; with `L = 100` proven, proven 100. -/
theorem fix2_STEP : (issue2 cmf mgS pfP pgS (.lip .declared 1 r09)).isNone ∧
    (issue cmf mgS pfP pgS (.lip .declared 1 r09)).isNone ∧
    (issue2 cmf mgS pfP pgS (.lip .proven 100 r09)).map DClaim.view =
      (issue cmf mgS pfP pgS (.lip .proven 100 r09)).map DClaim.view ∧
    (issue2 cmf mgS pfP pgS (.lip .proven 100 r09)).map DClaim.view =
      some ⟨mProven, 100, R16, allAssign, []⟩ ∧
    tier1B (comp cfI fun _ => mgS) cfI (fun _ => mgS) (fun x => mgS (cmf x))
      (issue2 cmf mgS pfP pgS (.lip .proven 100 r09)) = true := by decide +kernel

theorem fix2_RANGE : (issue2 cmf cmg pfP pgR snP).map DClaim.view =
      (issue cmf cmg pfP pgR snP).map DClaim.view ∧
    (issue2 cmf cmg pfP pgR snP).map DClaim.view =
      some ⟨mProven, 3, List.range 14, allAssign, []⟩ ∧
    tier1B (comp cfI fun _ => gr) cfI (fun _ => gr) cM (issue2 cmf cmg pfP pgR snP) = true := by
  decide +kernel

theorem fix2_LIPRANGE : (issue2 cmf gr pfP pgL snL).map DClaim.view =
      (issue cmf gr pfP pgL snL).map DClaim.view ∧
    (issue2 cmf gr pfP pgL snL).map DClaim.view =
      some ⟨mProven, 3, List.range 14, allAssign, []⟩ ∧
    tier1B (comp cfI fun _ => gr) cfI (fun _ => gr) (fun x => gr (cmf x))
      (issue2 cmf gr pfP pgL snL) = true := by decide +kernel

theorem fix2_SCOPEX : (issue2 cmf cmg pfP pgX snX).isNone ∧ (issue cmf cmg pfP pgX snX).isNone ∧
    tier1B (comp cfI fun _ => gx) cfI (fun _ => gx) cM (issue2 cmf cmg pfP pgX snX) = true := by
  decide +kernel

theorem fix2_NONMONO : (issue2 cmf mgn pfN pgN snN).isNone ∧ (issue cmf mgn pfN pgN snN).isNone ∧
    tier1B (comp fn fun _ => mgn) fn (fun _ => mgn) (fun x => mgn (cmf x))
      (issue2 cmf mgn pfN pgN snN) = true := by decide +kernel

theorem fix2_MONO : (issue2 cmf mq pfP pgQ snQ).map DClaim.view =
      (issue cmf mq pfP pgQ snQ).map DClaim.view ∧
    (issue2 cmf mq pfP pgQ snQ).map DClaim.view = some ⟨mProven, 15, R16, allAssign, []⟩ ∧
    tier1B (comp cfI fun _ => mq) cfI (fun _ => mq) (fun x => mq (cmf x))
      (issue2 cmf mq pfP pgQ snQ) = true := by decide +kernel

theorem fix2_SCOPECOND : (issue2 cmf cmg pfC pgC snP).map DClaim.view =
      (issue cmf cmg pfC pgC snP).map DClaim.view ∧
    (issue2 cmf cmg pfC pgC snP).map DClaim.view = some ⟨mProven, 3, R16, [GGC, CGC], []⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfC pgC snP) = true := by decide +kernel

theorem sens2_proven : (issue2 cmf cmg pfP pgP snP).map DClaim.view =
      (issue cmf cmg pfP pgP snP).map DClaim.view ∧
    (issue2 cmf cmg pfP pgP snP).map DClaim.view = some ⟨mProven, 4, R16, allAssign, []⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfP pgP snP) = true := by decide +kernel

theorem sens2_declared : (issue2 cmf cmg pfP pgP (.lip .declared 3 r09)).isNone ∧
    (issue cmf cmg pfP pgP (.lip .declared 3 r09)).isNone ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfP pgP (.lip .declared 3 r09)) = true := by
  decide +kernel

/-- Measured premise (STEP, `L = 0` measured): `issue2` tags the claim `est:no-bound`, where
`issue` names no assumption; the claim is false as a bound (error 100 at x = 9). -/
theorem sens2_measured : (issue2 cmf mgS pfP pgS (.lip .measured 0 r09)).map DClaim.view =
      some ⟨mEstimated, 0, R16, allAssign, [noBound]⟩ ∧
    (issue cmf mgS pfP pgS (.lip .measured 0 r09)).map DClaim.view =
      some ⟨mEstimated, 0, R16, allAssign, []⟩ ∧
    (issue2 cmf mgS pfP pgS (.lip .measured 0 r09)).map reading2 = some .nothing ∧
    tier1B (comp cfI fun _ => mgS) cfI (fun _ => mgS) (fun x => mgS (cmf x))
      (issue2 cmf mgS pfP pgS (.lip .measured 0 r09)) = true ∧
    (issue2 cmf mgS pfP pgS (.lip .measured 0 r09)).map
      (holdsB (comp cfI fun _ => mgS) (fun x => mgS (cmf x))) = some false ∧
    dist (mgS (cfI .gpu 9)) (mgS (cmf 9)) = 100 := by decide +kernel

theorem sens2_absent : (issue2 cmf cmg pfP pgP (.lip .absent 3 r09)).isNone ∧
    (issue cmf cmg pfP pgP (.lip .absent 3 r09)).isNone ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfP pgP (.lip .absent 3 r09)) = true := by
  decide +kernel

/-- STAGECOND: `Separable` holds and the claim holds. -/
theorem fix2_STAGECOND : (issue2 m1 m2 pfSC pgSC snSC).map DClaim.view =
      (issue m1 m2 pfSC pgSC snSC).map DClaim.view ∧
    (issue2 m1 m2 pfSC pgSC snSC).map DClaim.view =
      some ⟨mEstimated, 1, R, [GGG, CGG], [toolSep]⟩ ∧
    (issue2 m1 m2 pfSC pgSC snSC).map reading2 = some .boundSep ∧
    (issue2 m1 m2 pfSC pgSC snSC).map (sepB exec f1 f2) = some true ∧
    (issue2 m1 m2 pfSC pgSC snSC).map (holdsB exec model) = some true ∧
    tier1B exec f1 f2 model (issue2 m1 m2 pfSC pgSC snSC) = true := by decide +kernel

/-- FUSE: the same claim; `Separable` fails, so tier 1 passes through the conditional reading. -/
theorem fix2_FUSE : (issue2 m1 m2 pfSC pgSC snSC).map DClaim.view =
      (issue m1 m2 pfSC pgSC snSC).map DClaim.view ∧
    (issue2 m1 m2 pfSC pgSC snSC).map DClaim.view =
      some ⟨mEstimated, 1, R, [GGG, CGG], [toolSep]⟩ ∧
    (issue2 m1 m2 pfSC pgSC snSC).map (sepB execF f1 f2) = some false ∧
    tier1B execF f1 f2 model (issue2 m1 m2 pfSC pgSC snSC) = true := by decide +kernel

theorem fix2_RUNCOVER : (issue2 cmf cmg pfRC pgRC snP).map DClaim.view =
      (issue cmf cmg pfRC pgRC snP).map DClaim.view ∧
    (issue2 cmf cmg pfRC pgRC snP).map DClaim.view =
      some ⟨mEstimated, 3, List.range 14, cGG, [toolSep]⟩ ∧
    tier1B (comp cfI fun _ => gr) cfI (fun _ => gr) cM (issue2 cmf cmg pfRC pgRC snP) = true := by
  decide +kernel

/-- CANCEL's issued range. -/
def r415 : Rng := List.range' 4 12

/-- CANCEL: the issued range is `[4, 15]`. -/
theorem fix2_CANCEL : (issue2 cmf cmg pfCA pgCA snCA).map DClaim.view =
      (issue cmf cmg pfCA pgCA snCA).map DClaim.view ∧
    (issue2 cmf cmg pfCA pgCA snCA).map DClaim.view = some ⟨mEstimated, 6, r415, cGG, [toolSep]⟩ ∧
    r415 = [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ∧
    tier1B (comp (fun _ => fc) fun _ => gc) (fun _ => fc) (fun _ => gc) cM
      (issue2 cmf cmg pfCA pgCA snCA) = true := by decide +kernel

/-- SAMPF: `issue2` tags the claim `est:no-bound`, where `issue` names `tool:separable`. -/
theorem fix2_SAMPF : (issue2 cmf cmg pfSF pgP snP).map DClaim.view =
      some ⟨mEstimated, 1, R16, cS1G, [noBound]⟩ ∧
    (issue cmf cmg pfSF pgP snP).map DClaim.view = some ⟨mEstimated, 1, R16, cS1G, [toolSep]⟩ ∧
    (issue2 cmf cmg pfSF pgP snP).map reading2 = some .nothing ∧
    tier1B (comp cfI cgI) cfI cgI cM (issue2 cmf cmg pfSF pgP snP) = true := by decide +kernel

/-! ## CANCELS (§3.4): CANCEL with `f` sampled at even x -/

def pfCAS : Part := ⟨.sampledRun, 1, R16, cyl .s1 .gpu⟩

theorem fix2_CANCELS : (issue2 cmf cmg pfCAS pgCA snCA).map DClaim.view =
      some ⟨mEstimated, 6, r415, cGG, [noBound]⟩ ∧
    (issue2 cmf cmg pfCAS pgCA snCA).map reading2 = some .nothing ∧
    tier1B (comp (fun _ => fc) fun _ => gc) (fun _ => fc) (fun _ => gc) cM
      (issue2 cmf cmg pfCAS pgCA snCA) = true := by decide +kernel

/-- **truth_CANCELS.** The sampled value 1 is the maximum over the even points of `[0, 15]` and
equals the maximum over `[0, 15]`; `g`'s record is true; the composite is exact (maximum 0 over the
issued range and over `[0, 15]`). -/
theorem truth_CANCELS : lmax (evens16.map fun x => dist (fc x) (cmf x)) = 1 ∧
    ExhTrue (fun _ => fc) cmf .gpu R16 1 ∧ ExhTrue (fun _ => gc) cmg .gpu r18 3 ∧
    maxAt (comp (fun _ => fc) fun _ => gc) cM r415 GGG = 0 ∧
    maxAt (comp (fun _ => fc) fun _ => gc) cM R16 GGG = 0 := by decide +kernel

/-! ## COMPOSE's Q4 cells under `admitQ2` (§5.5) -/

/-- The 12 Q4 cells in the order FREF-IN, FREF-OUT, GREF-IN, GREF-OUT, each under `Blind`,
`OverlapX`, `Transport`. -/
def q4cells (adm : RRule → List PRef → DReq → Bool) : List Bool :=
  [(frefIn, qFin), (frefOut, qFout), (grefIn, qGin), (grefOut, qGout)].flatMap fun c =>
    [RRule.blind, .overlapX, .transport].map fun ρ => adm ρ [c.1] c.2

theorem cell4_carry :
    q4cells (fun ρ refs q => admitQ2 ρ cmf cmg pf4 pg4 snP refs q) =
      q4cells (fun ρ refs q => admitQ ρ cmf cmg pf4 pg4 snP refs q) ∧
    q4cells (fun ρ refs q => admitQ2 ρ cmf cmg pf4 pg4 snP refs q) =
      [false, false, false, false, true, true, false, true, false, false, false, true] := by
  decide +kernel

/-! ## Vacuity (§8) -/

/-- **inst_sep_attained.** In P∘O, O∘P and O∘O the issued value 4 is the composite's maximum at
`GGG` over the issued range, and `GGG` is a condition of each claim. -/
theorem inst_sep_attained :
    (issue2 cmf cmg pfP gO snP).map (fun d => (d.value, maxAt (comp cfI cgI) cM d.range GGG,
      d.cond GGG)) = some (4, 4, true) ∧
    (issue2 cmf cmg fO pgP snP).map (fun d => (d.value, maxAt (comp cfI cgI) cM d.range GGG,
      d.cond GGG)) = some (4, 4, true) ∧
    (issue2 cmf cmg fO gO snP).map (fun d => (d.value, maxAt (comp cfI cgI) cM d.range GGG,
      d.cond GGG)) = some (4, 4, true) := by decide +kernel

/-- **inst_fuse_conditional.** On FUSE, tier 1 passes only through the `Separable` branch. -/
theorem inst_fuse_conditional :
    (issue2 m1 m2 pfSC pgSC snSC).map reading2 = some .boundSep ∧
    (issue2 m1 m2 pfSC pgSC snSC).map (sepB execF f1 f2) = some false ∧
    (issue2 m1 m2 pfSC pgSC snSC).map (holdsB execF model) = some false ∧
    tier1B execF f1 f2 model (issue2 m1 m2 pfSC pgSC snSC) = true := by decide +kernel

end EvidenceContracts.Compose2
