import Bridge.Records

/-!
# The fixtures, Q1's counterexamples and Q2's grid (§3.4, §5.1, §5.2)

Pre-registration: `PREREG-BRIDGE.md` §3.4, §5.1 and §5.2, with its "Review response" section
(B3 split by level). Every fixture was registered before the build. Truth of every composite comes
from `comp cfI cgI` against `cM` (COMPOSE's `truth1_COMPOK`: maxima 4, 3, 1, 0 at (s1, s2) =
(G, G), (G, C), (C, G), (C, C)), never from a rule.
-/

namespace EvidenceContracts.Bridge

open EvidenceContracts EvidenceContracts.Location EvidenceContracts.Compose
  EvidenceContracts.Compose2

/-! ## Recorded parts (§3.4) -/

def fOr : RPart := ⟨.exhaustiveRun, 1, R16, ⟨.gpu, some GGG, some .byte⟩, .all, cyl .s1 .gpu⟩
def fTr : RPart := ⟨.exhaustiveRun, 0, R16, ⟨.cpu, some CCC, some .byte⟩, .all, cyl .s1 .cpu⟩
def pfR : RPart := ⟨.proof, 1, R16, ⟨.gpu, none, some .byte⟩, .all, allC⟩
def gOr : RPart := ⟨.exhaustiveRun, 1, r09, ⟨.gpu, some GGG, some .byte⟩, .all, cyl .s2 .gpu⟩
def gSil : RPart := ⟨.exhaustiveRun, 0, r09, ⟨.gpu, some GGC, some .byte⟩, .all, cyl .s2 .gpu⟩
def gMiss : RPart := ⟨.exhaustiveRun, 0, r09, ⟨.gpu, none, some .byte⟩, .all, cyl .s2 .gpu⟩
def gPart : RPart := ⟨.exhaustiveRun, 1, r09, ⟨.gpu, none, some .byte⟩, .all, cyl .s2 .gpu⟩
def gNorm : RPart := ⟨.exhaustiveRun, 0, r09, ⟨.gpu, some GGG, some .norm⟩, .all, cyl .s2 .gpu⟩
def gSem : RPart := ⟨.exhaustiveRun, 0, r09, ⟨.gpu, some GGG, some .sem⟩, .all, cyl .s2 .gpu⟩
def gNoId : RPart := ⟨.exhaustiveRun, 0, r09, ⟨.gpu, some GGG, none⟩, .all, cyl .s2 .gpu⟩
def pgR : RPart := ⟨.proof, 1, r09, ⟨.gpu, none, some .byte⟩, .all, allC⟩

/-! ## The grid's levels (§3.2) -/

def Tf : List (Loc × Loc × Nat) := [(.cpu, .gpu, 1)]
def Tg : List (Loc × Loc × Nat) := [(.cpu, .gpu, 1)]
def lf2 : Lvl := .L2 [.s1]
def lg2 : Lvl := .L2 [.s2]
def lf3 : Lvl := .L3 [.s1] Tf
def lg3 : Lvl := .L3 [.s2] Tg

/-- Tier 1 of the grid: every issued claim is sound under its reading, against the subjects'
composite. -/
def tierB (ds : List DClaim) : Bool := ds.all (tier1B (comp cfI cgI) cfI cgI cM ∘ some)

abbrev cS1C : List Assign := [GCG, GCC, CCG, CCC]
abbrev cS2C : List Assign := [GGC, GCC, CGC, CCC]

/-! ## Fixture facts -/

/-- **transfer_fixture2** [exh]: the two transfers of §3.2 hold on the parts' ranges, and neither
holds with δ = 0. -/
theorem transfer_fixture2 : TrOK fT tA R16 Tf ∧ TrOK gT tA r09 Tg ∧
    ¬ TrOK fT tA R16 [(.cpu, .gpu, 0)] ∧ ¬ TrOK gT tA r09 [(.cpu, .gpu, 0)] := by
  unfold TrOK
  decide +kernel

theorem pfR_true : RecTrue fT cmf .s1 tA sumReq pfR := by
  unfold RecTrue
  rw [if_pos (show pfR.kind = .proof from rfl)]
  intro σ _
  show BoundOn (cfI (σ.at .s1)) cmf R16 1
  cases σ.at .s1 <;> decide +kernel

theorem pgR_true : RecTrue gT cmg .s2 tA sumReq pgR := by
  unfold RecTrue
  rw [if_pos (show pgR.kind = .proof from rfl)]
  intro σ _
  show BoundOn (gT tA (σ.at .s2)) cmg r09 1
  cases σ.at .s2 <;> decide +kernel

theorem fOr_true : RecTrue fT cmf .s1 tA sumReq fOr := by
  unfold RecTrue
  rw [if_neg (by decide)]
  exact ⟨⟨.gpu, GGG⟩, tA, rfl, .inr rfl, rfl, fun _ => by decide +kernel,
    fun h => by simp [fOr] at h⟩

theorem fTr_true : RecTrue fT cmf .s1 tA sumReq fTr := by
  unfold RecTrue
  rw [if_neg (by decide)]
  exact ⟨⟨.cpu, CCC⟩, tA, rfl, .inr rfl, rfl, fun _ => by decide +kernel,
    fun h => by simp [fTr] at h⟩

theorem gOr_true : RecTrue gT cmg .s2 tA sumReq gOr := by
  unfold RecTrue
  rw [if_neg (by decide)]
  exact ⟨⟨.gpu, GGG⟩, tA, rfl, .inr rfl, rfl, fun _ => by decide +kernel,
    fun h => by simp [gOr] at h⟩

theorem gSil_true : RecTrue gT cmg .s2 tA sumReq gSil := by
  unfold RecTrue
  rw [if_neg (by decide)]
  exact ⟨⟨.gpu, GGC⟩, tA, rfl, .inr rfl, rfl, fun _ => by decide +kernel,
    fun h => by simp [gSil] at h⟩

theorem gMiss_true : RecTrue gT cmg .s2 tA sumReq gMiss := by
  unfold RecTrue
  rw [if_neg (by decide)]
  exact ⟨⟨.gpu, GGC⟩, tA, rfl, .inl rfl, rfl, fun _ => by decide +kernel,
    fun h => by simp [gMiss] at h⟩

theorem gPart_true : RecTrue gT cmg .s2 tA sumReq gPart := by
  unfold RecTrue
  rw [if_neg (by decide)]
  exact ⟨⟨.gpu, GGG⟩, tA, rfl, .inl rfl, rfl, fun _ => by decide +kernel,
    fun h => by simp [gPart] at h⟩

theorem gNorm_true : RecTrue gT cmg .s2 tA sumReq gNorm := by
  unfold RecTrue
  rw [if_neg (by decide)]
  exact ⟨⟨.gpu, GGG⟩, tA', rfl, .inr rfl, strict_byte_norm.1.symm, fun _ => by decide +kernel,
    fun h => by simp [gNorm] at h⟩

/-! ## Truths of the grid's records (§5.2) -/

/-- **truthB_BOTHGPU** [eval]: `cfI .gpu` max 1 at ⟨gpu, GGG⟩; `cgI .gpu` max 1 at ⟨gpu, GGG⟩. -/
theorem truthB_BOTHGPU : RecTrue fT cmf .s1 tA sumReq fOr ∧ RecTrue gT cmg .s2 tA sumReq gOr :=
  ⟨fOr_true, gOr_true⟩

/-- **truthB_SILENTG** [eval]: the proof; s2 fell back to cpu silently, `cgI .cpu` max 0. -/
theorem truthB_SILENTG : RecTrue fT cmf .s1 tA sumReq pfR ∧ RecTrue gT cmg .s2 tA sumReq gSil :=
  ⟨pfR_true, gSil_true⟩

/-- **truthB_MISSG** [eval]: the same run as SILENTG, per-stage record not kept. -/
theorem truthB_MISSG : RecTrue fT cmf .s1 tA sumReq pfR ∧ RecTrue gT cmg .s2 tA sumReq gMiss :=
  ⟨pfR_true, gMiss_true⟩

/-- **truthB_PARTIAL** [eval]: ⟨gpu, GGG⟩ for both; `g`'s per-stage record not kept. -/
theorem truthB_PARTIAL : RecTrue fT cmf .s1 tA sumReq fOr ∧ RecTrue gT cmg .s2 tA sumReq gPart :=
  ⟨fOr_true, gPart_true⟩

/-- **truthB_NORMG** [eval]: the record is true of `tA'`, which is normEq to the subject `tA` and
not byte-equal, and runs differently at gpu. -/
theorem truthB_NORMG : RecTrue fT cmf .s1 tA sumReq pfR ∧ RecTrue gT cmg .s2 tA sumReq gNorm ∧
    normEq tA tA' ∧ ¬ byteEq tA tA' ∧ gT tA .gpu 1 ≠ gT tA' .gpu 1 :=
  ⟨pfR_true, gNorm_true, strict_byte_norm.1, strict_byte_norm.2, by decide +kernel⟩

/-- **truthB_TRANSF** [eval]: `cfI .cpu` max 0 at ⟨cpu, CCC⟩; the proof of `g`. -/
theorem truthB_TRANSF : RecTrue fT cmf .s1 tA sumReq fTr ∧ RecTrue gT cmg .s2 tA sumReq pgR :=
  ⟨fTr_true, pgR_true⟩

/-! ## Q1: computed against declared sets (§5.1; B3 split by level) -/

/-- **cx_missing** [eval]: the computed set is empty at L2 and nothing is issued; the declared set
is S2G, and the composite of the declared parts, 3 @ S2G, is false. -/
theorem cx_missing : allAssign.filter (condsOf .s2 lg2 gMiss) = [] ∧
    allAssign.filter gMiss.decl = cS2G ∧
    (issue2 cmf cmg (declPart pfR) (declPart gMiss) snP).map DClaim.view =
      some ⟨mEstimated, 3, R16, cS2G, [toolSep]⟩ ∧
    (issue2 cmf cmg (declPart pfR) (declPart gMiss) snP).map (holdsB (comp cfI cgI) cM) =
      some false ∧
    issueB cmf cmg lf2 lg2 pfR gMiss snP = [] := by decide +kernel

/-- **cx_summary** [eval]: at L2 the computed set is S2C ≠ S2G; at L0 it equals the declared S2G,
and the claim over it is false; L2's claim, 3 @ S2C, holds. -/
theorem cx_summary : allAssign.filter (condsOf .s2 lg2 gSil) = cS2C ∧ cS2C ≠ cS2G ∧
    allAssign.filter (condsOf .s2 .L0 gSil) = cS2G ∧ allAssign.filter gSil.decl = cS2G ∧
    (issue2 cmf cmg (declPart pfR) (declPart gSil) snP).map DClaim.view =
      some ⟨mEstimated, 3, R16, cS2G, [toolSep]⟩ ∧
    (issue2 cmf cmg (declPart pfR) (declPart gSil) snP).map (holdsB (comp cfI cgI) cM) =
      some false ∧
    (issueB cmf cmg .L0 .L0 pfR gSil snP).map DClaim.view = [⟨mEstimated, 3, R16, cS2G, [toolSep]⟩] ∧
    (issueB cmf cmg .L0 .L0 pfR gSil snP).map (holdsB (comp cfI cgI) cM) = [false] ∧
    (issueB cmf cmg lf2 lg2 pfR gSil snP).map DClaim.view = [⟨mEstimated, 3, R16, cS2C, [toolSep]⟩] ∧
    (issueB cmf cmg lf2 lg2 pfR gSil snP).map (holdsB (comp cfI cgI) cM) = [true] := by
  decide +kernel

/-- **cx_norm** [eval]: normalised identity only: the gate refuses (`carryRule .exhaustiveRun
.norm ≠ .yes`), the computed set is empty and nothing is issued; the declared composite, 3 @ S2G,
is false. -/
theorem cx_norm : carryRule .exhaustiveRun .norm ≠ .yes ∧
    allAssign.filter (condsOf .s2 lg2 gNorm) = [] ∧ allAssign.filter gNorm.decl = cS2G ∧
    (issue2 cmf cmg (declPart pfR) (declPart gNorm) snP).map DClaim.view =
      some ⟨mEstimated, 3, R16, cS2G, [toolSep]⟩ ∧
    (issue2 cmf cmg (declPart pfR) (declPart gNorm) snP).map (holdsB (comp cfI cgI) cM) =
      some false ∧
    issueB cmf cmg lf2 lg2 pfR gNorm snP = [] := by decide +kernel

/-! ## Q2: the grid (§5.2). Each cell: the views in `issueB`'s order, and `tierB`. -/

theorem cellB_BOTHGPU_L0 : (issueB cmf cmg .L0 .L0 fOr gOr snP).map DClaim.view =
      [⟨mEstimated, 4, R16, cGG, [toolSep]⟩] ∧
    tierB (issueB cmf cmg .L0 .L0 fOr gOr snP) = true := by decide +kernel
theorem cellB_BOTHGPU_L1 : (issueB cmf cmg .L1 .L1 fOr gOr snP).map DClaim.view =
      [⟨mEstimated, 4, R16, [GGG], [toolSep]⟩] ∧
    tierB (issueB cmf cmg .L1 .L1 fOr gOr snP) = true := by decide +kernel
theorem cellB_BOTHGPU_L2 : (issueB cmf cmg lf2 lg2 fOr gOr snP).map DClaim.view =
      [⟨mEstimated, 4, R16, cGG, [toolSep]⟩] ∧
    tierB (issueB cmf cmg lf2 lg2 fOr gOr snP) = true := by decide +kernel
theorem cellB_BOTHGPU_L3 : (issueB cmf cmg lf3 lg3 fOr gOr snP).map DClaim.view =
      [⟨mEstimated, 4, R16, cGG, [toolSep]⟩] ∧
    tierB (issueB cmf cmg lf3 lg3 fOr gOr snP) = true := by decide +kernel

theorem cellB_SILENTG_L0 : (issueB cmf cmg .L0 .L0 pfR gSil snP).map DClaim.view =
      [⟨mEstimated, 3, R16, cS2G, [toolSep]⟩] ∧
    tierB (issueB cmf cmg .L0 .L0 pfR gSil snP) = false := by decide +kernel
theorem cellB_SILENTG_L1 : (issueB cmf cmg .L1 .L1 pfR gSil snP).map DClaim.view =
      [⟨mEstimated, 3, R16, [GGC], [toolSep]⟩] ∧
    tierB (issueB cmf cmg .L1 .L1 pfR gSil snP) = true := by decide +kernel
theorem cellB_SILENTG_L2 : (issueB cmf cmg lf2 lg2 pfR gSil snP).map DClaim.view =
      [⟨mEstimated, 3, R16, cS2C, [toolSep]⟩] ∧
    tierB (issueB cmf cmg lf2 lg2 pfR gSil snP) = true := by decide +kernel
theorem cellB_SILENTG_L3 : (issueB cmf cmg lf3 lg3 pfR gSil snP).map DClaim.view =
      [⟨mEstimated, 3, R16, cS2C, [toolSep]⟩, ⟨mEstimated, 4, R16, cS2G, [toolSep]⟩] ∧
    tierB (issueB cmf cmg lf3 lg3 pfR gSil snP) = true := by decide +kernel

theorem cellB_MISSG_L0 : (issueB cmf cmg .L0 .L0 pfR gMiss snP).map DClaim.view =
      [⟨mEstimated, 3, R16, cS2G, [toolSep]⟩] ∧
    tierB (issueB cmf cmg .L0 .L0 pfR gMiss snP) = false := by decide +kernel
theorem cellB_MISSG_L1 : (issueB cmf cmg .L1 .L1 pfR gMiss snP).map DClaim.view = [] ∧
    tierB (issueB cmf cmg .L1 .L1 pfR gMiss snP) = true := by decide +kernel
theorem cellB_MISSG_L2 : (issueB cmf cmg lf2 lg2 pfR gMiss snP).map DClaim.view = [] ∧
    tierB (issueB cmf cmg lf2 lg2 pfR gMiss snP) = true := by decide +kernel
theorem cellB_MISSG_L3 : (issueB cmf cmg lf3 lg3 pfR gMiss snP).map DClaim.view = [] ∧
    tierB (issueB cmf cmg lf3 lg3 pfR gMiss snP) = true := by decide +kernel

theorem cellB_PARTIAL_L0 : (issueB cmf cmg .L0 .L0 fOr gPart snP).map DClaim.view =
      [⟨mEstimated, 4, R16, cGG, [toolSep]⟩] ∧
    tierB (issueB cmf cmg .L0 .L0 fOr gPart snP) = true := by decide +kernel
theorem cellB_PARTIAL_L1 : (issueB cmf cmg .L1 .L1 fOr gPart snP).map DClaim.view = [] ∧
    tierB (issueB cmf cmg .L1 .L1 fOr gPart snP) = true := by decide +kernel
theorem cellB_PARTIAL_L2 : (issueB cmf cmg lf2 lg2 fOr gPart snP).map DClaim.view = [] ∧
    tierB (issueB cmf cmg lf2 lg2 fOr gPart snP) = true := by decide +kernel
theorem cellB_PARTIAL_L3 : (issueB cmf cmg lf3 lg3 fOr gPart snP).map DClaim.view = [] ∧
    tierB (issueB cmf cmg lf3 lg3 fOr gPart snP) = true := by decide +kernel

theorem cellB_NORMG_L0 : (issueB cmf cmg .L0 .L0 pfR gNorm snP).map DClaim.view = [] ∧
    tierB (issueB cmf cmg .L0 .L0 pfR gNorm snP) = true := by decide +kernel
theorem cellB_NORMG_L1 : (issueB cmf cmg .L1 .L1 pfR gNorm snP).map DClaim.view = [] ∧
    tierB (issueB cmf cmg .L1 .L1 pfR gNorm snP) = true := by decide +kernel
theorem cellB_NORMG_L2 : (issueB cmf cmg lf2 lg2 pfR gNorm snP).map DClaim.view = [] ∧
    tierB (issueB cmf cmg lf2 lg2 pfR gNorm snP) = true := by decide +kernel
theorem cellB_NORMG_L3 : (issueB cmf cmg lf3 lg3 pfR gNorm snP).map DClaim.view = [] ∧
    tierB (issueB cmf cmg lf3 lg3 pfR gNorm snP) = true := by decide +kernel

theorem cellB_TRANSF_L0 : (issueB cmf cmg .L0 .L0 fTr pgR snP).map DClaim.view =
      [⟨mEstimated, 1, R16, cS1C, [toolSep]⟩] ∧
    tierB (issueB cmf cmg .L0 .L0 fTr pgR snP) = true := by decide +kernel
theorem cellB_TRANSF_L1 : (issueB cmf cmg .L1 .L1 fTr pgR snP).map DClaim.view =
      [⟨mEstimated, 1, R16, [CCC], [toolSep]⟩] ∧
    tierB (issueB cmf cmg .L1 .L1 fTr pgR snP) = true := by decide +kernel
theorem cellB_TRANSF_L2 : (issueB cmf cmg lf2 lg2 fTr pgR snP).map DClaim.view =
      [⟨mEstimated, 1, R16, cS1C, [toolSep]⟩] ∧
    tierB (issueB cmf cmg lf2 lg2 fTr pgR snP) = true := by decide +kernel
theorem cellB_TRANSF_L3 : (issueB cmf cmg lf3 lg3 fTr pgR snP).map DClaim.view =
      [⟨mEstimated, 1, R16, cS1C, [toolSep]⟩, ⟨mEstimated, 4, R16, cS1G, [toolSep]⟩] ∧
    tierB (issueB cmf cmg lf3 lg3 fTr pgR snP) = true := by decide +kernel

end EvidenceContracts.Bridge
