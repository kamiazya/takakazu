import Compose.Issue
import Weakest.Rules

/-!
# Refutations of a part and of the whole (Q4)

Pre-registration: `PREREG-COMPOSE.md` §3.4 and §5.4, as amended by `PREREG-COMPOSE-AMEND.md` §8
and §13. Q1's common stages at (gpu, gpu). The parts are exhaustive records at `tested`, value 1
each, with `L = 3` proven, so `issue` computes 4 over `[0, 15]`. Their truth is not assumed: a
refuted part is a false record, its refutation a separate record, and each control's modified
implementation decides whether the refutation is genuine and whether the request is true.

The registration writes a refutation's point as `at`, a Lean keyword; the field is `pt`.
-/

namespace EvidenceContracts.Compose

open EvidenceContracts EvidenceContracts.Location EvidenceContracts.Weakest
open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

/-! ## (b) Part refutations, requests, the three rules -/

inductive PartId where
  | f
  | g
  deriving DecidableEq, Repr

structure PRef where
  part : PartId
  pt : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- A request for the composite claim: a range and a bound. -/
structure DReq where
  range : Rng
  bound : Nat
  deriving DecidableEq, Repr

inductive RRule where
  | blind
  | overlapX
  | transport
  deriving DecidableEq, Repr

/-- The refutation is about its part's contract: its bound is at least the part's value. -/
def PRef.about (vf vg : Nat) (r : PRef) : Bool :=
  match r.part with
  | .f => decide (vf ≤ r.b)
  | .g => decide (vg ≤ r.b)

/-- The values within `e` of the exact intermediate over `X`: computable from `f`'s bound. -/
def img (mf : Nat → Nat) (e : Nat) (X : Rng) : Rng := X.flatMap fun x => ball (mf x) e

def blocks (ρ : RRule) (mf : Nat → Nat) (vf vg : Nat) (q : DReq) (r : PRef) : Bool :=
  r.about vf vg && match ρ with
    | .blind => true
    | .overlapX => decide (r.pt ∈ q.range)
    | .transport => match r.part with
      | .f => decide (r.pt ∈ q.range)
      | .g => decide (r.pt ∈ img mf vf q.range)

/-- A request is admitted against an issued claim when its range is inside the issued range and
its bound is at least the issued value (`issueFor`, amendment §2.1). -/
def issueFor (o : Option DClaim) (q : DReq) : Bool :=
  match o with
  | some d => q.range.all (fun x => decide (x ∈ d.range)) && decide (d.value ≤ q.bound)
  | none => false

def admitQ (ρ : RRule) (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) (refs : List PRef)
    (q : DReq) : Bool :=
  issueFor (issue mf mg pf pg sn) q && refs.all fun r => !blocks ρ mf pf.value pg.value q r

/-- The refutation's point can be reached from the request's range: `f`'s at the point, `g`'s at
the composite's own intermediate (amendment §8). -/
def Reaches (fI : Nat → Nat) (X : Rng) (r : PRef) : Prop :=
  match r.part with
  | .f => r.pt ∈ X
  | .g => ∃ x ∈ X, fI x = r.pt

/-! ## The controls of §5.4 (amendment §8) -/

def pf4 : Part := ⟨.exhaustiveRun, 1, R16, cyl .s1 .gpu⟩
def pg4 : Part := ⟨.exhaustiveRun, 1, r09, cyl .s2 .gpu⟩

def frefIn : PRef := ⟨.f, 3, 1⟩
def frefOut : PRef := ⟨.f, 12, 1⟩
def grefIn : PRef := ⟨.g, 5, 1⟩
def grefOut : PRef := ⟨.g, 6, 1⟩

def qFin : DReq := ⟨R16, 4⟩
def qFout : DReq := ⟨List.range 8, 4⟩
def qGin : DReq := ⟨List.range' 10 6, 4⟩
def qGout : DReq := ⟨List.range 8, 4⟩

def fInI (x : Nat) : Nat := if x = 3 then 6 else cfI .gpu x
def fOutI (x : Nat) : Nat := if x = 12 then 11 else cfI .gpu x
def gInI (y : Nat) : Nat := if y = 5 then 25 else cgI .gpu y
def gOutI (y : Nat) : Nat := if y = 6 then 28 else cgI .gpu y

/-- The request holds of a two-stage composite. -/
def reqB (fI gI : Nat → Nat) (q : DReq) : Bool :=
  q.range.all fun x => decide (dist (gI (fI x)) (cM x) ≤ q.bound)

/-! ## Cells -/

theorem cell4_FREFIN_Blind : admitQ .blind cmf cmg pf4 pg4 snP [frefIn] qFin = false := by
  decide +kernel
theorem cell4_FREFIN_OverlapX : admitQ .overlapX cmf cmg pf4 pg4 snP [frefIn] qFin = false := by
  decide +kernel
theorem cell4_FREFIN_Transport : admitQ .transport cmf cmg pf4 pg4 snP [frefIn] qFin = false := by
  decide +kernel
theorem cell4_FREFOUT_Blind : admitQ .blind cmf cmg pf4 pg4 snP [frefOut] qFout = false := by
  decide +kernel
theorem cell4_FREFOUT_OverlapX : admitQ .overlapX cmf cmg pf4 pg4 snP [frefOut] qFout = true := by
  decide +kernel
theorem cell4_FREFOUT_Transport :
    admitQ .transport cmf cmg pf4 pg4 snP [frefOut] qFout = true := by decide +kernel
theorem cell4_GREFIN_Blind : admitQ .blind cmf cmg pf4 pg4 snP [grefIn] qGin = false := by
  decide +kernel
theorem cell4_GREFIN_OverlapX : admitQ .overlapX cmf cmg pf4 pg4 snP [grefIn] qGin = true := by
  decide +kernel
theorem cell4_GREFIN_Transport : admitQ .transport cmf cmg pf4 pg4 snP [grefIn] qGin = false := by
  decide +kernel
theorem cell4_GREFOUT_Blind : admitQ .blind cmf cmg pf4 pg4 snP [grefOut] qGout = false := by
  decide +kernel
theorem cell4_GREFOUT_OverlapX : admitQ .overlapX cmf cmg pf4 pg4 snP [grefOut] qGout = false := by
  decide +kernel
theorem cell4_GREFOUT_Transport :
    admitQ .transport cmf cmg pf4 pg4 snP [grefOut] qGout = true := by decide +kernel

/-! ## Truths -/

/-- FREF-IN: genuine (error 5 > 1 at x = 3); the request is false (error 15 at x = 3). -/
theorem truth4_FREFIN : 1 < dist (fInI 3) (cmf 3) ∧ reqB fInI (cgI .gpu) qFin = false ∧
    dist (cgI .gpu (fInI 3)) (cM 3) = 15 := by decide +kernel

/-- FREF-OUT: genuine (error 5); the request over `[0, 7]` is true, maximum 4. -/
theorem truth4_FREFOUT : dist (fOutI 12) (cmf 12) = 5 ∧ reqB fOutI (cgI .gpu) qFout = true ∧
    lmax (qFout.range.map fun x => dist (cgI .gpu (fOutI x)) (cM x)) = 4 := by decide +kernel

/-- GREF-IN: genuine (error 10 at y = 5); the request is false (error 10 at x = 10); the image of
`[10, 15]` is `[4, 8]`. -/
theorem truth4_GREFIN : dist (gInI 5) (cmg 5) = 10 ∧ reqB (cfI .gpu) gInI qGin = false ∧
    dist (gInI (cfI .gpu 10)) (cM 10) = 10 ∧
    (List.range 64).filter (fun y => decide (y ∈ img cmf 1 qGin.range)) = [4, 5, 6, 7, 8] := by
  decide +kernel

/-- GREF-OUT: genuine (error 10 at y = 6); the request is true (the image of `[0, 7]` is
`[0, 4]`; maximum 4). -/
theorem truth4_GREFOUT : dist (gOutI 6) (cmg 6) = 10 ∧ reqB (cfI .gpu) gOutI qGout = true ∧
    (List.range 64).filter (fun y => decide (y ∈ img cmf 1 qGout.range)) = [0, 1, 2, 3, 4] ∧
    lmax (qGout.range.map fun x => dist (gOutI (cfI .gpu x)) (cM x)) = 4 := by decide +kernel

/-- A whole refutation: a point and the output observed there. -/
structure WRef where
  pt : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- WHOLE: the executed composite fuses so that x = 1 gives 9 at (gpu, gpu). -/
def execW (σ : Assign) (x : Nat) : Nat := if σ = GGG ∧ x = 1 then 9 else comp cfI cgI σ x
def wWhole : WRef := ⟨1, 9⟩

/-- WHOLE: both parts true (COMPOK), and the whole refutation is genuine (error 9 > 4). -/
theorem truth4_WHOLE : BoundOn (cfI .gpu) cmf R16 1 ∧ BoundOn (cgI .gpu) cmg r09 1 ∧
    execW GGG wWhole.pt = wWhole.out ∧ 4 < dist wWhole.out (cM wWhole.pt) := by decide +kernel

/-! ## Part asks against a whole refutation -/

/-- A part's own ask, over its range with its bound: blocked by a refutation of that part about
its contract whose point lies in the range (`blind`: wherever it lies). Real rules read only part
refutations. -/
def partAdmit (ρ : RRule) (p : PartId) (X : Rng) (bnd : Nat) (prefs : List PRef) : Bool :=
  prefs.all fun r => !(r.part == p && decide (bnd ≤ r.b) && (ρ == .blind || decide (r.pt ∈ X)))

/-- `MblameParts`: a whole refutation blocks every part's ask. -/
def MblameParts (ρ : RRule) (p : PartId) (X : Rng) (bnd : Nat) (prefs : List PRef)
    (wrefs : List WRef) : Bool :=
  partAdmit ρ p X bnd prefs && wrefs.isEmpty

def rules : List RRule := [.blind, .overlapX, .transport]

theorem cell4_WHOLE_f : (rules.all fun ρ => partAdmit ρ .f R16 1 []) = true ∧
    MblameParts .transport .f R16 1 [] [wWhole] = false := by decide +kernel

theorem cell4_WHOLE_g : (rules.all fun ρ => partAdmit ρ .g r09 1 []) = true ∧
    MblameParts .transport .g r09 1 [] [wWhole] = false := by decide +kernel

/-- ATTR-F and ATTR-G share the whole refutation `⟨4, 12⟩`. -/
def wAttr : WRef := ⟨4, 12⟩
def attrFf (x : Nat) : Nat := if x = 4 then 4 else cfI .gpu x
def attrGg (y : Nat) : Nat := if y = 2 then 12 else cgI .gpu y

/-- **whole_ref_not_attributable** [eval]. In ATTR-F `f` is false and `g` true; in ATTR-G the
reverse; both produce the one genuine whole refutation `⟨4, 12⟩`. A function of the whole
refutation alone names one part for both, so it names a true part on one of them. -/
theorem whole_ref_not_attributable :
    (attrFf 4 ≠ cfI .gpu 4 ∧ 1 < dist (attrFf 4) (cmf 4) ∧ BoundOn (cgI .gpu) cmg r09 1 ∧
      cgI .gpu (attrFf 4) = wAttr.out) ∧
    (BoundOn (cfI .gpu) cmf R16 1 ∧ 1 < dist (attrGg 2) (cmg 2) ∧
      attrGg (cfI .gpu 4) = wAttr.out) ∧
    4 < dist wAttr.out (cM wAttr.pt) ∧
    ∀ blame : WRef → PartId, blame wAttr ≠ .f ∨ blame wAttr ≠ .g := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun blame => ?_⟩
  cases blame wAttr
  · exact .inr (by decide)
  · exact .inl (by decide)

/-! ## Properties -/

/-- **transport_blocks_reaching.** Given `f`'s bound on the request's range, a refutation about
its part that reaches the range is blocked by `Transport`. -/
theorem transport_blocks_reaching {fI mf : Nat → Nat} {vf vg : Nat} {q : DReq} {r : PRef}
    (hf : BoundOn fI mf q.range vf) (ha : r.about vf vg = true) (hr : Reaches fI q.range r) :
    blocks .transport mf vf vg q r = true := by
  unfold blocks
  rw [ha, Bool.true_and]
  unfold Reaches at hr
  cases hp : r.part with
  | f =>
    rw [hp] at hr
    exact decide_eq_true hr
  | g =>
    rw [hp] at hr
    obtain ⟨x, hx, heq⟩ := hr
    refine decide_eq_true (List.mem_flatMap.2 ⟨x, hx, mem_ball_iff_dist.2 ?_⟩)
    rw [← heq]
    exact hf x hx

/-- **chain_Transport_Blind** ([proof], by definition). -/
theorem chain_Transport_Blind {mf : Nat → Nat} {vf vg : Nat} {q : DReq} {r : PRef}
    (h : blocks .transport mf vf vg q r = true) : blocks .blind mf vf vg q r = true := by
  unfold blocks at h ⊢
  simp only [Bool.and_eq_true] at h
  simp [h.1]

/-- **whole_ref_some_premise.** Under `Separable`, a genuine whole refutation inside an issued
claim's conditions and range means that some premise is false; it does not say which. -/
theorem whole_ref_some_premise {execC : Assign → Nat → Nat} {fI gI : Loc → Nat → Nat}
    {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim} {σ : Assign} {x : Nat}
    (h : issue mf mg pf pg sn = some d) (hsep : Separable execC fI gI d) (hk : sn.kind = .proven)
    (hc : d.cond σ = true) (hx : x ∈ d.range) (hw : d.value < dist (execC σ x) (mg (mf x))) :
    ¬ ((∀ σ, pf.cond σ = true → BoundOn (fI σ.s1) mf pf.range pf.value) ∧
      (∀ σ, pg.cond σ = true → BoundOn (gI σ.s2) mg pg.range pg.value) ∧ sn.Valid mg) :=
  fun ⟨hf, hg, hs⟩ => Nat.lt_irrefl _
    (Nat.lt_of_lt_of_le hw (measComp_sound_under h hsep hf hg hk hs σ hc x hx))

/-- The product's `deriveFromAbout`, with one refuted record under a premise key. -/
def prodRef (key : String) (pt : Int) (q : Assurance.Domain) : Option Assurance.Status :=
  (Assurance.deriveFromAbout
    [pclaim "f" .tested (dom "x" 0 15), pclaim "g" .tested (dom "x" 0 15),
      pclaim key .refuted (dom "x" pt pt)]
    "composite" (some "composite") (some q) "" "" [("f", some "f"), ("g", some "g")]).map
    (·.status)

/-- **prod_part_refuted** [eval]: `refuted` in all four controls; the product is `Blind`. -/
theorem prod_part_refuted : prodRef "f" 3 (dom "x" 0 15) = some .refuted ∧
    prodRef "f" 12 (dom "x" 0 7) = some .refuted ∧ prodRef "g" 5 (dom "x" 10 15) = some .refuted ∧
    prodRef "g" 6 (dom "x" 0 7) = some .refuted := by decide +kernel

/-! ## Mutants of Q4 -/

/-- `MpartIgnored`: issued without reading part refutations. -/
def MpartIgnored (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) (_refs : List PRef)
    (q : DReq) : Bool :=
  issueFor (issue mf mg pf pg sn) q

theorem kill_MpartIgnored : MpartIgnored cmf cmg pf4 pg4 snP [frefIn] qFin = true ∧
    reqB fInI (cgI .gpu) qFin = false := by decide +kernel

/-- `Mnumeric` is `OverlapX` used as the rule. -/
theorem kill_Mnumeric : admitQ .overlapX cmf cmg pf4 pg4 snP [grefIn] qGin = true ∧
    admitQ .transport cmf cmg pf4 pg4 snP [grefIn] qGin = false ∧
    reqB (cfI .gpu) gInI qGin = false := by decide +kernel

theorem kill_MblameParts : MblameParts .transport .f R16 1 [] [wWhole] = false ∧
    MblameParts .transport .g r09 1 [] [wWhole] = false ∧
    BoundOn (cfI .gpu) cmf R16 1 ∧ BoundOn (cgI .gpu) cmg r09 1 := by decide +kernel

/-! ## (a) Encoded subject check (amendment nit 8): scheme D's `cidR` separates the subjects -/

/-- A refuted record about `split`, the stand-in subject of the composite. -/
def wholeEncR : Evid scale W := runE (ct hSplit (.within 2) 0 65535) idF wfW (st := .refuted)
def wholeEncL : List (EvidD scale W) := toDs [r4E, wholeEncR]
def partEncReq : EContract scale W := ct hFixed (.within 2) 0 65535

theorem cell4enc_WHOLE_W0 : W0 wholeEncL partEncReq .tested :=
  W0_normal.2 ⟨r4E.toD, wit_of (by simp [wholeEncL, toDs]) rfl rfl (by decide +kernel),
    def0_iff.2 (by decide +kernel), ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩
theorem cell4enc_WHOLE_W5 : W5 wholeEncL partEncReq .tested := chain_W0_W5 cell4enc_WHOLE_W0
theorem cell4enc_WHOLE_W1 : W1 wholeEncL partEncReq .tested := chain_W5_W1 cell4enc_WHOLE_W5
theorem cell4enc_WHOLE_W2o : W2o wholeEncL partEncReq .tested := chain_W1_W2o cell4enc_WHOLE_W1
theorem cell4enc_WHOLE_W2 : W2 wholeEncL partEncReq .tested := chain_W2o_W2 cell4enc_WHOLE_W2o

end EvidenceContracts.Compose
