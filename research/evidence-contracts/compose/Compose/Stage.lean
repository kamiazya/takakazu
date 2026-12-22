import Location.Stage
import EvidenceContracts.ValuedS2

/-!
# Two-stage composition: bounds, sensitivity, the pullback and the issuing rule (Q1)

Pre-registration: `PREREG-COMPOSE.md` §3.1, §3.2 and §5.1, as amended by
`PREREG-COMPOSE-AMEND.md` §1, §3 and §13. Stage `f` is LOCATION's stage `s1` and stage `g` its
stage `s2`; the composite is `gI σ.s2 (fI σ.s1 x)` against the composite model `mg (mf x)`. Ranges
are finite lists of `Nat`. The sensitivity is that of `g`'s model `mg`.

The issuing rule `issue` of §3.2 is defined here rather than in `Issue.lean`, because the Q1
cells of this file read it; `Issue.lean` holds the Q3 cells and the product comparison.

Each mutant is `assemble` with one component replaced, beside the real rule.
-/

namespace EvidenceContracts.Compose

open EvidenceContracts EvidenceContracts.Location

/-! ## Ranges, balls, the pullback -/

abbrev Rng := List Nat

/-- The values within `e` of `y`, truncated at 0. -/
def ball (y e : Nat) : Rng := List.range' (y - e) (y + e + 1 - (y - e))

theorem mem_ball_iff_dist {z y e : Nat} : z ∈ ball y e ↔ dist z y ≤ e := by
  unfold ball dist
  simp only [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨z - (y - e), by omega, by omega⟩

theorem self_mem_ball (y e : Nat) : y ∈ ball y e := mem_ball_iff_dist.2 (by unfold dist; omega)

/-- The intersection of two ranges, as a filter. -/
def rinter (Y S : Rng) : Rng := Y.filter fun z => decide (z ∈ S)

theorem mem_rinter {z : Nat} {Y S : Rng} : z ∈ rinter Y S ↔ z ∈ Y ∧ z ∈ S := by
  simp [rinter]

abbrev BoundOn (impl m : Nat → Nat) (X : Rng) (e : Nat) : Prop := ∀ x ∈ X, dist (impl x) (m x) ≤ e

abbrev LipOn (m : Nat → Nat) (S : Rng) (L : Nat) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, dist (m a) (m b) ≤ L * dist a b

abbrev MonoOn (m : Nat → Nat) (S : Rng) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≤ b → m a ≤ m b

/-- The local modulus of `m` at `y`, radius `e`, read at the ball's endpoints. -/
def ω (m : Nat → Nat) (y e : Nat) : Nat := max (m (y + e) - m y) (m y - m (y - e))

/-- The inputs whose every value within `e` of the exact intermediate lies in `Y`. -/
def pull (X : Rng) (mf : Nat → Nat) (e : Nat) (Y : Rng) : Rng :=
  X.filter fun x => (ball (mf x) e).all fun z => decide (z ∈ Y)

/-- **pull_sound.** A pulled-back input is an input of `X` whose whole ball lies in `Y`. -/
theorem pull_sound {X : Rng} {mf : Nat → Nat} {e : Nat} {Y : Rng} {x : Nat}
    (h : x ∈ pull X mf e Y) : x ∈ X ∧ ∀ z, dist z (mf x) ≤ e → z ∈ Y := by
  simp only [pull, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun z hz => h.2 z (mem_ball_iff_dist.2 hz)⟩

/-- **cover_of_bound.** The pullback needs only `f`'s bound: the approximation lands in `Y`. -/
theorem cover_of_bound {fI mf : Nat → Nat} {X : Rng} {e : Nat} {Y : Rng} {x : Nat}
    (hx : x ∈ pull X mf e Y) (hf : BoundOn fI mf X e) : fI x ∈ Y :=
  (pull_sound hx).2 _ (hf x (pull_sound hx).1)

/-! ## Composition of proven bounds -/

/-- **comp_sound** (restated from the error-budget branch's `comp_budget`, on `Nat`). -/
theorem comp_sound {fI gI mf mg : Nat → Nat} {X Y S : Rng} {ef eg L x : Nat}
    (hf : BoundOn fI mf X ef) (hg : BoundOn gI mg Y eg) (hL : LipOn mg S L)
    (hx : x ∈ pull X mf ef (rinter Y S)) :
    dist (gI (fI x)) (mg (mf x)) ≤ eg + L * ef := by
  obtain ⟨hX, hb⟩ := pull_sound hx
  have hfx := hf x hX
  have hy := mem_rinter.1 (hb _ hfx)
  have hc := mem_rinter.1 (hb (mf x) (by unfold dist; omega))
  have h1 := hg _ hy.1
  have h2 := hL _ hy.2 _ hc.2
  have h3 : L * dist (fI x) (mf x) ≤ L * ef := Nat.mul_le_mul_left _ hfx
  have h4 := dist_triangle (gI (fI x)) (mg (fI x)) (mg (mf x))
  omega

/-- **comp_sound_mono.** Under a monotone model the bound is pointwise: `eg + ω mg (mf x) ef`. -/
theorem comp_sound_mono {fI gI mf mg : Nat → Nat} {X Y S : Rng} {ef eg x : Nat}
    (hf : BoundOn fI mf X ef) (hg : BoundOn gI mg Y eg) (hM : MonoOn mg S)
    (hx : x ∈ pull X mf ef (rinter Y S)) :
    dist (gI (fI x)) (mg (mf x)) ≤ eg + ω mg (mf x) ef := by
  obtain ⟨hX, hb⟩ := pull_sound hx
  have hfx := hf x hX
  have hy := mem_rinter.1 (hb _ hfx)
  have hhi := mem_rinter.1 (hb (mf x + ef) (by unfold dist; omega))
  have hlo := mem_rinter.1 (hb (mf x - ef) (by unfold dist; omega))
  have hc := mem_rinter.1 (hb (mf x) (by unfold dist; omega))
  have h1 := hg _ hy.1
  have h2 : dist (mg (fI x)) (mg (mf x)) ≤ ω mg (mf x) ef := by
    unfold dist at hfx
    unfold ω
    by_cases hle : mf x ≤ fI x
    · have a := hM _ hc.2 _ hy.2 hle
      have b := hM _ hy.2 _ hhi.2 (by omega)
      have : dist (mg (fI x)) (mg (mf x)) ≤ mg (mf x + ef) - mg (mf x) := by unfold dist; omega
      exact Nat.le_trans this (Nat.le_max_left _ _)
    · have a := hM _ hy.2 _ hc.2 (by omega)
      have b := hM _ hlo.2 _ hy.2 (by omega)
      have : dist (mg (fI x)) (mg (mf x)) ≤ mg (mf x) - mg (mf x - ef) := by unfold dist; omega
      exact Nat.le_trans this (Nat.le_max_right _ _)
  have h4 := dist_triangle (gI (fI x)) (mg (fI x)) (mg (mf x))
  omega

/-- **lip_imp_modulus** (helper; moved out of the registered names by amendment §6). -/
theorem lip_imp_modulus {mg : Nat → Nat} {S : Rng} {L y e : Nat} (hL : LipOn mg S L)
    (hS : ∀ z, dist z y ≤ e → z ∈ S) : ω mg y e ≤ L * e := by
  have hy := hS y (by unfold dist; omega)
  have hp := hS (y + e) (by unfold dist; omega)
  have hm := hS (y - e) (by unfold dist; omega)
  have a := Nat.le_trans (hL _ hp _ hy) (Nat.mul_le_mul_left L (show dist (y + e) y ≤ e by
    unfold dist; omega))
  have b := Nat.le_trans (hL _ hy _ hm) (Nat.mul_le_mul_left L (show dist y (y - e) ≤ e by
    unfold dist; omega))
  unfold dist at a b
  unfold ω
  exact Nat.max_le.2 ⟨by omega, by omega⟩

/-- **no_bound_without_sensitivity.** For every bound function `B` there are stages with
`e_f = 1`, `e_g = 0`, every registered coverage premise, and a composite error above `B 1 0`:
a step of height `B 1 0 + 1`. -/
theorem no_bound_without_sensitivity (B : Nat → Nat → Nat) :
    ∃ mf fI mg gI : Nat → Nat, ∃ X Y : Rng, BoundOn fI mf X 1 ∧ BoundOn gI mg Y 0 ∧
      (∀ x ∈ X, x ∈ pull X mf 1 Y) ∧ ∃ x ∈ X, B 1 0 < dist (gI (fI x)) (mg (mf x)) := by
  refine ⟨fun x => x, fun x => x + 1, fun y => if 1 ≤ y then B 1 0 + 1 else 0,
    fun y => if 1 ≤ y then B 1 0 + 1 else 0, [0], [0, 1], ?_, ?_, ?_, 0, by simp, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    decide
  · intro y _
    unfold dist
    omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    decide
  · show B 1 0 < dist (B 1 0 + 1) 0
    unfold dist
    omega

/-! ## Part records, sensitivity premises, the composite claim (§3.2, amendment §3) -/

/-- The run conditions a record speaks for. -/
abbrev Cond := Assign → Bool

/-- The cylinder of a stage's location. -/
def cyl (s : Stage) (l : Loc) : Cond := fun σ => σ.at s == l

def allC : Cond := fun _ => true

/-- A part record: kind, value, range, run conditions. Its truth is decided by the fixtures. -/
structure Part where
  kind : Kind
  value : Nat
  range : Rng
  cond : Cond

inductive SensKind where
  | proven
  | declared
  | measured
  | absent
  deriving DecidableEq, Repr

/-- A sensitivity premise of `g`'s model: Lipschitz with a constant, or monotone. -/
inductive Sens where
  | lip (kind : SensKind) (L : Nat) (S : Rng)
  | mono (kind : SensKind) (S : Rng)

def Sens.kind : Sens → SensKind
  | .lip k _ _ => k
  | .mono k _ => k

def Sens.S : Sens → Rng
  | .lip _ _ S => S
  | .mono _ S => S

/-- What a proven premise carries; a declared, measured or absent one carries nothing. -/
def Sens.Valid (mg : Nat → Nat) : Sens → Prop
  | .lip .proven L S => LipOn mg S L
  | .mono .proven S => MonoOn mg S
  | _ => True

abbrev Metric := Evident.Computation.Quality.Metric
abbrev mProven : Metric := RealizationEvidence.maxErrorProven'
abbrev mObserved : Metric := RealizationEvidence.maxErrorObserved
abbrev mEstimated : Metric := RealizationEvidence.maxErrorEstimated

/-- A composite claim. -/
structure DClaim where
  metric : Metric
  value : Nat
  range : Rng
  cond : Cond
  assumptions : List String

/-- What a claim states, with its condition set listed over the 8 assignments. -/
structure View where
  metric : Metric
  value : Nat
  range : Rng
  conds : List Assign
  assumptions : List String
  deriving DecidableEq, Repr

def DClaim.view (d : DClaim) : View :=
  ⟨d.metric, d.value, d.range, allAssign.filter d.cond, d.assumptions⟩

def toolSep : String := "tool:separable"

def isRun : Kind → Bool
  | .exhaustiveRun => true
  | .sampledRun => true
  | _ => false

/-- The metric of the composite claim by the parts' kinds, the table of §5.3. -/
def KD : Kind → Kind → Metric
  | .proof, .proof => mProven
  | _, _ => mEstimated

def dRange (mf : Nat → Nat) (pf pg : Part) (sn : Sens) : Rng :=
  pull pf.range mf pf.value (rinter pg.range sn.S)

def dCond (pf pg : Part) : Cond := fun σ => pf.cond σ && pg.cond σ

def dValue (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Nat :=
  match sn with
  | .lip _ L _ => pg.value + L * pf.value
  | .mono _ _ => pg.value + lmax ((dRange mf pf pg sn).map fun x => ω mg (mf x) pf.value)

def dMetric (kd : Kind → Kind → Metric) (pf pg : Part) (sn : Sens) : Metric :=
  match sn.kind with
  | .proven => kd pf.kind pg.kind
  | _ => mEstimated

def dAssm (pf pg : Part) : List String := if isRun pf.kind || isRun pg.kind then [toolSep] else []

/-- A declared or absent premise is refused. -/
def gate : SensKind → Bool
  | .proven => true
  | .measured => true
  | _ => false

/-- A claim from its components, refused when the gate fails or a scope is empty. -/
def assemble (ok : Bool) (rg : Rng) (cd : Cond) (v : Nat) (μ : Metric) (as : List String) :
    Option DClaim :=
  if ok && !rg.isEmpty && !(allAssign.filter cd).isEmpty then some ⟨μ, v, rg, cd, as⟩ else none

/-- **The issuing rule** (§3.2 as amended by §3). -/
def issue (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) (dAssm pf pg)

theorem issue_some {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue mf mg pf pg sn = some d) :
    gate sn.kind = true ∧ d.range = dRange mf pf pg sn ∧ d.cond = dCond pf pg ∧
      d.value = dValue mf mg pf pg sn ∧ d.metric = dMetric KD pf pg sn ∧
      d.assumptions = dAssm pf pg ∧ d.range ≠ [] := by
  unfold issue assemble at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    exact ⟨hc.1.1, rfl, rfl, rfl, rfl, rfl, hc.1.2⟩
  · cases h

/-- **issuePP_sound.** A composite claim issued from parts whose bounds hold at their
conditions, under a proven sensitivity premise, is a true upper bound at every condition of its
set and every input of its range. -/
theorem issuePP_sound {fI gI : Loc → Nat → Nat} {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens}
    {d : DClaim} (h : issue mf mg pf pg sn = some d)
    (hf : ∀ σ, pf.cond σ = true → BoundOn (fI σ.s1) mf pf.range pf.value)
    (hg : ∀ σ, pg.cond σ = true → BoundOn (gI σ.s2) mg pg.range pg.value)
    (hk : sn.kind = .proven) (hs : sn.Valid mg) :
    ∀ σ, d.cond σ = true → ∀ x ∈ d.range, dist (gI σ.s2 (fI σ.s1 x)) (mg (mf x)) ≤ d.value := by
  obtain ⟨-, hr, hc, hv, -⟩ := issue_some h
  intro σ hσ x hx
  rw [hc] at hσ
  rw [hr] at hx
  simp only [dCond, Bool.and_eq_true] at hσ
  rw [hv]
  cases sn with
  | lip k L S =>
    simp only [Sens.kind] at hk
    subst hk
    exact comp_sound (hf σ hσ.1) (hg σ hσ.2) hs hx
  | mono k S =>
    simp only [Sens.kind] at hk
    subst hk
    refine Nat.le_trans (comp_sound_mono (hf σ hσ.1) (hg σ hσ.2) hs hx) ?_
    show _ ≤ pg.value + lmax ((dRange mf pf pg (.mono .proven S)).map fun x => ω mg (mf x) pf.value)
    have hmem : ω mg (mf x) pf.value ∈
        (dRange mf pf pg (.mono .proven S)).map fun x => ω mg (mf x) pf.value :=
      List.mem_map.2 ⟨x, hx, rfl⟩
    exact Nat.add_le_add_left (le_lmax hmem) _

/-! ## Truth of a composite claim, decided by the stage functions -/

/-- The composite of the two stages as run alone. -/
def comp (fI gI : Loc → Nat → Nat) : Assign → Nat → Nat := fun σ x => gI σ.s2 (fI σ.s1 x)

/-- An upper-bound claim holds of the executed composite `ex` against the composite model `m`. -/
def holdsB (ex : Assign → Nat → Nat) (m : Nat → Nat) (d : DClaim) : Bool :=
  allAssign.all fun σ => !d.cond σ || d.range.all fun x => decide (dist (ex σ x) (m x) ≤ d.value)

/-- The largest error of `ex σ` over `X`. -/
def maxAt (ex : Assign → Nat → Nat) (m : Nat → Nat) (X : Rng) (σ : Assign) : Nat :=
  lmax (X.map fun x => dist (ex σ x) (m x))

/-! ## The Q1 fixtures (§5.1, registered before the build) -/

def R16 : Rng := List.range 16
def r09 : Rng := List.range 9

def cmf (x : Nat) : Nat := x / 2
def cfI : Loc → Nat → Nat
  | .gpu, x => (x + 1) / 2
  | .cpu, x => x / 2
def cmg (y : Nat) : Nat := 3 * y
def cgI : Loc → Nat → Nat
  | .gpu, y => 3 * y + y % 2
  | .cpu, y => 3 * y

/-- The composite model of the common stages. -/
def cM (x : Nat) : Nat := cmg (cmf x)

/-- COMPOK's parts and premise. -/
def pfP : Part := ⟨.proof, 1, R16, allC⟩
def pgP : Part := ⟨.proof, 1, r09, allC⟩
def snP : Sens := .lip .proven 3 r09

/-- STEP. -/
def mgS (y : Nat) : Nat := if 5 ≤ y then 100 else 0
def pgS : Part := ⟨.proof, 0, r09, allC⟩

/-- RANGE (`g`'s implementation `gr` against the common model). -/
def gr (y : Nat) : Nat := if y ≤ 7 then 3 * y else 3 * y + 50
def pgR : Part := ⟨.proof, 0, List.range 8, allC⟩

/-- LIPRANGE (`gr` as both model and implementation). -/
def pgL : Part := ⟨.proof, 0, r09, allC⟩
def snL : Sens := .lip .proven 3 (List.range 8)

/-- SCOPEX. -/
def gx (y : Nat) : Nat := if 8 ≤ y then 3 * y else 3 * y + 20
def r815 : Rng := List.range' 8 8
def pgX : Part := ⟨.proof, 0, r815, allC⟩
def snX : Sens := .lip .proven 3 R16

/-- NONMONO. -/
def fn : Loc → Nat → Nat := fun _ x => x / 2 + x % 3
def mgn (y : Nat) : Nat := if y = 6 then 100 else y
def pfN : Part := ⟨.proof, 2, [10, 11], allC⟩
def pgN : Part := ⟨.proof, 0, R16, allC⟩
def snN : Sens := .mono .declared R16

/-- MONO. -/
def mq (y : Nat) : Nat := y * y
def pgQ : Part := ⟨.proof, 0, r09, allC⟩
def snQ : Sens := .mono .proven r09

/-- SCOPECOND (amendment §1). -/
def pfC : Part := ⟨.proof, 1, R16, cyl .s1 .gpu⟩
def pgC : Part := ⟨.proof, 0, r09, cyl .s2 .cpu⟩

/-! ## Q1 fixture facts -/

/-- **compok_attained** [eval]: COMPOK's bound 4 is reached at x = 1 (at gpu, gpu). -/
theorem compok_attained : dist (cgI .gpu (cfI .gpu 1)) (cM 1) = 4 ∧
    (issue cmf cmg pfP pgP snP).map (·.value) = some 4 := by decide +kernel

/-- **step_not_lip1** [exh]. -/
theorem step_not_lip1 : ¬ LipOn mgS r09 1 := by decide +kernel

/-- **step_lip100** [exh]. -/
theorem step_lip100 : LipOn mgS r09 100 := by decide +kernel

/-- **range_pull_fixture** [eval]: RANGE's pullback is `[0, 13]`, nonempty and strictly smaller
than `X_f`. -/
theorem range_pull_fixture : pull R16 cmf 1 (rinter (List.range 8) r09) = List.range 14 ∧
    List.range 14 ≠ [] ∧ List.range 14 ≠ R16 := by decide +kernel

/-- **scopex_pull_empty** [eval]. -/
theorem scopex_pull_empty : pull R16 cmf 1 (rinter r815 R16) = [] := by decide +kernel

/-- **mono_fixture** [exh]: `MonoOn mq [0, 8]` holds, and the issued value is `max ω = 15`. -/
theorem mono_fixture : MonoOn mq r09 ∧
    lmax (R16.map fun x => ω mq (cmf x) 1) = 15 ∧
    (issue cmf mq pfP pgQ snQ).map (·.value) = some 15 := by decide +kernel

/-! ## Q1 cells: the real rule on each control -/

theorem cell1_COMPOK : (issue cmf cmg pfP pgP snP).map DClaim.view =
    some ⟨mProven, 4, R16, allAssign, []⟩ := by decide +kernel

/-- STEP: refused with a declared `L = 1`; with `L = 100` proven, value 100. -/
theorem cell1_STEP : (issue cmf mgS pfP pgS (.lip .declared 1 r09)).isNone ∧
    (issue cmf mgS pfP pgS (.lip .proven 100 r09)).map DClaim.view =
      some ⟨mProven, 100, R16, allAssign, []⟩ := by decide +kernel

theorem cell1_RANGE : (issue cmf cmg pfP pgR snP).map DClaim.view =
    some ⟨mProven, 3, List.range 14, allAssign, []⟩ := by decide +kernel

theorem cell1_LIPRANGE : (issue cmf gr pfP pgL snL).map DClaim.view =
    some ⟨mProven, 3, List.range 14, allAssign, []⟩ := by decide +kernel

theorem cell1_SCOPEX : (issue cmf cmg pfP pgX snX).isNone := by decide +kernel

/-- NONMONO: refused, and `MonoOn mgn [0, 15]` is false. -/
theorem cell1_NONMONO : (issue cmf mgn pfN pgN snN).isNone ∧ ¬ MonoOn mgn R16 := by decide +kernel

theorem cell1_MONO : (issue cmf mq pfP pgQ snQ).map DClaim.view =
    some ⟨mProven, 15, R16, allAssign, []⟩ := by decide +kernel

theorem cell1_SCOPECOND : (issue cmf cmg pfC pgC snP).map DClaim.view =
    some ⟨mProven, 3, R16, [GGC, CGC], []⟩ := by decide +kernel

/-! ## Q1 truths, from the stage functions -/

/-- COMPOK: maxima 4, 3, 1, 0 at (s1, s2) = (G, G), (G, C), (C, G), (C, C); the parts are true. -/
theorem truth1_COMPOK : (maxAt (comp cfI cgI) cM R16 GGG, maxAt (comp cfI cgI) cM R16 GGC,
      maxAt (comp cfI cgI) cM R16 GCG, maxAt (comp cfI cgI) cM R16 GCC) = (4, 3, 1, 0) ∧
    BoundOn (cfI .gpu) cmf R16 1 ∧ BoundOn (cfI .cpu) cmf R16 1 ∧
    BoundOn (cgI .gpu) cmg r09 1 ∧ BoundOn (cgI .cpu) cmg r09 1 := by decide +kernel

/-- STEP: error 100 at x = 9 (s1 at gpu); with `L = 100` the issued claim holds. -/
theorem truth1_STEP : dist (mgS (cfI .gpu 9)) (mgS (cmf 9)) = 100 ∧
    maxAt (comp cfI fun _ => mgS) (fun x => mgS (cmf x)) R16 GGG = 100 ∧
    BoundOn mgS mgS r09 0 ∧
    (issue cmf mgS pfP pgS (.lip .proven 100 r09)).map
      (holdsB (comp cfI fun _ => mgS) (fun x => mgS (cmf x))) = some true := by decide +kernel

/-- RANGE: true on `[0, 13]` at every assignment; error 53 at x = 15. -/
theorem truth1_RANGE : BoundOn gr cmg (List.range 8) 0 ∧
    (allAssign.all fun σ => (List.range 14).all fun x =>
      decide (dist (comp cfI (fun _ => gr) σ x) (cM x) ≤ 3)) = true ∧
    dist (gr (cfI .gpu 15)) (cM 15) = 53 := by decide +kernel

/-- LIPRANGE: `gr` is 3-Lipschitz on `[0, 7]` only; true on `[0, 13]`; error 53 at x = 15. -/
theorem truth1_LIPRANGE : LipOn gr (List.range 8) 3 ∧ ¬ LipOn gr r09 3 ∧
    (allAssign.all fun σ => (List.range 14).all fun x =>
      decide (dist (comp cfI (fun _ => gr) σ x) (gr (cmf x)) ≤ 3)) = true ∧
    dist (gr (cfI .gpu 15)) (gr (cmf 15)) = 53 := by decide +kernel

/-- SCOPEX: error 23 at x = 9 (s1 at gpu); over `[8, 15]` the maximum is 23 at gpu and 20 at
cpu. -/
theorem truth1_SCOPEX : BoundOn gx cmg r815 0 ∧ dist (gx (cfI .gpu 9)) (cM 9) = 23 ∧
    maxAt (comp cfI fun _ => gx) cM r815 GGG = 23 ∧
    maxAt (comp cfI fun _ => gx) cM r815 GCG = 20 := by decide +kernel

/-- NONMONO: the parts are true, and the error is 95 at x = 10 (`fn 10 = 6`). -/
theorem truth1_NONMONO : BoundOn (fn .gpu) cmf [10, 11] 2 ∧ BoundOn mgn mgn R16 0 ∧
    fn .gpu 10 = 6 ∧ dist (mgn (fn .gpu 10)) (mgn (cmf 10)) = 95 := by decide +kernel

/-- MONO: maximum error 15 at gpu, attained; the issued claim holds. -/
theorem truth1_MONO : maxAt (comp cfI fun _ => mq) (fun x => mq (cmf x)) R16 GGG = 15 ∧
    (issue cmf mq pfP pgQ snQ).map (holdsB (comp cfI fun _ => mq) (fun x => mq (cmf x))) =
      some true := by decide +kernel

/-- SCOPECOND: at (G, C) the maximum is 3; at (G, G) it is 4. -/
theorem truth1_SCOPECOND : maxAt (comp cfI cgI) cM R16 GGC = 3 ∧
    maxAt (comp cfI cgI) cM R16 GGG = 4 ∧
    (issue cmf cmg pfC pgC snP).map (holdsB (comp cfI cgI) cM) = some true := by decide +kernel

/-! ## Q1 mutants, each `assemble` with one component replaced -/

/-- `Mnaive`: the value without the sensitivity, `e_g + e_f`. -/
def Mnaive (mf _mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (pg.value + pf.value)
    (dMetric KD pf pg sn) (dAssm pf pg)

/-- A declared Lipschitz premise read as proven. -/
def Sens.lipDeclAsProven : Sens → Sens
  | .lip .declared L S => .lip .proven L S
  | s => s

/-- A declared monotone premise read as proven. -/
def Sens.monoDeclAsProven : Sens → Sens
  | .mono .declared S => .mono .proven S
  | s => s

/-- `MLdecl`: a declared `L` is used as if proven. -/
def MLdecl (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  issue mf mg pf pg sn.lipDeclAsProven

/-- `Mendpoint`: the monotone premise is not required; ω is still read at the endpoints. -/
def Mendpoint (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  issue mf mg pf pg sn.monoDeclAsProven

/-- `Mimage`: `g`'s range is checked at the exact intermediate `mf x`. -/
def Mimage (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind)
    (pf.range.filter fun x => decide (mf x ∈ pg.range) &&
      (ball (mf x) pf.value).all fun z => decide (z ∈ sn.S))
    (dCond pf pg) (dValue mf mg pf pg sn) (dMetric KD pf pg sn) (dAssm pf pg)

/-- `MlipImage`: the sensitivity set is checked at the exact intermediate `mf x`. -/
def MlipImage (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind)
    (pf.range.filter fun x => (ball (mf x) pf.value).all (fun z => decide (z ∈ pg.range)) &&
      decide (mf x ∈ sn.S))
    (dCond pf pg) (dValue mf mg pf pg sn) (dMetric KD pf pg sn) (dAssm pf pg)

/-- `MnaiveRange`: the range is `X_f ∩ Y_g` as numbers. -/
def MnaiveRange (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (rinter pf.range pg.range) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) (dAssm pf pg)

/-- `Mwide`: the condition set is the union. -/
def Mwide (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (fun σ => pf.cond σ || pg.cond σ)
    (dValue mf mg pf pg sn) (dMetric KD pf pg sn) (dAssm pf pg)

/-- **kill_Mnaive** (restated from the error-budget branch's `comp_naive_fails`, on COMPOK). -/
theorem kill_Mnaive : (issue cmf cmg pfP pgP snP).map (holdsB (comp cfI cgI) cM) = some true ∧
    (Mnaive cmf cmg pfP pgP snP).map DClaim.view = some ⟨mProven, 2, R16, allAssign, []⟩ ∧
    (Mnaive cmf cmg pfP pgP snP).map (holdsB (comp cfI cgI) cM) = some false := by
  decide +kernel

theorem kill_MLdecl : (issue cmf mgS pfP pgS (.lip .declared 1 r09)).isNone ∧
    (MLdecl cmf mgS pfP pgS (.lip .declared 1 r09)).map DClaim.view =
      some ⟨mProven, 1, R16, allAssign, []⟩ ∧
    (MLdecl cmf mgS pfP pgS (.lip .declared 1 r09)).map
      (holdsB (comp cfI fun _ => mgS) (fun x => mgS (cmf x))) = some false := by decide +kernel

theorem kill_Mimage : (issue cmf cmg pfP pgR snP).map (holdsB (comp cfI fun _ => gr) cM) =
      some true ∧
    (Mimage cmf cmg pfP pgR snP).map DClaim.view = some ⟨mProven, 3, R16, allAssign, []⟩ ∧
    (Mimage cmf cmg pfP pgR snP).map (holdsB (comp cfI fun _ => gr) cM) = some false := by
  decide +kernel

/-- **kill_MlipImage** (restated from the error-budget branch's `comp_needs_range_of_approx`). -/
theorem kill_MlipImage :
    (issue cmf gr pfP pgL snL).map (holdsB (comp cfI fun _ => gr) (fun x => gr (cmf x))) =
      some true ∧
    (MlipImage cmf gr pfP pgL snL).map DClaim.view = some ⟨mProven, 3, R16, allAssign, []⟩ ∧
    (MlipImage cmf gr pfP pgL snL).map
      (holdsB (comp cfI fun _ => gr) (fun x => gr (cmf x))) = some false := by decide +kernel

theorem kill_MnaiveRange : (issue cmf cmg pfP pgX snX).isNone ∧
    (MnaiveRange cmf cmg pfP pgX snX).map DClaim.view = some ⟨mProven, 3, r815, allAssign, []⟩ ∧
    (MnaiveRange cmf cmg pfP pgX snX).map (holdsB (comp cfI fun _ => gx) cM) = some false := by
  decide +kernel

theorem kill_Mendpoint : (issue cmf mgn pfN pgN snN).isNone ∧
    (Mendpoint cmf mgn pfN pgN snN).map DClaim.view =
      some ⟨mProven, 2, [10, 11], allAssign, []⟩ ∧
    (Mendpoint cmf mgn pfN pgN snN).map (holdsB (comp fn fun _ => mgn) (fun x => mgn (cmf x))) =
      some false := by decide +kernel

/-- **kill_Mwide.** The union admits (G, G), error 4 > 3. Besides (G, C) it admits (C, C), error
0, which is true; it does not admit (C, G), since neither cylinder contains it. -/
theorem kill_Mwide : (issue cmf cmg pfC pgC snP).map (holdsB (comp cfI cgI) cM) = some true ∧
    (Mwide cmf cmg pfC pgC snP).map DClaim.view =
      some ⟨mProven, 3, R16, [GGG, GGC, GCC, CGG, CGC, CCC], []⟩ ∧
    (Mwide cmf cmg pfC pgC snP).map (holdsB (comp cfI cgI) cM) = some false ∧
    maxAt (comp cfI cgI) cM R16 GCC = 0 := by
  decide +kernel

end EvidenceContracts.Compose
