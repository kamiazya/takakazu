import Compose.Refute

/-!
# Set-valued stages and plans with per-stage locations (Q5), and vacuity

Pre-registration: `PREREG-COMPOSE.md` §3.5 and §5.5, as amended by `PREREG-COMPOSE-AMEND.md` §2
and §4 and the re-review response. A plan is a list in application order. A stage carries proof
records per location, its model, its implementation per location, and a proven Lipschitz premise.
`planIssue p σ X` folds over the stages with an accumulated bound; at each stage a record is usable
when its condition holds at `σ` and, for every `x ∈ X`, the ball around the exact intermediate with
the accumulated radius lies in its range and the sensitivity set. A plan claim covers `X` or is
not issued.

The amendment puts the soundness of a record (`sound`) on each record; here it is one field of
the stage, quantified over the stage's records, which states the same.
-/

namespace EvidenceContracts.Compose

open EvidenceContracts EvidenceContracts.Location

/-! ## Relational stages (§3.5) -/

/-- Every input has an allowed result, and every allowed result is within `e` of the model. -/
abbrev RBoundOn (rel : Nat → List Nat) (m : Nat → Nat) (X : Rng) (e : Nat) : Prop :=
  (∀ x ∈ X, rel x ≠ []) ∧ ∀ x ∈ X, ∀ y ∈ rel x, dist y (m x) ≤ e

def relComp (G F : Nat → List Nat) (x : Nat) : List Nat := (F x).flatMap G

/-- **rel_comp_sound.** A proven bound covers every allowed composite result. -/
theorem rel_comp_sound {F G : Nat → List Nat} {mf mg : Nat → Nat} {X Y S : Rng} {ef eg L x : Nat}
    (hF : RBoundOn F mf X ef) (hG : RBoundOn G mg Y eg) (hL : LipOn mg S L)
    (hx : x ∈ pull X mf ef (rinter Y S)) :
    ∀ z ∈ relComp G F x, dist z (mg (mf x)) ≤ eg + L * ef := by
  intro z hz
  obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.1 hz
  obtain ⟨hX, hb⟩ := pull_sound hx
  have hyx := hF.2 x hX y hy
  have hyY := mem_rinter.1 (hb y hyx)
  have hc := mem_rinter.1 (hb (mf x) (by unfold dist; omega))
  have h1 := hG.2 y hyY.1 z hzy
  have h2 := hL _ hyY.2 _ hc.2
  have h3 : L * dist y (mf x) ≤ L * ef := Nat.mul_le_mul_left _ hyx
  have h4 := dist_triangle z (mg y) (mg (mf x))
  omega

/-- A relational stage of a plan with its bound and coverage sets. -/
structure RSpec where
  m : Nat → Nat
  rel : Nat → List Nat
  e : Nat
  L : Nat
  Y : Rng
  S : Rng

/-- The allowed results of a plan, in application order. -/
def relExec : List RSpec → Nat → List Nat
  | [], x => [x]
  | t :: p, x => (t.rel x).flatMap (relExec p)

def rModel : List RSpec → Nat → Nat
  | [], x => x
  | t :: p, x => rModel p (t.m x)

/-- The accumulated bound, in application order: `B_k = e_k + L_k * B_{k-1}`. -/
def bAux : List RSpec → Nat → Nat
  | [], B => B
  | t :: p, B => bAux p (t.e + t.L * B)

def planBound (p : List RSpec) : Nat := bAux p 0

/-- The ball test at every stage, with the accumulated radius. -/
def Cover : List RSpec → Rng → (Nat → Nat) → Nat → Prop
  | [], _, _, _ => True
  | t :: p, X, M, B => (∀ x ∈ X, ∀ z, dist z (M x) ≤ B → z ∈ t.Y ∧ z ∈ t.S) ∧
      Cover p X (fun x => t.m (M x)) (t.e + t.L * B)

theorem rplan_aux : ∀ (p : List RSpec) (X : Rng) (M : Nat → Nat) (B : Nat),
    Cover p X M B → (∀ t ∈ p, RBoundOn t.rel t.m t.Y t.e ∧ LipOn t.m t.S t.L) →
    ∀ x ∈ X, ∀ y, dist y (M x) ≤ B → ∀ z ∈ relExec p y, dist z (rModel p (M x)) ≤ bAux p B
  | [], _, _, _, _, _, x, _, y, hy, z, hz => by
    simp only [relExec, List.mem_singleton] at hz
    subst hz
    exact hy
  | t :: p, X, M, B, ⟨hcov, hrest⟩, hst, x, hx, y, hy, z, hz => by
    obtain ⟨y', hy', hz'⟩ := List.mem_flatMap.1 hz
    have ⟨hb, hl⟩ := hst t (List.mem_cons_self ..)
    have hyc := hcov x hx y hy
    have hmc := hcov x hx (M x) (by unfold dist; omega)
    have h1 := hb.2 y hyc.1 y' hy'
    have h2 := hl _ hyc.2 _ hmc.2
    have h3 : t.L * dist y (M x) ≤ t.L * B := Nat.mul_le_mul_left _ hy
    have h4 := dist_triangle y' (t.m y) (t.m (M x))
    exact rplan_aux p X (fun x => t.m (M x)) (t.e + t.L * B) hrest
      (fun t' ht' => hst t' (List.mem_cons_of_mem _ ht')) x hx y' (by omega) z hz'

/-- **plan_rel_sound.** A plan of relational stages composes by `planBound`. -/
theorem plan_rel_sound {p : List RSpec} {X : Rng} (hc : Cover p X (fun x => x) 0)
    (hst : ∀ t ∈ p, RBoundOn t.rel t.m t.Y t.e ∧ LipOn t.m t.S t.L) :
    ∀ x ∈ X, ∀ z ∈ relExec p x, dist z (rModel p x) ≤ planBound p := fun x hx z hz =>
  rplan_aux p X (fun x => x) 0 hc hst x hx x (by unfold dist; omega) z hz

/-- A functional stage of a plan, with its bound and coverage sets. -/
structure CSpec where
  m : Nat → Nat
  impl : Nat → Nat
  e : Nat
  L : Nat
  Y : Rng
  S : Rng

def CSpec.toR (t : CSpec) : RSpec := ⟨t.m, fun x => [t.impl x], t.e, t.L, t.Y, t.S⟩

def cExec : List CSpec → Nat → Nat
  | [], x => x
  | t :: p, x => cExec p (t.impl x)

theorem relExec_toR : ∀ (p : List CSpec) (x : Nat), relExec (p.map CSpec.toR) x = [cExec p x]
  | [], _ => rfl
  | t :: p, x => by
    simp only [List.map_cons, relExec, CSpec.toR, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, cExec]
    exact relExec_toR p (t.impl x)

/-- **plan_comp_sound.** A plan of `n` stages composes by `planBound`, from per-stage `BoundOn`
and `LipOn` premises and the ball test at every stage. A plan of length 2 is `comp_sound`. -/
theorem plan_comp_sound {p : List CSpec} {X : Rng} (hc : Cover (p.map CSpec.toR) X (fun x => x) 0)
    (hst : ∀ t ∈ p, BoundOn t.impl t.m t.Y t.e ∧ LipOn t.m t.S t.L) :
    ∀ x ∈ X, dist (cExec p x) (rModel (p.map CSpec.toR) x) ≤ planBound (p.map CSpec.toR) :=
  fun x hx => by
  refine plan_rel_sound hc (fun t ht => ?_) x hx (cExec p x) (by rw [relExec_toR]; simp)
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  obtain ⟨hb, hl⟩ := hst t' ht'
  refine ⟨⟨fun _ _ => by simp [CSpec.toR], fun x hx y hy => ?_⟩, hl⟩
  simp only [CSpec.toR, List.mem_singleton] at hy
  subst hy
  exact hb x hx

/-! ## Plans of stages with proof records (amendment §2.1) -/

/-- A proof record of a stage at a location. -/
structure PRec' where
  value : Nat
  range : Rng
  cond : Cond

structure StageSpec where
  st : Stage
  m : Nat → Nat
  impl : Loc → Nat → Nat
  recs : Loc → List PRec'
  L : Nat
  S : Rng
  sound : ∀ l, ∀ r ∈ recs l, ∀ σ, r.cond σ = true →
    BoundOn (impl (σ.at st)) m r.range r.value
  lip : LipOn m S L

/-- The least element, or none. -/
def lminO : List Nat → Option Nat
  | [] => none
  | a :: l => some (match lminO l with
    | none => a
    | some b => min a b)

theorem lminO_mem : ∀ {l : List Nat} {b : Nat}, lminO l = some b → b ∈ l
  | a :: l, b, h => by
    simp only [lminO, Option.some.injEq] at h
    cases hl : lminO l with
    | none =>
      rw [hl] at h
      simp only at h
      subst h
      exact List.mem_cons_self ..
    | some c =>
      rw [hl] at h
      simp only at h
      rcases Nat.le_total a c with hac | hca
      · rw [Nat.min_eq_left hac] at h
        subst h
        exact List.mem_cons_self ..
      · rw [Nat.min_eq_right hca] at h
        subst h
        exact List.mem_cons_of_mem _ (lminO_mem hl)

/-- A record is usable at `σ` for `X`, with the exact intermediate `M` and radius `B`. -/
def usable (t : StageSpec) (σ : Assign) (X : Rng) (M : Nat → Nat) (B : Nat) (r : PRec') : Bool :=
  r.cond σ && X.all fun x => (ball (M x) B).all fun z => decide (z ∈ r.range) && decide (z ∈ t.S)

/-- One stage: the least `r.value + L * B` over usable records, or a refusal. The radius
function is `id` for the real rule; `MownLoc` passes `fun _ => 0`. -/
def stepB (rad : Nat → Nat) (t : StageSpec) (σ : Assign) (X : Rng) (M : Nat → Nat) (B : Nat) :
    Option Nat :=
  lminO (((t.recs (σ.at t.st)).filter (usable t σ X M (rad B))).map fun r => r.value + t.L * B)

def planIssueAux (rad : Nat → Nat) : List StageSpec → Assign → Rng → (Nat → Nat) → Nat →
    Option Nat
  | [], _, _, _, B => some B
  | t :: p, σ, X, M, B => match stepB rad t σ X M B with
    | none => none
    | some B' => planIssueAux rad p σ X (fun x => t.m (M x)) B'

/-- **The plan issuing rule.** -/
def planIssue (p : List StageSpec) (σ : Assign) (X : Rng) : Option Nat :=
  planIssueAux (fun B => B) p σ X (fun x => x) 0

def planExec : List StageSpec → Assign → Nat → Nat
  | [], _, x => x
  | t :: p, σ, x => planExec p σ (t.impl (σ.at t.st) x)

def planModel : List StageSpec → Nat → Nat
  | [], x => x
  | t :: p, x => planModel p (t.m x)

theorem planIssue_aux : ∀ (p : List StageSpec) (σ : Assign) (X : Rng) (M F : Nat → Nat)
    (B B' : Nat), planIssueAux (fun B => B) p σ X M B = some B' →
    (∀ x ∈ X, dist (F x) (M x) ≤ B) →
    ∀ x ∈ X, dist (planExec p σ (F x)) (planModel p (M x)) ≤ B'
  | [], _, _, _, _, B, B', h, hF, x, hx => by
    simp only [planIssueAux, Option.some.injEq] at h
    subst h
    exact hF x hx
  | t :: p, σ, X, M, F, B, B', h, hF, x, hx => by
    simp only [planIssueAux] at h
    split at h
    · cases h
    · rename_i Bk hk
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (lminO_mem hk)
      obtain ⟨hv, hu⟩ := List.mem_filter.1 hv
      simp only [usable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hu
      have hstep : ∀ x ∈ X, dist (t.impl (σ.at t.st) (F x)) (t.m (M x)) ≤ v.value + t.L * B := by
        intro x hx
        have hFx := hF x hx
        have hin := hu.2 x hx (F x) (mem_ball_iff_dist.2 hFx)
        have hmc := hu.2 x hx (M x) (self_mem_ball _ _)
        have h1 := t.sound _ v hv σ hu.1 (F x) hin.1
        have h2 := t.lip _ hin.2 _ hmc.2
        have h3 : t.L * dist (F x) (M x) ≤ t.L * B := Nat.mul_le_mul_left _ hFx
        have h4 := dist_triangle (t.impl (σ.at t.st) (F x)) (t.m (F x)) (t.m (M x))
        omega
      exact planIssue_aux p σ X (fun x => t.m (M x)) (fun x => t.impl (σ.at t.st) (F x)) _ B' h
        hstep x hx

/-- **planIssue_sound.** An issued plan claim bounds the plan at `σ` on every input of `X`. -/
theorem planIssue_sound {p : List StageSpec} {σ : Assign} {X : Rng} {B : Nat}
    (h : planIssue p σ X = some B) : ∀ x ∈ X, dist (planExec p σ x) (planModel p x) ≤ B :=
  planIssue_aux p σ X (fun x => x) (fun x => x) 0 B h (fun x _ => by unfold dist; omega)

/-- **stageScope_inter** ([proof], by definition): the intersection of cylinders is the set of
assignments that agree with each part's per-stage record. -/
theorem stageScope_inter (D : List (Stage × Loc)) (σ : Assign) :
    (D.all fun p => cyl p.1 p.2 σ) = true ↔ ∀ p ∈ D, σ.at p.1 = p.2 := by
  simp [cyl]

/-! ## LOCATION's plan as stage records (amendment §2.2) -/

/-- The decidable form of a stage's `sound` field. -/
def recsOkB (st : Stage) (m : Nat → Nat) (impl : Loc → Nat → Nat) (recs : Loc → List PRec') :
    Bool :=
  [Loc.gpu, Loc.cpu].all fun l => (recs l).all fun r => allAssign.all fun σ =>
    !r.cond σ || r.range.all fun x => decide (dist (impl (σ.at st) x) (m x) ≤ r.value)

theorem sound_of_recsOkB {st : Stage} {m : Nat → Nat} {impl : Loc → Nat → Nat}
    {recs : Loc → List PRec'} (h : recsOkB st m impl recs = true) :
    ∀ l, ∀ r ∈ recs l, ∀ σ, r.cond σ = true → BoundOn (impl (σ.at st)) m r.range r.value := by
  intro l r hr σ hc x hx
  simp only [recsOkB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  have hl : l ∈ [Loc.gpu, Loc.cpu] := by cases l <;> simp
  rcases h l hl r hr σ (mem_allAssign σ) with h1 | h1
  · rw [hc] at h1; cases h1
  · exact h1 x hx

def recS0 : Loc → List PRec'
  | .gpu => [⟨0, R, cyl .s0 .gpu⟩]
  | .cpu => [⟨0, R, cyl .s0 .cpu⟩]
def recS1 : Loc → List PRec'
  | .gpu => [⟨1, R, cyl .s1 .gpu⟩]
  | .cpu => [⟨0, R, cyl .s1 .cpu⟩]
def p44 : PRec' := ⟨4, List.range 45, cyl .s2 .cpu⟩
def p45 : PRec' := ⟨5, List.range 46, cyl .s2 .cpu⟩
def recS2 : Loc → List PRec'
  | .gpu => [⟨0, R, cyl .s2 .gpu⟩]
  | .cpu => [p44, p45]
/-- s2's whole record set is `{P44}` (re-review response). -/
def recS2r : Loc → List PRec'
  | .gpu => []
  | .cpu => [p44]

def idm (x : Nat) : Nat := x

/-- **plan_records_true** [exh]: the seven maxima 0, 0, 1, 0, 0, 4, 5, and the Lipschitz premises. -/
theorem plan_records_true :
    [lmax (R.map fun x => dist (f0 .gpu x) x), lmax (R.map fun x => dist (f0 .cpu x) x),
      lmax (R.map fun x => dist (f1 .gpu x) (m1 x)), lmax (R.map fun x => dist (f1 .cpu x) (m1 x)),
      lmax (R.map fun x => dist (f2 .gpu x) x),
      lmax ((List.range 45).map fun x => dist (f2 .cpu x) x),
      lmax ((List.range 46).map fun x => dist (f2 .cpu x) x)] = [0, 0, 1, 0, 0, 4, 5] ∧
    recsOkB .s0 idm f0 recS0 = true ∧ recsOkB .s1 m1 f1 recS1 = true ∧
    recsOkB .s2 idm f2 recS2 = true ∧ recsOkB .s2 idm f2 recS2r = true ∧
    LipOn idm R 1 ∧ LipOn m1 R 1 := by decide +kernel

def st0 : StageSpec :=
  ⟨.s0, idm, f0, recS0, 1, R, sound_of_recsOkB plan_records_true.2.1, plan_records_true.2.2.2.2.2.1⟩
def st1 : StageSpec :=
  ⟨.s1, m1, f1, recS1, 1, R, sound_of_recsOkB plan_records_true.2.2.1,
    plan_records_true.2.2.2.2.2.2⟩
def st2 : StageSpec :=
  ⟨.s2, idm, f2, recS2, 1, R, sound_of_recsOkB plan_records_true.2.2.2.1,
    plan_records_true.2.2.2.2.2.1⟩
def st2r : StageSpec :=
  ⟨.s2, idm, f2, recS2r, 1, R, sound_of_recsOkB plan_records_true.2.2.2.2.1,
    plan_records_true.2.2.2.2.2.1⟩

def locPlan : List StageSpec := [st0, st1, st2]
def cell5Plan : List StageSpec := [st0, st1, st2r]

theorem planExec_locPlan (σ : Assign) (x : Nat) : planExec locPlan σ x = exec σ x := rfl

/-- **plan_bound_table** [exh]: over `allAssign`, the issued bounds 1, 6, 0, 4 for (s1, s2) =
(G, G), (G, C), (C, G), (C, C), at every s0. -/
theorem plan_bound_table : allAssign.map (fun σ => planIssue locPlan σ R) =
    [some 1, some 6, some 0, some 4, some 1, some 6, some 0, some 4] := by decide +kernel

/-! ## The relational form of LOCATION's plan -/

/-- s1 at gpu allows both roundings; at cpu, the floor. -/
def rel1 : Loc → Nat → List Nat
  | .gpu, x => [7 * x / 10, (7 * x + 9) / 10]
  | .cpu, x => [7 * x / 10]

def allowed (σ : Assign) (x : Nat) : List Nat := (rel1 σ.s1 (f0 σ.s0 x)).map (f2 σ.s2)

def allowedMax (σ : Assign) : Nat :=
  lmax (R.map fun x => lmax ((allowed σ x).map fun z => dist z (model x)))

/-- **plan_allowed_table** [exh]: the allowed maximum is 1, 4, 0, 4 in `allAssign`'s order, that
is 1, 0, 4, 4 for (s1, s2) = (G, G), (C, G), (G, C), (C, C). -/
theorem plan_allowed_table : allAssign.map allowedMax = [1, 4, 0, 4, 1, 4, 0, 4] := by
  decide +kernel

/-- **plan_loose_GC** [exh]: the issued bound equals the allowed maximum except where s1 = gpu and
s2 = cpu, where it is 6 against 4. -/
theorem plan_loose_GC :
    allAssign.map (fun σ => planIssue locPlan σ R == some (allowedMax σ)) =
      [true, false, true, true, true, false, true, true] ∧
    planIssue locPlan GGC R = some 6 ∧ allowedMax GGC = 4 := by decide +kernel

/-- **range_depends_upstream** [exh]: s1's image over `R` is `[0, 45]` at gpu and `[0, 44]` at
cpu. -/
theorem range_depends_upstream :
    (List.range 64).filter (fun y => decide (y ∈ R.map (f1 .gpu))) = List.range 46 ∧
    (List.range 64).filter (fun y => decide (y ∈ R.map (f1 .cpu))) = List.range 45 := by
  decide +kernel

/-- **cell5_issue_table** [exh]: with s2's record set `{P44}`, issued 4 at `GCC` and `CCC`,
refused elsewhere. -/
theorem cell5_issue_table : allAssign.map (fun σ => planIssue cell5Plan σ R) =
    [none, none, none, some 4, none, none, none, some 4] := by decide +kernel

/-! ## CHOICE -/

def cF (x : Nat) : List Nat := [x / 2, (x + 1) / 2]
def cG (y : Nat) : List Nat := [3 * y, 3 * y + 1]

/-- The worst allowed composite error over `X`. -/
def worstRel (G F : Nat → List Nat) (m : Nat → Nat) (X : Rng) : Nat :=
  lmax (X.map fun x => lmax ((relComp G F x).map fun z => dist z (m x)))

/-- **truth5_CHOICE** [exh]: both relational records are true. -/
theorem truth5_CHOICE : RBoundOn cF cmf R16 1 ∧ RBoundOn cG cmg r09 1 := by decide +kernel

/-- **choice_fixture** [exh]: the worst allowed composite error is 4; the two recorded composite
runs reach 3 (a lower bound); the composed proven bound `1 + 3·1 = 4` is attained, over the whole
of `[0, 15]`. -/
theorem choice_fixture : worstRel cG cF cM R16 = 4 ∧
    lmax (R16.map fun x => max (dist (3 * (x / 2)) (cM x)) (dist (3 * ((x + 1) / 2)) (cM x))) = 3 ∧
    1 + 3 * 1 = 4 ∧ pull R16 cmf 1 (rinter r09 r09) = R16 := by decide +kernel

/-- The real relational bound of a stage: the largest error over every allowed result. -/
def relBound (rel : Nat → List Nat) (m : Nat → Nat) (X : Rng) : Nat :=
  lmax (X.map fun x => lmax ((rel x).map fun y => dist y (m x)))

def lminZ (l : List Nat) : Nat := (lminO l).getD 0

/-- `MrelSome`: a stage's bound holds for some allowed result. -/
def someBound (rel : Nat → List Nat) (m : Nat → Nat) (X : Rng) : Nat :=
  lmax (X.map fun x => lminZ ((rel x).map fun y => dist y (m x)))

theorem kill_MrelSome : relBound cG cmg r09 + 3 * relBound cF cmf R16 = 4 ∧
    someBound cG cmg r09 + 3 * someBound cF cmf R16 = 0 ∧ worstRel cG cF cM R16 = 4 := by
  decide +kernel

/-- `MrelPick`: one pick per stage, (ceil, 3y). -/
theorem kill_MrelPick :
    lmax (r09.map fun y => dist (3 * y) (cmg y)) +
      3 * lmax (R16.map fun x => dist ((x + 1) / 2) (cmf x)) = 3 ∧
    worstRel cG cF cM R16 = 4 := by decide +kernel

/-! ## OWNLOC and `MownLoc` (amendment §4) -/

def f2v : Loc → Nat → Nat
  | .gpu, y => y
  | .cpu, y => if y = 45 then 0 else min y 40

def p44v : PRec' := ⟨4, List.range 45, cyl .s2 .cpu⟩
def recS2v : Loc → List PRec'
  | .gpu => [⟨0, R, cyl .s2 .gpu⟩]
  | .cpu => [p44v]

theorem own_records_true : recsOkB .s2 idm f2v recS2v = true := by decide +kernel

def st2v : StageSpec :=
  ⟨.s2, idm, f2v, recS2v, 1, R, sound_of_recsOkB own_records_true, plan_records_true.2.2.2.2.2.1⟩
def ownPlan : List StageSpec := [st0, st1, st2v]

/-- **truth5_OWNLOC** [eval]: at `GGC` the error is 44 at x = 63; at `GCC` and `CCC` the maximum
is 4. -/
theorem truth5_OWNLOC : dist (planExec ownPlan GGC 63) (model 63) = 44 ∧
    lmax (R.map fun x => dist (planExec ownPlan GCC x) (model x)) = 4 ∧
    lmax (R.map fun x => dist (planExec ownPlan CCC x) (model x)) = 4 := by decide +kernel

/-- `MownLoc`: s2's range checked against the exact image, whatever s1's location. -/
def MownLoc (p : List StageSpec) (σ : Assign) (X : Rng) : Option Nat :=
  planIssueAux (fun _ => 0) p σ X (fun x => x) 0

/-- **kill_MownLoc.** On OWNLOC the mutant issues 5 at `GGC`, false (error 44); the real rule
refuses. On the unmodified plan (s2's record set `{P44}`) the mutant issues 5 at `GGC`, which is
true (`maxErr GGC = 4`), while the premise instance at y = 45, which s1 at gpu reaches, is false
(error 5 > 4): the right answer for the wrong reason. -/
theorem kill_MownLoc : planIssue ownPlan GGC R = none ∧ MownLoc ownPlan GGC R = some 5 ∧
    5 < dist (planExec ownPlan GGC 63) (model 63) ∧
    MownLoc cell5Plan GGC R = some 5 ∧ planIssue cell5Plan GGC R = none ∧ maxErr GGC ≤ 5 ∧
    f1 .gpu 63 = 45 ∧ p44.value < dist (f2 .cpu 45) 45 := by decide +kernel

/-! ## Vacuity -/

/-- **inst_plan** [eval]: at `GGC` all three stages are used, with per-stage values 0, 1, 5 and
`L = 1`; the plan issues 6, and `maxErr GGC = 4 ≤ 6`. -/
theorem inst_plan : planIssue [st0] GGC R = some 0 ∧ planIssue [st0, st1] GGC R = some 1 ∧
    planIssue locPlan GGC R = some 6 ∧ 6 = p45.value + 1 * 1 ∧ maxErr GGC = 4 := by
  decide +kernel

/-- **inst_transport** [eval]: in GREF-IN, the image `[4, 8]` is disjoint from `[10, 15]`. -/
theorem inst_transport :
    (List.range 64).filter (fun y => decide (y ∈ img cmf 1 qGin.range)) = [4, 5, 6, 7, 8] ∧
    (img cmf 1 qGin.range).all (fun y => decide (y ∉ qGin.range)) = true := by decide +kernel

/-- **inst_scope** [exh]: in SCOPECOND the intersection has 2 of the 8 assignments, and each
part's set has 4. -/
theorem inst_scope : (allAssign.filter (dCond pfC pgC)).length = 2 ∧
    (allAssign.filter pfC.cond).length = 4 ∧ (allAssign.filter pgC.cond).length = 4 := by
  decide +kernel

end EvidenceContracts.Compose
