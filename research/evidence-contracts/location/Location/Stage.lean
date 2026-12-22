import EvidenceContracts.Core

/-!
# Stages, locations and location records (Q1)

Pre-registration: `PREREG-LOCATION.md` §3.1–§3.2, as amended by `PREREG-LOCATION-AMEND.md` §1 and
§9. A plan has three stages, each run at one of two locations. `exec σ` is the plan's research
semantics under the assignment `σ`: the composition of the three stage functions of §3.2, toy
functions on `Nat` (their link to lowered code is a hypothesis, §1.3). The range is `R = [0, 63]`
and the model is `model x = 7x/10`.

A measured record (`MRec`) carries a summary of where its run ran (what today's records state, an
environment name) and, optionally, the per-stage assignment. A proof (`PRec`) carries an explicit
scope. A request (`Req`) is a run with what its side knows of the run's stages, and a bound.

The registration writes the scope of a proof of one assignment `at σ`; `at` is a Lean keyword, so
the constructor is `Scope.only σ`.
-/

namespace EvidenceContracts.Location

open EvidenceContracts

/-! ## Locations, stages, assignments, runs -/

inductive Loc where
  | gpu
  | cpu
  deriving DecidableEq, Repr

inductive Stage where
  | s0
  | s1
  | s2
  deriving DecidableEq, Repr

/-- Where each stage ran. -/
structure Assign where
  s0 : Loc
  s1 : Loc
  s2 : Loc
  deriving DecidableEq, Repr

def Assign.at (σ : Assign) : Stage → Loc
  | .s0 => σ.s0
  | .s1 => σ.s1
  | .s2 => σ.s2

/-- The constant assignment. -/
def Assign.const (l : Loc) : Assign := ⟨l, l, l⟩

abbrev GGG : Assign := ⟨.gpu, .gpu, .gpu⟩
abbrev GGC : Assign := ⟨.gpu, .gpu, .cpu⟩
abbrev GCG : Assign := ⟨.gpu, .cpu, .gpu⟩
abbrev GCC : Assign := ⟨.gpu, .cpu, .cpu⟩
abbrev CGG : Assign := ⟨.cpu, .gpu, .gpu⟩
abbrev CGC : Assign := ⟨.cpu, .gpu, .cpu⟩
abbrev CCG : Assign := ⟨.cpu, .cpu, .gpu⟩
abbrev CCC : Assign := ⟨.cpu, .cpu, .cpu⟩

/-- The 8 assignments. -/
def allAssign : List Assign := [GGG, GGC, GCG, GCC, CGG, CGC, CCG, CCC]

theorem mem_allAssign (σ : Assign) : σ ∈ allAssign := by
  obtain ⟨a, b, c⟩ := σ
  cases a <;> cases b <;> cases c <;> decide

def allStages : List Stage := [.s0, .s1, .s2]

/-- A run: the location requested, and the assignment that actually ran. -/
structure Run where
  requested : Loc
  actual : Assign
  deriving DecidableEq, Repr

/-- A silent fallback: the actual assignment is not the constant one requested. -/
def Run.silent (ρ : Run) : Bool := ρ.actual != Assign.const ρ.requested

/-! ## The fixture semantics (§3.2, registered before the build, not retuned) -/

def R : List Nat := List.range 64

def model (x : Nat) : Nat := 7 * x / 10

def f0 : Loc → Nat → Nat
  | .gpu, x => min x 100
  | .cpu, x => min x 120

def f1 : Loc → Nat → Nat
  | .gpu, x => (7 * x + 9) / 10
  | .cpu, x => 7 * x / 10

def f2 : Loc → Nat → Nat
  | .gpu, y => y
  | .cpu, y => min y 40

/-- The plan's research semantics under an assignment. -/
def exec (σ : Assign) (x : Nat) : Nat := f2 σ.s2 (f1 σ.s1 (f0 σ.s0 x))

def dist (a b : Nat) : Nat := (a - b) + (b - a)

theorem dist_comm (a b : Nat) : dist a b = dist b a := by
  unfold dist; omega

theorem dist_triangle (a b c : Nat) : dist a c ≤ dist a b + dist b c := by
  unfold dist; omega

theorem dist_zero_iff {a b : Nat} : dist a b = 0 ↔ a = b := by
  unfold dist; omega

def lmax : List Nat → Nat
  | [] => 0
  | a :: l => max a (lmax l)

theorem le_lmax : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ lmax l
  | b :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_lmax h) (Nat.le_max_right _ _)

theorem lmax_le : ∀ {l : List Nat} {k : Nat}, (∀ a ∈ l, a ≤ k) → lmax l ≤ k
  | [], _, _ => Nat.zero_le _
  | b :: l, k, h => Nat.max_le.2 ⟨h b (List.mem_cons_self ..),
      lmax_le fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

/-- The largest distance between `f` and `g` over `R`. -/
def maxErrOf (f g : Nat → Nat) : Nat := lmax (R.map fun x => dist (f x) (g x))

theorem dist_le_maxErrOf {f g : Nat → Nat} {x : Nat} (hx : x ∈ R) :
    dist (f x) (g x) ≤ maxErrOf f g :=
  le_lmax (List.mem_map.2 ⟨x, hx, rfl⟩)

theorem maxErrOf_le {f g : Nat → Nat} {k : Nat} (h : ∀ x ∈ R, dist (f x) (g x) ≤ k) :
    maxErrOf f g ≤ k :=
  lmax_le fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact h x hx

theorem maxErrOf_congr {f f' g : Nat → Nat} (h : ∀ x ∈ R, f x = f' x) :
    maxErrOf f g = maxErrOf f' g := by
  unfold maxErrOf
  rw [List.map_congr_left fun x hx => by rw [h x hx]]

def err (σ : Assign) (x : Nat) : Nat := dist (exec σ x) (model x)

/-- The largest error of the plan under `σ` over `R`. -/
def maxErr (σ : Assign) : Nat := maxErrOf (exec σ) model

theorem err_le_maxErr {σ : Assign} {x : Nat} (hx : x ∈ R) : err σ x ≤ maxErr σ :=
  dist_le_maxErrOf hx

/-! ## Records, proofs, requests (amendment §1) -/

/-- A measured record: the run's kind, the summary of where it ran (an environment name, as
today), the per-stage assignment if it was kept, and the value. -/
structure MRec where
  kind : Kind
  summary : Loc
  stages : Option Assign
  value : Nat
  deriving DecidableEq, Repr

/-- `r` is a true record of the run `ρ`, given the summary function `sum`. -/
abbrev MRec.TrueOf (sum : Run → Loc) (ρ : Run) (r : MRec) : Prop :=
  r.summary = sum ρ ∧ (r.stages = none ∨ r.stages = some ρ.actual) ∧
    (r.kind = .exhaustiveRun ∧ r.value = maxErr ρ.actual ∨
      r.kind = .sampledRun ∧ r.value ≤ maxErr ρ.actual)

/-- The scope of a proof: every assignment, or one. -/
inductive Scope where
  | all
  | only (σ : Assign)
  deriving DecidableEq, Repr

def Scope.Holds : Scope → Nat → Prop
  | .all, acc => ∀ σ, maxErr σ ≤ acc
  | .only σ, acc => maxErr σ ≤ acc

/-- A proof: its scope is explicit, and its soundness is a field (as `Evid.sound`). -/
structure PRec where
  scope : Scope
  summary : Loc
  acc : Nat
  sound : scope.Holds acc

/-- A request: the run it is about, what its side knows of the run's stages, and a bound. -/
structure Req where
  run : Run
  stages : Option Assign
  bound : Nat
  deriving DecidableEq, Repr

/-- The request's side records nothing false: no stages, or the run's. -/
abbrev Req.WF (q : Req) : Prop := q.stages = none ∨ q.stages = some q.run.actual

/-- What the request asks, decided by `exec`. -/
abbrev Req.True (q : Req) : Prop := maxErr q.run.actual ≤ q.bound


/-- A piece of evidence: a measured record or a proof. -/
inductive Ev where
  | meas (r : MRec)
  | prf (p : PRec)

/-- A measured record is true of some run; a proof is sound by its field. -/
def Ev.True (sum : Run → Loc) : Ev → Prop
  | .meas r => ∃ ρ, r.TrueOf sum ρ
  | .prf _ => _root_.True

/-! ## Dependency sets and transfers -/

def agree (D : List Stage) (σ σ' : Assign) : Bool := D.all fun s => σ.at s == σ'.at s

theorem agree_refl (D : List Stage) (σ : Assign) : agree D σ σ = true := by
  simp [agree]

theorem agree_all (σ σ' : Assign) : agree allStages σ σ' = decide (σ = σ') := by
  obtain ⟨a, b, c⟩ := σ
  obtain ⟨a', b', c'⟩ := σ'
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

/-- On `R`, the plan depends only on the stages `D`: pointwise. -/
def DependsOnly (D : List Stage) : Prop :=
  ∀ σ σ', agree D σ σ' = true → ∀ x ∈ R, exec σ x = exec σ' x

/-- A dependency set with its proof. -/
structure Dep where
  D : List Stage
  ok : DependsOnly D

/-- A transfer from `src` to `dst` with its proved bound. -/
structure Tr where
  src : Assign
  dst : Assign
  δ : Nat
  ok : ∀ x ∈ R, dist (exec src x) (exec dst x) ≤ δ

/-- The declared part of a transfer, without its proof. -/
def Tr.raw (t : Tr) : Assign × Assign × Nat := (t.src, t.dst, t.δ)

/-- **dep_maxErr.** A proved dependency gives equal largest errors. -/
theorem dep_maxErr {D : List Stage} (hD : DependsOnly D) {σ σ' : Assign}
    (h : agree D σ σ' = true) : maxErr σ = maxErr σ' :=
  maxErrOf_congr (hD σ σ' h)

theorem transfer_maxErr (t : Tr) : maxErr t.dst ≤ maxErr t.src + t.δ :=
  maxErrOf_le fun x hx => by
    have h1 := dist_triangle (exec t.dst x) (exec t.src x) (model x)
    have h2 := t.ok x hx
    rw [dist_comm] at h2
    have h3 := err_le_maxErr (σ := t.src) hx
    unfold err at h3
    omega

/-- The decidable form of `DependsOnly`, over the 8 assignments. -/
def dependsB (D : List Stage) : Bool :=
  allAssign.all fun σ => allAssign.all fun σ' => !agree D σ σ' || R.all fun x => exec σ x == exec σ' x

theorem dependsOnly_iff (D : List Stage) : DependsOnly D ↔ dependsB D = true := by
  unfold DependsOnly dependsB
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h σ _ σ' _
    cases hag : agree D σ σ'
    · exact .inl rfl
    · exact .inr (h σ σ' hag)
  · intro h σ σ' hag x hx
    rcases h σ (mem_allAssign σ) σ' (mem_allAssign σ') with h1 | h1
    · rw [hag] at h1; cases h1
    · exact h1 x hx

/-! ## Location names (the encoding of §3.4 (a)) -/

def Loc.name : Loc → String
  | .gpu => "gpu"
  | .cpu => "cpu"

/-- A per-stage location record, encoded as contract environment names. -/
def locNames (σ : Assign) : List String :=
  ["loc:s0=" ++ σ.s0.name, "loc:s1=" ++ σ.s1.name, "loc:s2=" ++ σ.s2.name]

/-! ## Q1 fixture facts -/

/-- **maxErr_table** [exh]: 0 when `(s1, s2) = (C, G)`, 1 when `(G, G)`, 4 when `s2 = C`. -/
theorem maxErr_table : allAssign.map maxErr = [1, 4, 0, 4, 1, 4, 0, 4] := by decide +kernel

/-- **dep_fixture** [exh]: the plan depends only on `[s1, s2]` over `R`, and on neither alone. -/
theorem dep_fixture : DependsOnly [.s1, .s2] ∧ ¬ DependsOnly [.s1] ∧ ¬ DependsOnly [.s2] := by
  rw [dependsOnly_iff, dependsOnly_iff, dependsOnly_iff]
  decide +kernel

/-- **transfer_fixture** [exh]: from `GCG` to `GGG` the transfer holds with δ = 1, not with 0. -/
theorem transfer_fixture : (∀ x ∈ R, dist (exec GCG x) (exec GGG x) ≤ 1) ∧
    ¬ (∀ x ∈ R, dist (exec GCG x) (exec GGG x) ≤ 0) := by
  decide +kernel

/-- **proofAll_fixture** [exh]: the bound 4 holds at every assignment. -/
theorem proofAll_fixture : ∀ σ, maxErr σ ≤ 4 := by
  intro σ
  have h : maxErr σ ∈ allAssign.map maxErr := List.mem_map.2 ⟨σ, mem_allAssign σ, rfl⟩
  rw [maxErr_table] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- The dependency set of the fixtures, `D₀ = [s1, s2]`, with its proof. -/
def dep0 : Dep := ⟨[.s1, .s2], dep_fixture.1⟩

/-- The transfer of the fixtures, `GCG → GGG` with δ = 1, with its proof. -/
def tr0 : Tr := ⟨GCG, GGG, 1, transfer_fixture.1⟩

/-- The summary of the fixtures: the location requested (the shape of finding 1). -/
def sumReq : Run → Loc := Run.requested

end EvidenceContracts.Location
