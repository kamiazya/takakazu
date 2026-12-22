import RealizationEvidence.Fixtures

/-!
# The smaller options

* **S0** is the product's `Selection.Candidate`, used as it is (no declaration here).
* **S1** is a proof-free plan, `CPlan`, over a `CandidateRealization`: a research COPY of
  `Plan.code?`, `Plan.claimRequirement`, `Plan.requirements`, `Plan.check`, `Plan.toWgsl?`/
  `toRust?` and of the proofs `check_ok_iff`, `code?_checked`, `toRust?_checked`, because each of
  those is indexed by `Realization`. The judgement is still `Assurance.check`. The accuracy theorem
  of generated code takes the candidate's statement as a hypothesis.
* **S2** gives each error value its source: three metrics, and `Valued`, whose candidate values
  are computed — a proven bound only from a `Realization`.
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Examples

/-! ## S1 -/

section S1

variable {α : Type} {m : α → Nat} {need : Need Site α}

/-- `Lowering`, for a candidate. -/
structure CLowering {I : Interface α} (conv : Convention I)
    (c : CandidateRealization Site m I) where
  model : Frontend.Model
  arity : ∀ x, (conv.args x).length = model.params.length
  agrees : ∀ x, conv.read (model.denote (conv.args x)) = c.impl x

/-- `Plan`, for a candidate: no proof. -/
structure CPlan (m : α → Nat) (need : Need Site α) where
  chosen : CandidateRealization Site m need.interface
  fit : CFit need chosen

variable {conv : Convention need.interface}

def CPlan.code? (p : CPlan m need) (l : CLowering conv p.chosen) (name : String) :
    Except Refusal Code :=
  if Target.validName name then
    match l.model.toChecked with
    | .ok program =>
      match p.chosen.site with
      | .rust =>
        match program.toRust? name with
        | .ok f => .ok (.rust f)
        | .error msg => .error (.notLowerable msg)
      | .wgsl =>
        match program.toWgsl? name with
        | .ok f => .ok (.wgsl f)
        | .error msg => .error (.notLowerable msg)
    | .error msg => .error (.notLowerable msg)
  else .error (.invalidName name)

def CPlan.claimRequirement (req : Request) (p : CPlan m need) (l : CLowering conv p.chosen)
    (b : Bounds need conv) (code : Code) : Assurance.Requirement where
  claim := p.chosen.claim
  required := req.evidence.toStatus
  subject := some (subject p.chosen.site code.print)
  domain := some ⟨l.model.params.zip b.intervals⟩

def CPlan.requirements (req : Request) (p : CPlan m need) (l : CLowering conv p.chosen)
    (b : Bounds need conv) (code : Code) : Assurance.Profile :=
  p.claimRequirement req l b code :: req.further.map (·.requirement)

def CPlan.check (req : Request) (claims : List Assurance.Claim) (available : List Site)
    (p : CPlan m need) (l : CLowering conv p.chosen) (b : Bounds need conv) (name : String) :
    Except (List Refusal) Code :=
  let site := if available.contains p.chosen.site then [] else [.siteUnavailable p.chosen.site]
  match p.code? l name with
  | .error r => .error (site ++ [r])
  | .ok code =>
    let assurance :=
      match Assurance.check claims (p.requirements req l b code) with
      | .met => []
      | .unmet failing => failing.map .unmetAssurance
    match site ++ assurance with
    | [] => .ok code
    | refusals => .error refusals

theorem CPlan.check_ok_iff {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {p : CPlan m need} {l : CLowering conv p.chosen}
    {b : Bounds need conv} {name : String} {code : Code} :
    CPlan.check req claims available p l b name = .ok code ↔
      p.code? l name = .ok code ∧ p.chosen.site ∈ available ∧
        Assurance.check claims (p.requirements req l b code) = .met := by
  unfold CPlan.check
  cases hcode : p.code? l name with
  | error r => simp
  | ok c =>
    by_cases hs : p.chosen.site ∈ available
    · cases hc : Assurance.check claims (p.requirements req l b c) with
      | met =>
        simp only [List.contains_eq_mem, hs, decide_true, ↓reduceIte, hc, List.nil_append,
          Except.ok.injEq, true_and]
        exact ⟨fun h => ⟨h, h ▸ hc⟩, fun h => h.1⟩
      | unmet f =>
        have hne := (Assurance.check_unmet_iff.1 hc).2
        cases f with
        | nil => exact absurd rfl hne
        | cons r rs =>
          simp only [List.contains_eq_mem, hs, decide_true, ↓reduceIte, hc, List.nil_append,
            List.map_cons, true_and, reduceCtorEq, false_iff, not_and]
          intro h hmet
          cases h
          rw [hc] at hmet
          cases hmet
    · simp [hs]

theorem CPlan.code?_checked {p : CPlan m need} {l : CLowering conv p.chosen} {name : String}
    {code : Code} (h : p.code? l name = .ok code) :
    ∃ program, l.model.toChecked = .ok program ∧
      match code with
      | .rust f => program.toRust? name = .ok f
      | .wgsl f => program.toWgsl? name = .ok f := by
  unfold CPlan.code? at h
  split at h
  · split at h
    · next program hc =>
      refine ⟨program, hc, ?_⟩
      split at h
      · split at h
        · next f hf => cases h; exact hf
        · cases h
      · split at h
        · next f hf => cases h; exact hf
        · cases h
    · cases h
  · cases h

def CPlan.toWgsl? (req : Request) (claims : List Assurance.Claim) (available : List Site)
    (p : CPlan m need) (l : CLowering conv p.chosen) (b : Bounds need conv) (name : String) :
    Except (List Refusal) Wgsl.U32FnDef :=
  match CPlan.check req claims available p l b name with
  | .error refusals => .error refusals
  | .ok (.wgsl f) => .ok f
  | .ok (.rust _) => .error [.siteMismatch .rust .wgsl]

theorem CPlan.toWgsl?_checked {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {p : CPlan m need} {l : CLowering conv p.chosen}
    {b : Bounds need conv} {name : String} {f : Wgsl.U32FnDef}
    (h : CPlan.toWgsl? req claims available p l b name = .ok f) :
    CPlan.check req claims available p l b name = .ok (.wgsl f) := by
  unfold CPlan.toWgsl? at h
  split at h
  · cases h
  · next heq => cases h; exact heq
  · cases h

/-- What a passing check gives at any level: the requirement on the candidate's own claim is
satisfied (the claim about the generated code, over the bounds, at the level asked). -/
theorem CPlan.check_claim {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {p : CPlan m need} {l : CLowering conv p.chosen}
    {b : Bounds need conv} {name : String} {code : Code}
    (h : CPlan.check req claims available p l b name = .ok code) :
    (p.claimRequirement req l b code).Satisfied claims :=
  Assurance.check_met_iff.1 (CPlan.check_ok_iff.1 h).2.2 _ (List.mem_cons_self ..)

/-- **Generated WGSL meets the need, given the statement.** Without the hypothesis `hp` there
is no accuracy theorem: a tested check gives `check_claim` only. -/
theorem CPlan.toWgsl?_meets_of_statement {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {p : CPlan m need} {l : CLowering conv p.chosen}
    {b : Bounds need conv} {name : String} {f : Wgsl.U32FnDef}
    (h : CPlan.toWgsl? req claims available p l b name = .ok f) (hp : p.chosen.Statement)
    (x : need.interface.ρ) (hx : need.space (need.interface.readIn x)) :
    ∃ w, f.eval (conv.args x) = some w ∧
      need.accuracy.Holds (m (need.interface.readIn x)) (need.interface.readOut (conv.read w)) := by
  obtain ⟨program, hc, hf⟩ := CPlan.code?_checked (CPlan.check_ok_iff.1 (CPlan.toWgsl?_checked h)).1
  refine ⟨_, Frontend.Model.toWgsl_eval name hc hf (conv.args x) (l.arity x), ?_⟩
  rw [l.agrees x]
  exact (show Fit need (p.chosen.withProof hp) from ⟨p.fit.covers, p.fit.accuracy, p.fit.site⟩).meets x hx

end S1

/-- S1 on the E3 tier T2: `fixedImpl`, tested only, reaches WGSL code. -/
def cplanT2 : CPlan scale needT2 where
  chosen := fixedWideB
  fit := { covers := fun _ h => h.2, accuracy := rfl, site := rfl }

def clowerT2 : CLowering wordConvention cplanT2.chosen where
  model := fixedModel
  arity := fun _ => rfl
  agrees := fixedModel.denote_eq

def askTested : Request := { evidence := .tested, further := [] }

/-! ## S2 -/

def maxErrorProven' : Quality.Metric := { name := "maxErrorProven", lowerIsBetter := true }
def maxErrorObserved : Quality.Metric := { name := "maxErrorObserved", lowerIsBetter := true }
def maxErrorEstimated : Quality.Metric := { name := "maxErrorEstimated", lowerIsBetter := true }

def errorBound : Accuracy → Nat
  | .exact => 0
  | .within t => t

/-- A candidate whose error values carry their source. -/
structure Valued where
  name : String
  subject : String
  /-- The implementation the values are about. -/
  impl : BitVec 32 → BitVec 32
  /-- Proven bounds: only from a realization of `impl` (post-hoc, D13: the realizations were
  not bound to the implementation, so another realization's bound could be listed). -/
  proven : List {r : Realization Site scale wordInterface // r.impl = impl}
  /-- Observed maxima, each with the requirement (at `tested`) on the claim that records it. -/
  observed : List (Nat × Assurance.Requirement)
  /-- Estimates: nothing can be asked of them. -/
  estimated : List Nat
  claims : List Assurance.Claim

def Valued.toCandidate (v : Valued) : Selection.Candidate :=
  { name := v.name, subject := v.subject,
    values := v.proven.map (fun r => (maxErrorProven', errorBound r.1.accuracy)) ++
      v.observed.map (fun o => (maxErrorObserved, o.1)) ++
      v.estimated.map (fun e => (maxErrorEstimated, e)),
    claims := v.claims }

/-- The profile a selection over valued candidates must use: the observed values' claims. -/
def Valued.profile (v : Valued) : Assurance.Profile := v.observed.map (·.2)

/-- **S2 enforcement (M12 at the wrapper).** Every proven value of a valued candidate is the
bound of a realization of the candidate's implementation, so the implementation meets that
bound on the realization's domain. -/
theorem Valued.proven_sound (v : Valued) {p : Quality.Metric × Nat}
    (hp : p ∈ v.toCandidate.values) (hm : p.1 = maxErrorProven') :
    ∃ r : Realization Site scale wordInterface, r.impl = v.impl ∧
      p.2 = errorBound r.accuracy ∧
      Realizes scale wordInterface.readIn wordInterface.readOut r.domain r.accuracy v.impl := by
  simp only [Valued.toCandidate, List.mem_append, List.mem_map] at hp
  rcases hp with (⟨r, _, rfl⟩ | ⟨o, _, rfl⟩) | ⟨e, _, rfl⟩
  · obtain ⟨r, hr⟩ := r
    exact ⟨r, hr, rfl, hr ▸ r.realizes⟩
  · exact absurd hm (show maxErrorObserved ≠ maxErrorProven' by decide)
  · exact absurd hm (show maxErrorEstimated ≠ maxErrorProven' by decide)

end RealizationEvidence
