import Evidentc.Claim

/-!
# (d) Evidence from different execution environments

An environment-level claim says which environment it is about: every conforming
implementation (`Env.every`, from a specification and an assumed semantics claim), or one
platform (`Env.on`: a driver and its version). A requirement lists the environments it needs,
and is met only when each one is covered by a claim with its id and at least its status. A claim
about every conforming implementation covers each platform (instantiation); a claim about one
platform covers that platform only. An empty list is unmet (fail closed), so a requirement
cannot be met vacuously.

* `not_covered_other`: a claim about platform `P` does not cover `P' ≠ P`, nor every
  conforming implementation;
* `not_satisfied_of_uncovered`: a requirement is unmet when one listed environment is covered by
  no claim with its id; in particular (`not_satisfied_every_of_platforms`) no set of
  single-platform claims meets a requirement for every conforming implementation;
* `satisfied_iff_each`: a requirement over several environments is met exactly when it is met
  for each one alone;
* `composeOn_none`: composing two claims about different environments is refused.
-/

namespace ClaimLevels.Platform

open Evident.Verification.Assurance (Claim Status derive)

/-- A platform: a driver and its version. -/
structure Platform where
  driver : String
  version : String
  deriving DecidableEq, Repr

/-- The environment a claim is about. -/
inductive Env where
  | every
  | on (p : Platform)
  deriving DecidableEq, Repr

/-- A claim about environment `e` covers the required environment `e'`. -/
def Env.Covers : Env → Env → Prop
  | .every, _ => True
  | .on p, .on q => p = q
  | .on _, .every => False

instance : (e e' : Env) → Decidable (Env.Covers e e')
  | .every, _ => isTrue trivial
  | .on p, .on q => inferInstanceAs (Decidable (p = q))
  | .on _, .every => isFalse id

/-- A claim with the environment it is about. -/
structure EnvClaim where
  claim : Claim
  env : Env

/-- A requirement: claim `claim`, at least `required`, on each environment of `envs`. -/
structure EnvRequirement where
  claim : String
  required : Status
  envs : List Env

/-- `e` is covered by a claim of `cs` with id `i` and at least the status `s`. -/
def CoveredBy (cs : List EnvClaim) (i : String) (s : Status) (e : Env) : Prop :=
  ∃ c ∈ cs, c.claim.id = i ∧ s ≤ c.claim.status ∧ c.env.Covers e

def EnvRequirement.Satisfied (cs : List EnvClaim) (r : EnvRequirement) : Prop :=
  r.envs ≠ [] ∧ ∀ e ∈ r.envs, CoveredBy cs r.claim r.required e

instance (cs : List EnvClaim) (i : String) (s : Status) (e : Env) :
    Decidable (CoveredBy cs i s e) :=
  inferInstanceAs (Decidable (∃ c ∈ cs, _))

instance (cs : List EnvClaim) (r : EnvRequirement) : Decidable (r.Satisfied cs) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem not_covered_other {p p' : Platform} (h : p ≠ p') :
    ¬ (Env.on p).Covers (.on p') ∧ ¬ (Env.on p).Covers .every :=
  ⟨h, id⟩

theorem not_satisfied_of_uncovered {cs : List EnvClaim} {r : EnvRequirement} {e : Env}
    (he : e ∈ r.envs) (h : ∀ c ∈ cs, c.claim.id = r.claim → ¬ c.env.Covers e) :
    ¬ r.Satisfied cs := fun ⟨_, hall⟩ =>
  let ⟨c, hc, hi, _, hcov⟩ := hall e he
  h c hc hi hcov

/-- Evidence for platform `P` alone does not meet a requirement for `P' ≠ P`. -/
theorem not_satisfied_other_platform {cs : List EnvClaim} {r : EnvRequirement}
    {p p' : Platform} (hne : p ≠ p') (he : Env.on p' ∈ r.envs)
    (h : ∀ c ∈ cs, c.claim.id = r.claim → c.env = .on p) : ¬ r.Satisfied cs :=
  not_satisfied_of_uncovered he fun c hc hi => by rw [h c hc hi]; exact hne

/-- No set of single-platform claims meets a requirement for every conforming
implementation. -/
theorem not_satisfied_every_of_platforms {cs : List EnvClaim} {r : EnvRequirement}
    (he : Env.every ∈ r.envs) (h : ∀ c ∈ cs, ∃ p, c.env = .on p) : ¬ r.Satisfied cs :=
  not_satisfied_of_uncovered he fun c hc _ => by
    obtain ⟨p, hp⟩ := h c hc
    rw [hp]; exact id

/-- A requirement over several environments is met exactly when it is met for each one. -/
theorem satisfied_iff_each {cs : List EnvClaim} {r : EnvRequirement} :
    r.Satisfied cs ↔ r.envs ≠ [] ∧ ∀ e ∈ r.envs, ({ r with envs := [e] }).Satisfied cs := by
  simp only [EnvRequirement.Satisfied, ne_eq, List.mem_singleton, forall_eq, List.cons_ne_nil,
    not_false_eq_true, true_and]

/-- Composing two claims is refused unless they are about the same environment. -/
def composeOn (id : String) (a b : EnvClaim) : Option EnvClaim :=
  if a.env = b.env then some ⟨derive id s!"{a.claim.id} then {b.claim.id}" "" [a.claim, b.claim], a.env⟩
  else none

theorem composeOn_none {id : String} {a b : EnvClaim} (h : a.env ≠ b.env) :
    composeOn id a b = none := by
  simp [composeOn, h]

/-! ## Controls -/

private def claim (id : String) (status : Status) : Claim :=
  { id, status, evidence := "", scope := "", premises := [], assumptions := [] }

def lavapipe25 : Platform := ⟨"lavapipe", "Mesa 25.2.8"⟩
def lavapipe26 : Platform := ⟨"lavapipe", "Mesa 26.2.4"⟩

/-- koukan's measured CPU/GPU agreement, on lavapipe in Mesa 25.2.8. -/
def measured : EnvClaim := ⟨claim "cpu_gpu_agreement" .tested, .on lavapipe25⟩

/-- Negative control: it does not meet a requirement for Mesa 26.2.4. -/
theorem measured_other_version_unmet :
    ¬ ({ claim := "cpu_gpu_agreement", required := .tested, envs := [.on lavapipe26] } :
        EnvRequirement).Satisfied [measured] := by
  decide

theorem measured_same_version_met :
    ({ claim := "cpu_gpu_agreement", required := .tested, envs := [.on lavapipe25] } :
        EnvRequirement).Satisfied [measured] := by
  decide

-- A requirement for both versions needs both; with a second record it is met.
#guard !decide (({ claim := "cpu_gpu_agreement", required := .tested,
                   envs := [.on lavapipe25, .on lavapipe26] } : EnvRequirement).Satisfied
                 [measured])
#guard decide (({ claim := "cpu_gpu_agreement", required := .tested,
                  envs := [.on lavapipe25, .on lavapipe26] } : EnvRequirement).Satisfied
                [measured, ⟨claim "cpu_gpu_agreement" .tested, .on lavapipe26⟩])
-- Every conforming implementation: not met by the platform records, met by an assumed
-- semantics-based claim only at `assumed`.
#guard !decide (({ claim := "cpu_gpu_agreement", required := .tested, envs := [.every] } :
                  EnvRequirement).Satisfied
                [measured, ⟨claim "cpu_gpu_agreement" .tested, .on lavapipe26⟩])
#guard decide (({ claim := "cpu_gpu_agreement", required := .assumed,
                  envs := [.every, .on lavapipe26] } : EnvRequirement).Satisfied
                [⟨claim "cpu_gpu_agreement" .assumed, .every⟩])
-- An empty list of environments is unmet.
#guard !decide (({ claim := "cpu_gpu_agreement", required := .tested, envs := [] } :
                  EnvRequirement).Satisfied [measured])
-- Mixing: a stage measured on 25.2.8 and a stage measured on 26.2.4 do not compose.
#guard (composeOn "pipeline" measured ⟨claim "stage_two" .tested, .on lavapipe26⟩).isNone
#guard (composeOn "pipeline" measured ⟨claim "stage_two" .tested, .on lavapipe25⟩).isSome

end ClaimLevels.Platform
