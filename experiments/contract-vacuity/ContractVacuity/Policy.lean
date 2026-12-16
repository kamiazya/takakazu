import ContractVacuity.Spec

/-!
# A strict policy: required non-vacuity next to evident-std's requirement profiles

evident-std checks a set of claims against a requirement profile
(`Evident.Verification.Assurance.check`). That check is the *default policy* here, unchanged: in
particular an empty profile is met by every set of claims (`default_empty`), which is
intended (a user who requires nothing gets nothing checked).

The *strict policy* (`strictFailures`) checks a `StrictProfile`: the same requirements,
plus

* an explicit flag `allowEmpty`: an empty profile is met only when it says that it is
  empty on purpose (`strict_empty_iff`);
* an explicit set of non-vacuity requirements (`VacuityRequirement`), each naming a claim
  of the profile's requirements (a non-vacuity requirement on a claim that the profile
  does not require is reported, not ignored) and the statuses required of the coverage
  and of the review of adequacy. It is met by a certified specification (`Certified`)
  with that claim id, which carries a witness and so is not vacuous.

What is proven, by theorem:

* the strict policy is sound and complete for its definition: `strictFailures_eq_nil_iff`;
* strict is at least as strict as the default: whatever the strict policy accepts, the
  default accepts (`strict_default`), and the default is evident-std's check;
* the empty profile: the default accepts it (`default_empty`), the strict policy exactly
  when it is marked intended and requires no non-vacuity (`strict_empty_iff`);
* a non-vacuity requirement is reported unless `ks` has a certified specification with
  that claim id that is not vacuous (`strict_rejects_vacuous`): every one that the strict
  policy accepts has such a specification in `ks` (`strict_not_vacuous`), and one that
  requires proven coverage has a proof of coverage (`strict_covers`);
* adequacy cannot be required as `proven`: such a requirement is always reported
  (`strict_adequacy_proven`);
* strengthening the claims and adding certificates never turns "met" into "unmet"
  (`strict_mono`).

What the model does not contain: as in evident-std, a claim is linked to a certified
specification by its id, a string; nothing checks that the specification is the one the
claim's evidence proves. The policy only reads a `Certified`, which cannot be built
without a witness; a record of a certificate written as data (outside Lean) would not
carry that guarantee.
-/

open Evident.Verification.Assurance

namespace ContractVacuity

/-- A specification with a non-vacuity certificate, for the claim `claim`. -/
structure Certified where
  {α β : Type}
  claim : String
  spec : Spec α β
  domain : α → Prop
  cert : Certificate spec domain

/-- What the policy reads of a certified specification. The witness is not recorded: a
`Certified` always has one. -/
structure VacuityRecord where
  claim : String
  coverage : Status
  adequacy : Status
  deriving DecidableEq, Repr

def Certified.record (k : Certified) : VacuityRecord :=
  ⟨k.claim, k.cert.coverage.status, k.cert.review.status⟩

/-- A non-vacuity requirement: the claim `claim` must have a certified specification whose
coverage and adequacy reach the given statuses. `unknown` requires nothing. -/
structure VacuityRequirement where
  claim : String
  coverage : Status
  adequacy : Status
  deriving DecidableEq, Repr

/-- The record `v` meets the requirement `r`. -/
def VacuityRequirement.Meets (r : VacuityRequirement) (v : VacuityRecord) : Prop :=
  v.claim = r.claim ∧ r.coverage ≤ v.coverage ∧ r.adequacy ≤ v.adequacy

def VacuityRequirement.meets (r : VacuityRequirement) (v : VacuityRecord) : Bool :=
  v.claim == r.claim && r.coverage.ble v.coverage && r.adequacy.ble v.adequacy

theorem VacuityRequirement.meets_iff (r : VacuityRequirement) (v : VacuityRecord) :
    r.meets v = true ↔ r.Meets v := by
  simp only [meets, Meets, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- A requirement profile for the strict policy: evident-std's requirements, the explicit
non-vacuity requirements, and whether an empty profile is intended. -/
structure StrictProfile where
  requirements : Profile
  nonVacuity : List VacuityRequirement
  allowEmpty : Bool

/-- Why the strict policy rejects. -/
inductive Failure where
  /-- A requirement of evident-std's check is not satisfied. -/
  | requirement (r : Requirement)
  /-- The profile is empty and not marked as intended. -/
  | emptyProfile
  /-- A non-vacuity requirement names a claim that the profile does not require. -/
  | notRequired (r : VacuityRequirement)
  /-- No certified specification meets a non-vacuity requirement. -/
  | noCertificate (r : VacuityRequirement)
  deriving DecidableEq, Repr

/-- The profile requires the claim `id`. -/
def StrictProfile.requires (p : StrictProfile) (id : String) : Bool :=
  p.requirements.any (·.claim == id)

/-- The failures of one non-vacuity requirement. -/
def vacuityFailures (ks : List Certified) (p : StrictProfile) (r : VacuityRequirement) :
    List Failure :=
  (if p.requires r.claim then [] else [.notRequired r]) ++
    (if ks.any (r.meets ·.record) then [] else [.noCertificate r])

/-- The strict policy: every failure, in order (evident-std's failing requirements, an
empty profile, then the non-vacuity requirements). Accepted exactly when empty. -/
def strictFailures (cs : List Claim) (ks : List Certified) (p : StrictProfile) :
    List Failure :=
  (failing cs p.requirements).map .requirement ++
    (if p.requirements.isEmpty && !p.allowEmpty then [.emptyProfile] else []) ++
    p.nonVacuity.flatMap (vacuityFailures ks p)

theorem requires_iff (p : StrictProfile) (id : String) :
    p.requires id = true ↔ ∃ q ∈ p.requirements, q.claim = id := by
  simp [StrictProfile.requires]

theorem vacuityFailures_eq_nil_iff {ks : List Certified} {p : StrictProfile}
    {r : VacuityRequirement} : vacuityFailures ks p r = [] ↔
      (∃ q ∈ p.requirements, q.claim = r.claim) ∧ ∃ k ∈ ks, r.Meets k.record := by
  rw [← requires_iff]
  simp only [vacuityFailures, List.append_eq_nil_iff]
  by_cases h1 : p.requires r.claim = true <;> by_cases h2 : ks.any (r.meets ·.record) = true <;>
    simp_all [← VacuityRequirement.meets_iff]

/-- The strict policy is sound and complete for its definition. -/
theorem strictFailures_eq_nil_iff {cs : List Claim} {ks : List Certified}
    {p : StrictProfile} : strictFailures cs ks p = [] ↔
      check cs p.requirements = .met ∧ (p.requirements ≠ [] ∨ p.allowEmpty = true) ∧
      ∀ r ∈ p.nonVacuity,
        (∃ q ∈ p.requirements, q.claim = r.claim) ∧ ∃ k ∈ ks, r.Meets k.record := by
  rw [check_met_iff]
  simp only [strictFailures, List.append_eq_nil_iff, List.map_eq_nil_iff,
    List.flatMap_eq_nil_iff, vacuityFailures_eq_nil_iff]
  have hf : failing cs p.requirements = [] ↔ ∀ r ∈ p.requirements, r.Satisfied cs := by
    rw [List.eq_nil_iff_forall_not_mem]
    exact ⟨fun h r hr => Classical.byContradiction fun hs => h r (mem_failing.2 ⟨hr, hs⟩),
      fun h r hr => (mem_failing.1 hr).2 (h r (mem_failing.1 hr).1)⟩
  rw [hf]
  cases p.allowEmpty <;> cases h : p.requirements <;> simp

/-- The default policy is evident-std's check: an empty profile is met by every set of
claims. -/
theorem default_empty (cs : List Claim) : check cs [] = .met :=
  check_met_iff.2 fun _ h => nomatch h

/-- Strict is at least as strict as the default: what the strict policy accepts, the
default accepts. -/
theorem strict_default {cs : List Claim} {ks : List Certified} {p : StrictProfile}
    (h : strictFailures cs ks p = []) : check cs p.requirements = .met :=
  (strictFailures_eq_nil_iff.1 h).1

/-- The strict policy accepts an empty profile exactly when it is marked intended and
requires no non-vacuity. -/
theorem strict_empty_iff {cs : List Claim} {ks : List Certified} {p : StrictProfile}
    (he : p.requirements = []) :
    strictFailures cs ks p = [] ↔ p.allowEmpty = true ∧ p.nonVacuity = [] := by
  rw [strictFailures_eq_nil_iff, he, default_empty]
  simp only [ne_eq, not_true_eq_false, false_or, true_and, List.not_mem_nil, false_and,
    exists_false, and_false, imp_false, List.eq_nil_iff_forall_not_mem]

/-- A non-vacuity requirement is reported when every certified specification in `ks` with
its claim id is vacuous (in particular when there is none; a vacuous specification has no
certificate). What links the claim to the specification is the id only. -/
theorem strict_rejects_vacuous {ks : List Certified} {p : StrictProfile}
    {r : VacuityRequirement} (hr : r ∈ p.nonVacuity)
    (hv : ∀ k ∈ ks, k.claim = r.claim → k.spec.Vacuous) (cs : List Claim) :
    Failure.noCertificate r ∈ strictFailures cs ks p := by
  have hno : ks.any (r.meets ·.record) = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨k, hk, hm⟩ := List.any_eq_true.1 h
    exact k.cert.not_vacuous (hv k hk ((VacuityRequirement.meets_iff _ _).1 hm).1)
  simp only [strictFailures, List.mem_append, List.mem_flatMap]
  exact .inr ⟨r, hr, by simp [vacuityFailures, hno]⟩

/-- Every non-vacuity requirement that the strict policy accepts has, in `ks`, a certified
specification with that claim id, and it is not vacuous. That this specification is the
one the claim's evidence proves is not checked: the link is the id only. -/
theorem strict_not_vacuous {cs : List Claim} {ks : List Certified} {p : StrictProfile}
    (h : strictFailures cs ks p = []) {r : VacuityRequirement} (hr : r ∈ p.nonVacuity) :
    ∃ k ∈ ks, k.claim = r.claim ∧ ¬ k.spec.Vacuous := by
  obtain ⟨k, hk, hm⟩ := ((strictFailures_eq_nil_iff.1 h).2.2 r hr).2
  exact ⟨k, hk, hm.1, k.cert.not_vacuous⟩

/-- A non-vacuity requirement of proven coverage that the strict policy accepts has a
specification with that claim id whose precondition provably covers its intended
domain. -/
theorem strict_covers {cs : List Claim} {ks : List Certified} {p : StrictProfile}
    (h : strictFailures cs ks p = []) {r : VacuityRequirement} (hr : r ∈ p.nonVacuity)
    (hc : r.coverage = .proven) : ∃ k ∈ ks, k.claim = r.claim ∧ k.spec.Covers k.domain := by
  obtain ⟨k, hk, hm⟩ := ((strictFailures_eq_nil_iff.1 h).2.2 r hr).2
  have hp : k.cert.coverage.status = .proven :=
    Status.le_antisymm (Status.le_proven _) (hc ▸ hm.2.1)
  exact ⟨k, hk, hm.1, k.cert.coverage.covers_of_status hp⟩

/-- Adequacy cannot be required as `proven`: it has no proof, so such a requirement is
always reported. -/
theorem strict_adequacy_proven {ks : List Certified} {p : StrictProfile}
    {r : VacuityRequirement} (hr : r ∈ p.nonVacuity) (ha : r.adequacy = .proven)
    (cs : List Claim) : Failure.noCertificate r ∈ strictFailures cs ks p := by
  have hno : ks.any (r.meets ·.record) = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨k, _, hm⟩ := List.any_eq_true.1 h
    have hle := ((VacuityRequirement.meets_iff _ _).1 hm).2.2
    rw [ha] at hle
    exact k.cert.review.status_ne_proven
      (Status.le_antisymm (Status.le_proven _) hle)
  simp only [strictFailures, List.mem_append, List.mem_flatMap]
  exact .inr ⟨r, hr, by simp [vacuityFailures, hno]⟩

/-- Monotonicity: strengthening the claims and adding certified specifications never turns
"met" into "unmet". -/
theorem strict_mono {cs cs' : List Claim} {ks ks' : List Certified} {p : StrictProfile}
    (hs : Strengthened cs cs') (h : strictFailures cs ks p = []) :
    strictFailures cs' (ks ++ ks') p = [] := by
  obtain ⟨hc, he, hv⟩ := strictFailures_eq_nil_iff.1 h
  refine strictFailures_eq_nil_iff.2 ⟨check_mono hs hc, he, fun r hr => ?_⟩
  obtain ⟨hq, k, hk, hm⟩ := hv r hr
  exact ⟨hq, k, List.mem_append_left _ hk, hm⟩

end ContractVacuity
