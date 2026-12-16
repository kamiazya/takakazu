-- SPDX-License-Identifier: MIT OR Apache-2.0

/-!
# Assurance: claims, their statuses, and requirement profiles

A claim is one property of a generated artifact, with a status that records the evidence
for it. A user rarely needs one claim: they need a conclusion built from several claims,
and they need to know whether a set of claims meets their requirements. This module
defines:

* `Status`, the statuses, and the precedence `a ≤ b` ("`b` is at least as strong as
  `a`"), a partial order that is not total (`Status.not_total`);
* `Claim`, a claim with the ids of its premises and its named assumptions;
* `combineStatus`, `combineAssumptions` and `derive`, the conclusion of a step from
  premise claims;
* `Requirement`, `Profile` and `check`, the check of a set of claims against a profile;
* `Support` and `Conclusion`, a conclusion with several independent supports (a proof
  under named assumptions, a test on a stated range), `deriveSupports`, and
  `SupportRequirement` and `checkSupports`, the check of conclusions against a profile
  (the section "Supports" below, with its own list of theorems).

What is proven, by theorem:

* the precedence is a partial order and not total: `Status.le_refl`, `Status.le_trans`,
  `Status.le_antisymm`, `Status.not_total`;
* a conclusion is never stronger than any premise, and it is the strongest status with
  that property: `combineStatus_le`, `le_combineStatus`;
* a conclusion carries every assumption of its premises, and the id of every `assumed`
  premise: `combineAssumptions_superset`, `combineAssumptions_assumed`;
* a refuted premise makes the conclusion refuted: `combineStatus_refuted`;
* the check is sound and complete: `check_met_iff`, `check_unmet_iff`;
* strengthening evidence never turns "met" into "unmet": `check_mono`.

Security propositions (threats and the propositions that rule them out inside the model):

* *Silent weakening of a requirement.* `check` takes the profile as data and has no
  default: each requirement is compared with its own `required` status
  (`Requirement.Satisfied`), and every requirement that is not satisfied is reported
  (`check_unmet_of_not_satisfied`). A conclusion with a premise below a required status
  is itself below it (`no_silent_weakening`), so it cannot meet that requirement.
* *An assumption disappearing on the way to a conclusion.* `combineAssumptions_superset`
  and `combineAssumptions_assumed`.
* *A refuted premise hidden behind a conclusion.* `combineStatus_refuted`.

What the model does not contain: whether a claim's evidence is what its status says
(that a theorem exists, that a test ran) is outside it, and so is the meaning of a
claim's scope. A tested claim's range is text in its scope and is not combined.

The namespace is `Evident.Verification.Assurance`, the name of this module, so that its names
(`Claim`, `check`) do not collide with a model's own when `Evident` is opened. The entry module
`Evident.Assurance` exports the main ones under shorter names.
-/

namespace Evident.Verification.Assurance

/-- The status of a claim: the generator's record of the evidence, not a guarantee.

* `proven`: a theorem in the model proves it;
* `tested`: checked on finitely many inputs, or for an external implementation;
* `assumed`: relies on a documented specification or tool behaviour;
* `unknown`: not established;
* `refuted`: a counterexample was found.

The precedence `a ≤ b` reads "`b` is at least as strong as `a`":

```
          proven
         /      \
     tested    assumed
         \      /
          unknown
             |
          refuted
```

`proven` is the top. `tested` and `assumed` are incomparable, because a test covers a
stated range of inputs and an assumption covers what a specification promises; neither
range contains the other. `unknown` is below both: it establishes nothing, and any
established status is at least that. `refuted` is the bottom: a counterexample is less
support than no evidence at all. Placing `refuted` at the bottom makes the status of a
conclusion the greatest lower bound of its premises' statuses (`Status.meet`), so a
refuted premise yields a refuted conclusion without a special case. A refuted conclusion
here means that this derivation is refuted (one of its premises is false), not that the
negation of the conclusion is proven.

A requirement for `unknown` is therefore met by every status except `refuted`, and a
requirement for `refuted` is met by every status. -/
inductive Status where
  | proven
  | tested
  | assumed
  | unknown
  | refuted
  deriving DecidableEq, Repr

namespace Status

/-- `a.ble b`: `b` is at least as strong as `a` (the diagram on `Status`). -/
def ble : Status → Status → Bool
  | .refuted, _ => true
  | .unknown, .refuted => false
  | .unknown, _ => true
  | .tested, .tested => true
  | .tested, .proven => true
  | .assumed, .assumed => true
  | .assumed, .proven => true
  | .proven, .proven => true
  | _, _ => false

instance : LE Status := ⟨fun a b => a.ble b = true⟩

instance (a b : Status) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.ble b = true))

theorem le_refl (a : Status) : a ≤ a := by cases a <;> decide

theorem le_trans {a b c : Status} : a ≤ b → b ≤ c → a ≤ c := by
  cases a <;> cases b <;> cases c <;> decide

theorem le_antisymm {a b : Status} : a ≤ b → b ≤ a → a = b := by
  cases a <;> cases b <;> decide

/-- Tested and assumed are incomparable. -/
theorem tested_assumed_incomparable :
    ¬ Status.tested ≤ .assumed ∧ ¬ Status.assumed ≤ .tested := by
  decide

/-- The precedence is not total. -/
theorem not_total : ¬ ∀ a b : Status, a ≤ b ∨ b ≤ a := fun h => by
  have := h .tested .assumed
  revert this
  decide

theorem refuted_le (a : Status) : Status.refuted ≤ a := by cases a <;> decide

theorem le_proven (a : Status) : a ≤ Status.proven := by cases a <;> decide

/-- The greatest lower bound of two statuses: the strongest status that neither exceeds. -/
def meet : Status → Status → Status
  | .refuted, _ => .refuted
  | _, .refuted => .refuted
  | .proven, s => s
  | s, .proven => s
  | .tested, .tested => .tested
  | .assumed, .assumed => .assumed
  | _, _ => .unknown

theorem meet_le_left (a b : Status) : a.meet b ≤ a := by cases a <;> cases b <;> decide

theorem meet_le_right (a b : Status) : a.meet b ≤ b := by cases a <;> cases b <;> decide

theorem le_meet {a b c : Status} : c ≤ a → c ≤ b → c ≤ a.meet b := by
  cases a <;> cases b <;> cases c <;> decide

end Status

/-- A claim: an id (unique within a set of claims), a status, its evidence (a theorem
name, or the program, platform and inputs of a test), its scope (what exactly is claimed,
and where it stops), the ids of the claims it was derived from, and the names of the
assumptions it rests on. A claim read from a manifest has no premises and no
assumptions; an `assumed` claim is itself an assumption, named by its id
(`Claim.carried`). -/
structure Claim where
  id : String
  status : Status
  evidence : String
  scope : String
  premises : List String
  assumptions : List String
  deriving Repr

/-- The assumptions that a claim passes on to a conclusion derived from it: its own id
when it is `assumed`, then its named assumptions. -/
def Claim.carried (c : Claim) : List String :=
  (if c.status = .assumed then [c.id] else []) ++ c.assumptions

/-! ## Combination -/

/-- The meet of the premises' statuses, `proven` for no premise. -/
def meetAll (ps : List Claim) : Status :=
  ps.foldr (fun p s => p.status.meet s) .proven

/-- The status of a conclusion derived from the premises `ps`: the greatest lower bound
of their statuses. A conclusion with no premise is `unknown`, not `proven`: nothing
supports it. A derivation step that is not immediate (more than chaining the premises)
must itself be one of the premises. -/
def combineStatus (ps : List Claim) : Status :=
  if ps.isEmpty then .unknown else meetAll ps

/-- The assumptions of a conclusion derived from `ps`: everything each premise carries
(`Claim.carried`), in the order of the premises. -/
def combineAssumptions (ps : List Claim) : List String :=
  ps.flatMap Claim.carried

/-- The conclusion `id` derived from the premises `ps`. -/
def derive (id evidence scope : String) (ps : List Claim) : Claim where
  id := id
  status := combineStatus ps
  evidence := evidence
  scope := scope
  premises := ps.map (·.id)
  assumptions := combineAssumptions ps

/-- The conclusion `id` derived from the claims of `cs` named by `premiseIds`, or `none`
when one of them is missing: a missing premise is refused, not dropped. -/
def deriveFrom (cs : List Claim) (id evidence scope : String) (premiseIds : List String) :
    Option Claim :=
  (premiseIds.mapM fun i => cs.find? (·.id == i)).map (derive id evidence scope)

theorem meetAll_le {ps : List Claim} {p : Claim} (h : p ∈ ps) : meetAll ps ≤ p.status := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    simp only [meetAll, List.foldr_cons] at *
    cases h with
    | head => exact Status.meet_le_left _ _
    | tail _ h => exact Status.le_trans (Status.meet_le_right _ _) (ih h)

theorem le_meetAll {ps : List Claim} {s : Status} (h : ∀ p ∈ ps, s ≤ p.status) :
    s ≤ meetAll ps := by
  induction ps with
  | nil => exact Status.le_proven s
  | cons q qs ih =>
    simp only [meetAll, List.foldr_cons] at *
    exact Status.le_meet (h q (List.mem_cons_self ..))
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- A conclusion is never stronger than any of its premises. -/
theorem combineStatus_le {ps : List Claim} {p : Claim} (h : p ∈ ps) :
    combineStatus ps ≤ p.status := by
  have : ps.isEmpty = false := by cases ps <;> simp_all
  simp only [combineStatus, this]
  exact meetAll_le h

/-- A conclusion with premises is as strong as every status that no premise is below: it
is not weakened more than its weakest premise requires. -/
theorem le_combineStatus {ps : List Claim} {s : Status} (hne : ps ≠ [])
    (h : ∀ p ∈ ps, s ≤ p.status) : s ≤ combineStatus ps := by
  have : ps.isEmpty = false := by cases ps <;> simp_all
  simp only [combineStatus, this]
  exact le_meetAll h

/-- Security: a refuted premise makes the conclusion refuted. -/
theorem combineStatus_refuted {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (hr : p.status = .refuted) : combineStatus ps = .refuted := by
  have := combineStatus_le h
  rw [hr] at this
  exact Status.le_antisymm this (Status.refuted_le _)

/-- Security: no silent weakening. If one premise is below a status `req`, then so is the
conclusion. -/
theorem no_silent_weakening {ps : List Claim} {p : Claim} {req : Status} (h : p ∈ ps)
    (hp : ¬ req ≤ p.status) : ¬ req ≤ combineStatus ps :=
  fun hc => hp (Status.le_trans hc (combineStatus_le h))

/-- Security: the conclusion carries the union of its premises' assumptions. -/
theorem combineAssumptions_superset {ps : List Claim} {p : Claim} {a : String} (h : p ∈ ps)
    (ha : a ∈ p.assumptions) : a ∈ combineAssumptions ps := by
  simp only [combineAssumptions, List.mem_flatMap, Claim.carried, List.mem_append]
  exact ⟨p, h, .inr ha⟩

/-- Security: an `assumed` premise becomes a named assumption of the conclusion. -/
theorem combineAssumptions_assumed {ps : List Claim} {p : Claim} (h : p ∈ ps)
    (ha : p.status = .assumed) : p.id ∈ combineAssumptions ps := by
  simp only [combineAssumptions, List.mem_flatMap, Claim.carried, List.mem_append, ha]
  exact ⟨p, h, .inl (by simp [ha])⟩

/-- Nothing else is carried: each assumption of the conclusion comes from a premise. -/
theorem mem_combineAssumptions {ps : List Claim} {a : String} :
    a ∈ combineAssumptions ps ↔ ∃ p ∈ ps, a ∈ p.carried := by
  simp [combineAssumptions]

/-! ## Requirement profiles -/

/-- A requirement: the claim `claim` must reach the status `required`. -/
structure Requirement where
  claim : String
  required : Status
  deriving DecidableEq, Repr

/-- A requirement profile, for example "bit-exact determinism proven". -/
abbrev Profile := List Requirement

/-- `r` is satisfied by `cs`: the claim of `cs` with id `r.claim` (the first, as ids are
unique within a set of claims) exists and is at least as strong as `r.required`. -/
def Requirement.Satisfied (cs : List Claim) (r : Requirement) : Prop :=
  ∃ c, cs.find? (·.id == r.claim) = some c ∧ r.required ≤ c.status

/-- The computable form of `Requirement.Satisfied`. -/
def Requirement.holds (cs : List Claim) (r : Requirement) : Bool :=
  match cs.find? (·.id == r.claim) with
  | none => false
  | some c => r.required.ble c.status

theorem Requirement.holds_iff (cs : List Claim) (r : Requirement) :
    r.holds cs = true ↔ r.Satisfied cs := by
  unfold holds Satisfied
  cases cs.find? (·.id == r.claim) with
  | none => simp
  | some c => simp; rfl

/-- The result of a check: every requirement met, or the failing requirements. -/
inductive Verdict where
  | met
  | unmet (failing : List Requirement)
  deriving DecidableEq, Repr

/-- The requirements of `p` that `cs` does not satisfy, in the order of `p`. -/
def failing (cs : List Claim) (p : Profile) : List Requirement :=
  p.filter fun r => !r.holds cs

/-- Check the claims `cs` against the profile `p`. The profile is an argument, with no
default and no lowering: each requirement is compared with its own status. -/
def check (cs : List Claim) (p : Profile) : Verdict :=
  match failing cs p with
  | [] => .met
  | f@(_ :: _) => .unmet f

theorem mem_failing {cs : List Claim} {p : Profile} {r : Requirement} :
    r ∈ failing cs p ↔ r ∈ p ∧ ¬ r.Satisfied cs := by
  simp [failing, ← Requirement.holds_iff]

theorem check_eq (cs : List Claim) (p : Profile) :
    check cs p = if failing cs p = [] then .met else .unmet (failing cs p) := by
  unfold check
  split <;> simp_all

/-- Soundness and completeness of "met": the check returns `met` exactly when every
requirement of the profile is satisfied. -/
theorem check_met_iff {cs : List Claim} {p : Profile} :
    check cs p = .met ↔ ∀ r ∈ p, r.Satisfied cs := by
  rw [check_eq]
  constructor
  · intro h r hr
    by_cases hf : failing cs p = []
    · exact Classical.byContradiction fun hs =>
        by simpa [hf] using (mem_failing (cs := cs)).2 ⟨hr, hs⟩
    · simp [hf] at h
  · intro h
    have : failing cs p = [] := List.eq_nil_iff_forall_not_mem.2 fun r hr =>
      ((mem_failing.1 hr).2 (h r (mem_failing.1 hr).1))
    simp [this]

/-- Soundness and completeness of "unmet": the check returns `unmet f` exactly for the
nonempty list `f` of the requirements of the profile that are not satisfied, in the
order of the profile. -/
theorem check_unmet_iff {cs : List Claim} {p : Profile} {f : List Requirement} :
    check cs p = .unmet f ↔ f = failing cs p ∧ f ≠ [] := by
  rw [check_eq]
  by_cases hf : failing cs p = [] <;> simp [hf] <;> constructor <;> intro h <;> simp_all

/-- The unmet list names exactly the requirements that are not satisfied. -/
theorem check_unmet_mem {cs : List Claim} {p : Profile} {f : List Requirement}
    (h : check cs p = .unmet f) (r : Requirement) : r ∈ f ↔ r ∈ p ∧ ¬ r.Satisfied cs := by
  rw [(check_unmet_iff.1 h).1, mem_failing]

/-- Security: a requirement that is not satisfied is always reported. -/
theorem check_unmet_of_not_satisfied {cs : List Claim} {p : Profile} {r : Requirement}
    (hr : r ∈ p) (hs : ¬ r.Satisfied cs) : ∃ f, check cs p = .unmet f ∧ r ∈ f := by
  have hm : r ∈ failing cs p := mem_failing.2 ⟨hr, hs⟩
  have hne : failing cs p ≠ [] := List.ne_nil_of_mem hm
  exact ⟨failing cs p, check_unmet_iff.2 ⟨rfl, hne⟩, hm⟩

/-! ## Monotonicity -/

/-- `Strengthened cs cs'`: `cs'` lists the same ids in the same order as `cs`, each with a
status at least as strong. Evidence, scope, premises and assumptions may change. -/
inductive Strengthened : List Claim → List Claim → Prop
  | nil : Strengthened [] []
  | cons {c c' : Claim} {cs cs' : List Claim} :
      c.id = c'.id → c.status ≤ c'.status → Strengthened cs cs' →
      Strengthened (c :: cs) (c' :: cs')

theorem Requirement.Satisfied.mono {cs cs' : List Claim} {r : Requirement}
    (hs : Strengthened cs cs') (h : r.Satisfied cs) : r.Satisfied cs' := by
  induction hs with
  | nil => exact h
  | @cons c c' _ _ hid hle _ ih =>
    obtain ⟨d, hd, hreq⟩ := h
    by_cases hc : (c.id == r.claim) = true
    · have hc' : (c'.id == r.claim) = true := hid ▸ hc
      simp only [List.find?_cons, hc] at hd
      cases hd
      exact ⟨c', by simp [List.find?_cons, hc'], Status.le_trans hreq hle⟩
    · have hc0 : (c.id == r.claim) = false := by simpa using hc
      have hc' : (c'.id == r.claim) = false := hid ▸ hc0
      simp only [List.find?_cons, hc0] at hd
      obtain ⟨d', hd', hreq'⟩ := ih ⟨d, hd, hreq⟩
      exact ⟨d', by simp [List.find?_cons, hc', hd'], hreq'⟩

/-- Monotonicity: strengthening the evidence never turns "met" into "unmet". -/
theorem check_mono {cs cs' : List Claim} {p : Profile} (hs : Strengthened cs cs')
    (h : check cs p = .met) : check cs' p = .met :=
  check_met_iff.2 fun r hr => (check_met_iff.1 h r hr).mono hs

/-! ## Supports: independent evidence for one conclusion

A single status cannot say "proven under the assumptions `A`, and tested on the range
`R`". The two are independent: either one supports the conclusion on its own, and neither
range contains the other. A `Conclusion` therefore has a list of `Support`s, each with its
own status, evidence, scope (for a test, the range) and assumptions.

The two ways of combining evidence are kept apart:

* *all premises are needed* (a derivation step): a derived support takes one support of
  each premise, the meet of their statuses and the union of their assumptions
  (`Support.combine`, `deriveSupports`). This is `combineStatus` and
  `combineAssumptions` applied to one choice; for premises with one support each it is
  exactly them (`deriveSupports_ofClaim`);
* *any one support suffices* (independent evidence): the supports are kept side by side
  in a list (`Conclusion.addSupports`); they are never merged into one status.

A requirement (`SupportRequirement`) is met by a conclusion when none of its supports is
refuted and one of them reaches the required status and rests on no assumption outside
the requirement's `allowed` list (`SupportRequirement.Meets`). The check fails closed on
refutation: a refuted support is evidence that the conclusion is false, so no other
support can outweigh it. This includes a refuted derived support, which comes from a
refuted support of a premise.

What is proven, by theorem:

* adding supports that are not refuted never turns "met" into "unmet":
  `SupportRequirement.Satisfied.mono`, `checkSupports_mono`, `Extended.addSupports`;
  adding supports to premises never removes a derived support (`deriveSupports_mono`);
* security, fail closed: a conclusion with a refuted support meets no requirement
  (`not_satisfied_of_refuted`), so adding a refuted support makes every requirement on
  that conclusion unmet (`checkSupports_addSupports_refuted`);
* no derived support is stronger than the support it takes from any premise
  (`deriveSupports_le`), so a derived support meets a requirement only if every premise
  has a support that meets it (`deriveSupports_no_silent_weakening`), and every support
  of an independent combination is one of the supports combined, unchanged
  (`mem_addSupports`);
* every choice of one support per premise yields a derived support
  (`combine_mem_deriveSupports`), and a premise whose supports are all refuted makes
  every derived support refuted (`deriveSupports_refuted`);
* the check is sound and complete: `checkSupports_eq_nil_iff`, `mem_checkSupports`.

What the model does not contain: as with claims, whether a support's evidence is what its
status says, and the meaning of its scope.
-/

/-- One support of a conclusion: a status, its evidence, its scope (what exactly it
covers; for a test, the range of inputs) and the names of the assumptions it rests on. -/
structure Support where
  status : Status
  evidence : String
  scope : String
  assumptions : List String
  deriving Repr

/-- `s.Le t`: `t` is at least as strong as `s`: its status is at least `s`'s and it rests
on no assumption that `s` does not rest on. -/
def Support.Le (s t : Support) : Prop :=
  s.status ≤ t.status ∧ ∀ a ∈ t.assumptions, a ∈ s.assumptions

/-- A claim as a support: its status, evidence and scope, and the assumptions it passes
on (`Claim.carried`, which names an `assumed` claim itself). -/
def Claim.support (c : Claim) : Support where
  status := c.status
  evidence := c.evidence
  scope := c.scope
  assumptions := c.carried

/-- A conclusion: an id (unique within a set of conclusions) and its independent
supports. A conclusion with no support is not established. -/
structure Conclusion where
  id : String
  supports : List Support
  deriving Repr

/-- A claim as a conclusion with one support. -/
def Conclusion.ofClaim (c : Claim) : Conclusion :=
  ⟨c.id, [c.support]⟩

/-- Record independent supports `ss` for `c`, after its own. -/
def Conclusion.addSupports (c : Conclusion) (ss : List Support) : Conclusion :=
  { c with supports := c.supports ++ ss }

/-- Every way to choose one element from each list, in the order of the lists. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun a => (choices ls).map (a :: ·)

/-- The support derived from `ss`, one support of each premise: the meet of their
statuses and the union of their assumptions, in the order of `ss`. -/
def Support.combine (evidence scope : String) (ss : List Support) : Support where
  status := ss.foldr (fun s t => s.status.meet t) .proven
  evidence := evidence
  scope := scope
  assumptions := ss.flatMap (·.assumptions)

/-- The supports of a conclusion derived from the premises `ps`, all of which are needed:
one for each choice of one support per premise. A conclusion with no premise, or with a
premise that has no support, has no derived support. -/
def deriveSupports (evidence scope : String) (ps : List Conclusion) : List Support :=
  if ps.isEmpty then [] else
    (choices (ps.map (·.supports))).map (Support.combine evidence scope)

/-- The conclusion `id` derived from the premises `ps`. -/
def Conclusion.derive (id evidence scope : String) (ps : List Conclusion) : Conclusion :=
  ⟨id, deriveSupports evidence scope ps⟩

/-- The conclusion `id` derived from the conclusions of `cs` named by `premiseIds`, or
`none` when one of them is missing: a missing premise is refused, not dropped. -/
def Conclusion.deriveFrom (cs : List Conclusion) (id evidence scope : String)
    (premiseIds : List String) : Option Conclusion :=
  (premiseIds.mapM fun i => cs.find? (·.id == i)).map (Conclusion.derive id evidence scope)

theorem mem_choices_of_mem {α : Type} {c : List α} {ls : List (List α)} {l : List α}
    (hc : c ∈ choices ls) (hl : l ∈ ls) : ∃ a ∈ l, a ∈ c := by
  induction ls generalizing c with
  | nil => cases hl
  | cons m ms ih =>
    simp only [choices, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨a, ha, c', hc', rfl⟩ := hc
    cases hl with
    | head => exact ⟨a, ha, List.mem_cons_self ..⟩
    | tail _ hl =>
      obtain ⟨b, hb, hbc⟩ := ih hc' hl
      exact ⟨b, hb, List.mem_cons_of_mem _ hbc⟩

theorem combine_status_le {e sc : String} {ss : List Support} {t : Support} (h : t ∈ ss) :
    (Support.combine e sc ss).status ≤ t.status := by
  induction ss with
  | nil => cases h
  | cons u us ih =>
    simp only [Support.combine, List.foldr_cons] at *
    cases h with
    | head => exact Status.meet_le_left _ _
    | tail _ h => exact Status.le_trans (Status.meet_le_right _ _) (ih h)

theorem combine_le {e sc : String} {ss : List Support} {t : Support} (h : t ∈ ss) :
    (Support.combine e sc ss).Le t :=
  ⟨combine_status_le h, fun a ha => by
    simp only [Support.combine, List.mem_flatMap]
    exact ⟨t, h, ha⟩⟩

theorem mem_deriveSupports {e sc : String} {ps : List Conclusion} {s : Support} :
    s ∈ deriveSupports e sc ps ↔
      ps ≠ [] ∧ ∃ c ∈ choices (ps.map (·.supports)), Support.combine e sc c = s := by
  unfold deriveSupports
  cases ps <;> simp

/-- Every choice of one support per premise yields a derived support. -/
theorem combine_mem_deriveSupports {e sc : String} {ps : List Conclusion} {c : List Support}
    (hne : ps ≠ []) (hc : c ∈ choices (ps.map (·.supports))) :
    Support.combine e sc c ∈ deriveSupports e sc ps :=
  mem_deriveSupports.2 ⟨hne, c, hc, rfl⟩

/-- No derived support is stronger than the support it takes from any premise: for each
premise there is a support of that premise that is at least as strong. -/
theorem deriveSupports_le {e sc : String} {ps : List Conclusion} {s : Support} {p : Conclusion}
    (hs : s ∈ deriveSupports e sc ps) (hp : p ∈ ps) : ∃ t ∈ p.supports, s.Le t := by
  obtain ⟨_, c, hc, rfl⟩ := mem_deriveSupports.1 hs
  obtain ⟨t, ht, htc⟩ := mem_choices_of_mem hc (List.mem_map_of_mem hp)
  exact ⟨t, ht, combine_le htc⟩

/-- Security: a premise whose supports are all refuted makes every derived support
refuted. -/
theorem deriveSupports_refuted {e sc : String} {ps : List Conclusion} {s : Support}
    {p : Conclusion} (hs : s ∈ deriveSupports e sc ps) (hp : p ∈ ps)
    (hr : ∀ t ∈ p.supports, t.status = .refuted) : s.status = .refuted := by
  obtain ⟨t, ht, hle, _⟩ := deriveSupports_le hs hp
  rw [hr t ht] at hle
  exact Status.le_antisymm hle (Status.refuted_le _)

/-- Every support of an independent combination is one of the supports combined,
unchanged. -/
theorem mem_addSupports {c : Conclusion} {ss : List Support} {s : Support} :
    s ∈ (c.addSupports ss).supports ↔ s ∈ c.supports ∨ s ∈ ss := by
  simp [Conclusion.addSupports]

theorem choices_singletons (cs : List Claim) :
    choices (cs.map fun c => [c.support]) = [cs.map Claim.support] := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [choices, ih]

/-- For premises with one support each (claims), derivation is `combineStatus` and
`combineAssumptions`: the support model extends the claim model. -/
theorem deriveSupports_ofClaim {e sc : String} {ps : List Claim} (hne : ps ≠ []) :
    deriveSupports e sc (ps.map Conclusion.ofClaim) =
      [{ status := combineStatus ps, evidence := e, scope := sc,
         assumptions := combineAssumptions ps }] := by
  have hne' : (ps.map Conclusion.ofClaim).isEmpty = false := by cases ps <;> simp_all
  have hps : ps.isEmpty = false := by cases ps <;> simp_all
  have hmap : (ps.map Conclusion.ofClaim).map (·.supports) = ps.map fun c => [c.support] := by
    simp [Function.comp_def, Conclusion.ofClaim]
  have hst : (ps.map Claim.support).foldr (fun s t => s.status.meet t) Status.proven =
      meetAll ps := by
    simp [meetAll, List.foldr_map, Claim.support]
  simp only [deriveSupports, hne', hmap, choices_singletons, combineStatus, hps,
    Bool.false_eq_true, if_false, List.map_cons, List.map_nil, Support.combine, hst,
    combineAssumptions, List.flatMap_map]
  rfl

/-! ## Requirements on supports -/

/-- A requirement on a conclusion: one of its supports must reach the status `required`
and rest on no assumption outside `allowed`. With `allowed = []`, an assumption-free
support is required. -/
structure SupportRequirement where
  conclusion : String
  required : Status
  allowed : List String
  deriving DecidableEq, Repr

/-- The support `s` meets the requirement `r`. -/
def SupportRequirement.Meets (r : SupportRequirement) (s : Support) : Prop :=
  r.required ≤ s.status ∧ ∀ a ∈ s.assumptions, a ∈ r.allowed

/-- The computable form of `SupportRequirement.Meets`. -/
def SupportRequirement.meets (r : SupportRequirement) (s : Support) : Bool :=
  r.required.ble s.status && s.assumptions.all (· ∈ r.allowed)

theorem SupportRequirement.meets_iff (r : SupportRequirement) (s : Support) :
    r.meets s = true ↔ r.Meets s := by
  simp only [meets, Meets, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]; rfl

/-- A support that meets a requirement still meets it when replaced by one at least as
strong. -/
theorem SupportRequirement.Meets.mono {r : SupportRequirement} {s t : Support}
    (hst : s.Le t) (h : r.Meets s) : r.Meets t :=
  ⟨Status.le_trans h.1 hst.1, fun a ha => h.2 a (hst.2 a ha)⟩

/-- Security: no silent weakening by derivation. If a derived support meets `r`, so does
some support of every premise; if no support of one premise meets `r`, no derived
support does. -/
theorem deriveSupports_no_silent_weakening {e sc : String} {ps : List Conclusion}
    {p : Conclusion} {r : SupportRequirement} (hp : p ∈ ps)
    (hnone : ∀ t ∈ p.supports, ¬ r.Meets t) :
    ∀ s ∈ deriveSupports e sc ps, ¬ r.Meets s := fun s hs hm => by
  obtain ⟨t, ht, hle⟩ := deriveSupports_le hs hp
  exact hnone t ht (hm.mono hle)

/-- A support profile: requirements on conclusions. -/
abbrev SupportProfile := List SupportRequirement

/-- `r` is satisfied by `cs`: the conclusion of `cs` with id `r.conclusion` (the first)
exists, none of its supports is refuted (fail closed), and one of its supports meets
`r`. -/
def SupportRequirement.Satisfied (cs : List Conclusion) (r : SupportRequirement) : Prop :=
  ∃ c, cs.find? (·.id == r.conclusion) = some c ∧
    (∀ s ∈ c.supports, s.status ≠ .refuted) ∧ ∃ s ∈ c.supports, r.Meets s

/-- The computable form of `SupportRequirement.Satisfied`. -/
def SupportRequirement.holds (cs : List Conclusion) (r : SupportRequirement) : Bool :=
  match cs.find? (·.id == r.conclusion) with
  | none => false
  | some c => c.supports.all (·.status != .refuted) && c.supports.any r.meets

theorem SupportRequirement.holds_iff (cs : List Conclusion) (r : SupportRequirement) :
    r.holds cs = true ↔ r.Satisfied cs := by
  unfold holds Satisfied
  cases cs.find? (·.id == r.conclusion) with
  | none => simp
  | some c => simp [SupportRequirement.meets_iff]

/-- Security, fail closed: a conclusion with a refuted support satisfies no requirement,
whatever its other supports. -/
theorem not_satisfied_of_refuted {cs : List Conclusion} {r : SupportRequirement}
    {c : Conclusion} {s : Support} (hc : cs.find? (·.id == r.conclusion) = some c)
    (hs : s ∈ c.supports) (hr : s.status = .refuted) : ¬ r.Satisfied cs := by
  rintro ⟨d, hd, hno, _⟩
  rw [hc] at hd
  cases hd
  exact hno s hs hr

/-- Check the conclusions `cs` against the profile `p`: the requirements of `p` that `cs`
does not satisfy, in the order of `p`. The profile is met exactly when this is empty. -/
def checkSupports (cs : List Conclusion) (p : SupportProfile) : List SupportRequirement :=
  p.filter fun r => !r.holds cs

theorem mem_checkSupports {cs : List Conclusion} {p : SupportProfile}
    {r : SupportRequirement} : r ∈ checkSupports cs p ↔ r ∈ p ∧ ¬ r.Satisfied cs := by
  simp [checkSupports, ← SupportRequirement.holds_iff]

/-- Soundness and completeness: nothing is reported exactly when every requirement of the
profile is satisfied. -/
theorem checkSupports_eq_nil_iff {cs : List Conclusion} {p : SupportProfile} :
    checkSupports cs p = [] ↔ ∀ r ∈ p, r.Satisfied cs := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h r hr
    exact Classical.byContradiction fun hs => h r (mem_checkSupports.2 ⟨hr, hs⟩)
  · intro h r hr
    exact (mem_checkSupports.1 hr).2 (h r (mem_checkSupports.1 hr).1)

/-- Security, fail closed: adding a refuted support to a conclusion makes every
requirement on it unmet (the conclusion is the first with its id). -/
theorem checkSupports_addSupports_refuted {cs ds : List Conclusion} {c : Conclusion}
    {ss : List Support} {s : Support} {p : SupportProfile} {r : SupportRequirement}
    (hpre : ∀ d ∈ cs, d.id ≠ c.id) (hs : s ∈ ss) (hr : s.status = .refuted) (hrp : r ∈ p)
    (hrc : r.conclusion = c.id) : r ∈ checkSupports (cs ++ c.addSupports ss :: ds) p := by
  have hnone : cs.find? (·.id == r.conclusion) = none :=
    List.find?_eq_none.2 fun d hd => by simpa [hrc] using hpre d hd
  have hfind : (cs ++ c.addSupports ss :: ds).find? (·.id == r.conclusion) =
      some (c.addSupports ss) := by
    rw [hrc] at hnone ⊢
    simp [List.find?_append, hnone, List.find?_cons, Conclusion.addSupports]
  exact mem_checkSupports.2
    ⟨hrp, not_satisfied_of_refuted hfind (mem_addSupports.2 (.inr hs)) hr⟩

/-- `Extended cs cs'`: `cs'` lists the same ids in the same order as `cs`, each with every
support it had in `cs` and possibly more, none of them refuted: every refuted support of
`cs'` was already in `cs`. -/
inductive Extended : List Conclusion → List Conclusion → Prop
  | nil : Extended [] []
  | cons {c c' : Conclusion} {cs cs' : List Conclusion} :
      c.id = c'.id → (∀ s ∈ c.supports, s ∈ c'.supports) →
      (∀ s ∈ c'.supports, s.status = .refuted → s ∈ c.supports) → Extended cs cs' →
      Extended (c :: cs) (c' :: cs')

theorem Extended.refl : (cs : List Conclusion) → Extended cs cs
  | [] => .nil
  | _ :: cs => .cons rfl (fun _ h => h) (fun _ h _ => h) (Extended.refl cs)

/-- Adding independent supports that are not refuted to one conclusion of a list extends
the list. -/
theorem Extended.addSupports (cs ds : List Conclusion) (c : Conclusion) (ss : List Support)
    (hss : ∀ s ∈ ss, s.status ≠ .refuted) :
    Extended (cs ++ c :: ds) (cs ++ c.addSupports ss :: ds) := by
  induction cs with
  | nil =>
    refine .cons rfl (fun _ h => mem_addSupports.2 (.inl h)) (fun s h hr => ?_)
      (Extended.refl ds)
    rcases mem_addSupports.1 h with h | h
    · exact h
    · exact absurd hr (hss s h)
  | cons _ _ ih => exact .cons rfl (fun _ h => h) (fun _ h _ => h) ih

theorem SupportRequirement.Satisfied.mono {cs cs' : List Conclusion} {r : SupportRequirement}
    (hx : Extended cs cs') (h : r.Satisfied cs) : r.Satisfied cs' := by
  induction hx with
  | nil => exact h
  | @cons c c' _ _ hid hsub hnew _ ih =>
    obtain ⟨d, hd, hreq⟩ := h
    by_cases hc : (c.id == r.conclusion) = true
    · have hc' : (c'.id == r.conclusion) = true := hid ▸ hc
      simp only [List.find?_cons, hc] at hd
      cases hd
      obtain ⟨hno, s, hs, hm⟩ := hreq
      exact ⟨c', by simp [List.find?_cons, hc'],
        fun t ht hr => hno t (hnew t ht hr) hr, s, hsub s hs, hm⟩
    · have hc0 : (c.id == r.conclusion) = false := by simpa using hc
      have hc' : (c'.id == r.conclusion) = false := hid ▸ hc0
      simp only [List.find?_cons, hc0] at hd
      obtain ⟨d', hd', hreq'⟩ := ih ⟨d, hd, hreq⟩
      exact ⟨d', by simp [List.find?_cons, hc', hd'], hreq'⟩

/-- Monotonicity: adding supports that are not refuted never turns "met" into "unmet". -/
theorem checkSupports_mono {cs cs' : List Conclusion} {p : SupportProfile}
    (hx : Extended cs cs') (h : checkSupports cs p = []) : checkSupports cs' p = [] :=
  checkSupports_eq_nil_iff.2 fun r hr => (checkSupports_eq_nil_iff.1 h r hr).mono hx

/-- `Extended` relates premise lists of the same length, position by position. -/
theorem Extended.length_eq {ps ps' : List Conclusion} (hx : Extended ps ps') :
    ps.length = ps'.length := by
  induction hx with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem choices_mono {ps ps' : List Conclusion} (hx : Extended ps ps') {c : List Support}
    (hc : c ∈ choices (ps.map (·.supports))) : c ∈ choices (ps'.map (·.supports)) := by
  induction hx generalizing c with
  | nil => exact hc
  | cons _ hsub _ _ ih =>
    simp only [List.map_cons, choices, List.mem_flatMap, List.mem_map] at hc ⊢
    obtain ⟨a, ha, c', hc', rfl⟩ := hc
    exact ⟨a, hsub a ha, c', ih hc', rfl⟩

/-- Monotonicity of derivation: adding supports to the premises never removes a derived
support. It can add derived supports, and one of them is refuted when it takes a refuted
support of another premise; the check then fails closed. -/
theorem deriveSupports_mono {e sc : String} {ps ps' : List Conclusion} (hx : Extended ps ps')
    {s : Support} (hs : s ∈ deriveSupports e sc ps) : s ∈ deriveSupports e sc ps' := by
  obtain ⟨hne, c, hc, rfl⟩ := mem_deriveSupports.1 hs
  have hne' : ps' ≠ [] := by
    intro h
    have := hx.length_eq
    simp [h] at this
    exact hne this
  exact mem_deriveSupports.2 ⟨hne', c, choices_mono hx hc, rfl⟩

end Evident.Verification.Assurance
