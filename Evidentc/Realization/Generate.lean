import Evidentc.Realization.Feasible

/-!
# From a requirement to the generated code, with its record

`Offer.selectFeasible` (`Evidentc.Realization.Feasible`) returns the offer that the selection
chose, and `Offer.check` returns the code of its plan; a caller who wants the code calls the
second with the same claims, sites, bounds and name. `Offer.generate` takes the inputs of
`Offer.selectFeasible` once, runs the selection, then `Plan.check` once on the plan of the
offer returned, and gives either

* the offer, the code that `Plan.check` returned for its plan, and a record
  (`Offer.GenerationRecord`): the record of the selection and the tie rule applied, as
  `Offer.selectFeasible` gives them; the offers left out before the selection, each with its
  reason (`Offer.dropped`); the result of `Plan.check`; and each requirement that
  `Plan.check` checked (`Plan.requirements`) with the claims at hand that serve it
  (`supportingClaims`); or
* a refusal (`Offer.GenerationRefusal`): the record of the selection on the feasible
  candidates and the offers left out. No value of type `Code` is returned with a refusal. The
  text of generated code can still appear in it: the reason `unmetAssurance` of an excluded
  candidate states the failing requirement, whose subject is the site with the printed text of
  that candidate's code (`subject`, `Plan.claimRequirement`).

No name is matched by the caller, no claim id is written for a candidate, and nothing is
cached between calls.

What is proved, for every input:

* `Offer.generate_ok`: a result is the offer that `Offer.selectFeasible` returned, with its
  record and tie rule; the offer fits, and its plan passes `Plan.check` with the code returned,
  which `Plan.toRust?` or `Plan.toWgsl?` returns by its site; the record's result of the check
  is that code; the requirements listed in the support are `Plan.requirements` for that code,
  and each lists a claim at hand that serves it, and only claims that meet `ServesSpec`.
  `Offer.generate_ok_iff`: a result exists exactly when `Offer.selectFeasible` returns an offer
  whose plan passes `Plan.check`; the conjunct on `Plan.check` adds nothing to the existence of
  the offer, since it follows from `Offer.selectFeasible_ok`.
* `mem_supportingClaims_iff_spec`: on a requirement whose ranges are well-formed
  (`Requirement.WellRanged`, which every satisfied requirement meets), the supporting claims are
  exactly the claims at hand that meet `ServesSpec`, a specification written from the fields
  of the claim and the requirement and the meaning of a range, without the library's test.
  `servesSpec_illFormed`: on a range that is not well-formed the two differ.
* `Offer.generate_error`: a refusal occurs only when `Offer.selectFeasible` returns no offer.
* `Offer.dropped_names`: the offers left out are exactly those without a feasible candidate,
  in their order; `Offer.dropReason?_eq_none_iff` and `Offer.dropReason?_refused` say what a
  reason means: an unfit offer, or a refusal that `Plan.check` states for the offer's plan.
* `Offer.generate_own_support` and `Offer.generate_foreign_claim_unused`: a claim that supports
  the requirement on the realization's claim has that realization's claim id and is about the
  text of the code returned; so when every claim at hand with that id is about another text, the
  offer is never the one returned.
* `Offer.generate_refuse` and `Offer.generate_tie`: under the default rule `refuse`, the result
  was chosen without a tie, and a tie of the selection gives a refusal.
* `Offer.generate_within`: under a hard bound `maxError ≤ t`, the realization returned states an
  error of at most `t`; `Offer.generate_best_first`: under the rule `refuse`, no other feasible
  candidate without a reason is better on the first objective. `Offer.generate_of_only`: the
  offer of the only feasible candidate without a reason, among distinct names and subjects, is
  the offer returned.

What is not proved: which offer is returned for given offers and claims (that depends on the
printer and on the sort by name, which the kernel does not evaluate here; it is pinned by
`#guard` in `Evidentc.Realization.GenerateExamples`); that the listed supporting claims are the
only ones that decide (`Requirement.Satisfied` also reads refutations and the ranges of other
claims, which the support does not list); and that an offer that passes `Plan.check` is
returned (it can still be excluded by the profile `p` or by the hard bounds, as for
`Offer.selectFeasible`). The profile `p` is taken as `Offer.selectFeasible` takes it.

The library builds this module by its globs. `Evidentc.lean` does not import it.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric TieRule)
open Selection (Candidate Decision Record)

/-- Why an offer was left out before the selection: it does not fit the need, or `Plan.check`
would refuse its plan whatever the claims (its code is not generated, or its site is not
available). -/
inductive DropReason where
  | unfit (why : FitReason)
  | refused (r : Refusal)
  deriving DecidableEq, Repr

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- The reason to leave out an offer before the selection, in the order of
`Offer.feasibleCandidate`: the fit, then the generation of its code, then its site. None for an
offer that has a feasible candidate. -/
def Offer.dropReason? (available : List Site) (name : String) (o : Offer m need conv) :
    Option DropReason :=
  match o.fit with
  | .unfit why _ => some (.unfit why)
  | .fits h =>
    match Plan.code? ⟨o.chosen, h⟩ o.lowering name with
    | .error r => some (.refused r)
    | .ok _ =>
      if available.contains o.chosen.site then none
      else some (.refused (.siteUnavailable o.chosen.site))

/-- The offers left out before the selection, by the name of their realization, each with its
reason, in the order of the offers. -/
def Offer.dropped (available : List Site) (name : String) (offers : List (Offer m need conv)) :
    List (String × DropReason) :=
  offers.filterMap fun o => (o.dropReason? available name).map (o.chosen.name, ·)

/-- The claims at hand that serve the requirement `r` as `Requirement.Satisfied` reads it: a
claim that `r` supports, at the level asked and without an assumption, such that every claim
that `r` reads over the same range is so too (`Requirement.Serves`). It filters with the
library's own test `Requirement.serves`, with the condition of `Requirement.holds`, so that it is
the same judgment as the check; `mem_supportingClaims_iff_spec` checks it against the independent
specification `ServesSpec`. -/
def supportingClaims (claims : List Assurance.Claim) (r : Assurance.Requirement) :
    List Assurance.Claim :=
  claims.filter (r.serves (fun c => r.required.ble c.status && c.carried.isEmpty) claims)

/-- **The record of a generation**: the record of the selection and the tie rule applied, as
`Offer.selectFeasible` gives them; the offers left out before the selection; the result of
`Plan.check` on the plan of the offer returned, which is always `.ok` with the code returned
(`Offer.generate_ok`: `Offer.generate` builds a record only in that branch, and the failing
branch is not reached, by `Offer.selectFeasible_ok` and `Offer.generate_of_selectFeasible`); and
each requirement that `Plan.check` checked, in its order, with the claims at hand that serve
it. -/
structure Offer.GenerationRecord where
  selection : Record
  tieRule : Option TieRule
  dropped : List (String × DropReason)
  check : Except (List Refusal) Code
  support : List (Assurance.Requirement × List Assurance.Claim)

/-- **Generated code**: the offer returned, the code that `Plan.check` returned for its plan,
and the record. -/
structure Offer.Generated (m : α → Nat) (need : Need Site α) (conv : Convention need.interface)
    where
  offer : Offer m need conv
  code : Code
  record : Offer.GenerationRecord

/-- **A refusal to generate**: the record of the selection on the feasible candidates and the
offers left out before it. It holds no code. -/
structure Offer.GenerationRefusal where
  selection : Record
  dropped : List (String × DropReason)

/-- **From the requirement to the code.** `Offer.selectFeasible` on the inputs, then
`Plan.check` on the plan of the offer returned (`Offer.check`), once; the code it returns, with
the record; otherwise a refusal with the record of the selection and the offers left out. -/
def Offer.generate (req : Request) (b : Bounds need conv) (claims : List Assurance.Claim)
    (available : List Site) (name : String) (p : Assurance.Profile) (q : Quality.Requirement)
    (offers : List (Offer m need conv)) :
    Except Offer.GenerationRefusal (Offer.Generated m need conv) :=
  let refusal : Offer.GenerationRefusal :=
    { selection := selectWith p q (Offer.feasibleCandidates req b claims available name offers),
      dropped := Offer.dropped available name offers }
  match Offer.selectFeasible req b claims available name p q offers with
  | .error _ => .error refusal
  | .ok s =>
    match s.offer.check req claims available b name with
    | some (.ok code) =>
      .ok { offer := s.offer, code,
            record := { selection := s.record, tieRule := s.tieRule,
                        dropped := Offer.dropped available name offers, check := .ok code,
                        support := (s.offer.ownRequirement req b code ::
                            req.further.map (·.requirement)).map
                          fun r => (r, supportingClaims claims r) } }
    | _ => .error refusal

variable {req : Request} {b : Bounds need conv} {claims : List Assurance.Claim}
  {available : List Site} {name : String} {p : Assurance.Profile} {q : Quality.Requirement}

/-! ## The offers left out -/

/-- **An offer is left out exactly when it has no feasible candidate.** -/
theorem Offer.dropReason?_eq_none_iff {o : Offer m need conv} :
    o.dropReason? available name = none ↔
      (o.feasibleCandidate req b claims available name).isSome := by
  obtain ⟨r, l, fit⟩ := o
  cases fit with
  | unfit why h =>
    simp [Offer.dropReason?, Offer.feasibleCandidate, Offer.toCandidate, Offer.code?]
  | fits h =>
    simp only [Offer.dropReason?, Offer.feasibleCandidate, Offer.toCandidate, Offer.code?]
    cases Plan.code? ⟨r, h⟩ l name with
    | error e => simp
    | ok code => by_cases hs : available.contains r.site = true <;> simp

/-- **What the reason `refused` means.** For an offer left out with the reason `refused r`, the
offer fits, and `Plan.check` refuses its plan, for every request, claims and bounds, with `r`
among its refusals. -/
theorem Offer.dropReason?_refused {o : Offer m need conv} {r : Refusal}
    (h : o.dropReason? available name = some (.refused r)) :
    ∃ hf : Fit need o.chosen, o.fit = .fits hf ∧ ∃ rs,
      Plan.check req claims available ⟨o.chosen, hf⟩ o.lowering b name = .error rs ∧ r ∈ rs := by
  obtain ⟨ch, l, fit⟩ := o
  cases fit with
  | unfit why _ => simp [Offer.dropReason?] at h
  | fits hf =>
    refine ⟨hf, rfl, ?_⟩
    simp only [Offer.dropReason?] at h
    unfold Plan.check
    cases hcode : Plan.code? ⟨ch, hf⟩ l name with
    | error e =>
      rw [hcode] at h
      cases h
      exact ⟨_, rfl, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
    | ok code =>
      rw [hcode] at h
      by_cases hs : available.contains ch.site = true
      · simp only [hs, ↓reduceIte, reduceCtorEq] at h
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, DropReason.refused.injEq]
          at h
        subst h
        simp only [hs, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        exact ⟨_, rfl, List.mem_cons_self ..⟩

/-- **What the reason `unfit` means.** The offer's fit decision is `unfit` with that reason, with
its proof that the realization does not fit the need. -/
theorem Offer.dropReason?_unfit {o : Offer m need conv} {why : FitReason}
    (h : o.dropReason? available name = some (.unfit why)) :
    ∃ hn : ¬ Fit need o.chosen, o.fit = .unfit why hn := by
  obtain ⟨ch, l, fit⟩ := o
  cases fit with
  | unfit why' hn =>
    simp only [Offer.dropReason?, Option.some.injEq, DropReason.unfit.injEq] at h
    subst h
    exact ⟨hn, rfl⟩
  | fits hf =>
    simp only [Offer.dropReason?] at h
    split at h
    · cases h
    · split at h <;> cases h

/-- **The offers left out are exactly those without a feasible candidate**, by name, in their
order and as many times as they are given. -/
theorem Offer.dropped_names (offers : List (Offer m need conv)) :
    (Offer.dropped available name offers).map (·.1) =
      (offers.filter fun o => (o.feasibleCandidate req b claims available name).isNone).map
        (·.chosen.name) := by
  induction offers with
  | nil => rfl
  | cons o os ih =>
    unfold Offer.dropped at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    cases hd : o.dropReason? available name with
    | none =>
      have hs := (Offer.dropReason?_eq_none_iff (req := req) (b := b) (claims := claims)).1 hd
      simp only [Option.map_none, Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none, hs,
        not_true_eq_false, ↓reduceIte]
      exact ih
    | some d =>
      have hs : (o.feasibleCandidate req b claims available name).isNone = true := by
        rw [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none]
        intro hsome
        rw [(Offer.dropReason?_eq_none_iff (req := req) (b := b) (claims := claims)).2 hsome]
          at hd
        cases hd
      simp only [Option.map_some, hs, ↓reduceIte, List.map_cons]
      exact congrArg _ ih

/-- Each entry of `Offer.dropped` is an offer of the list, by its name, with its reason. -/
theorem Offer.mem_dropped {offers : List (Offer m need conv)} {e : String × DropReason} :
    e ∈ Offer.dropped available name offers ↔
      ∃ o ∈ offers, ∃ d, o.dropReason? available name = some d ∧ e = (o.chosen.name, d) := by
  unfold Offer.dropped
  simp only [List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨o, ho, d, hd, rfl⟩
    exact ⟨o, ho, d, hd, rfl⟩
  · rintro ⟨o, ho, d, hd, rfl⟩
    exact ⟨o, ho, d, hd, rfl⟩

/-! ## The supporting claims -/

/-- A supporting claim is a claim at hand that serves the requirement, as
`Requirement.Satisfied` reads it. -/
theorem mem_supportingClaims {r : Assurance.Requirement} {k : Assurance.Claim} :
    k ∈ supportingClaims claims r ↔
      k ∈ claims ∧ r.Serves (fun c => r.required ≤ c.status ∧ c.carried = []) claims k := by
  unfold supportingClaims
  rw [List.mem_filter, Assurance.Requirement.serves_iff
    (Good := fun c => r.required ≤ c.status ∧ c.carried = []) (fun c => by
    simp only [Bool.and_eq_true, List.isEmpty_iff]
    exact Iff.rfl)]

/-- A satisfied requirement has a supporting claim. -/
theorem supportingClaims_ne_nil {r : Assurance.Requirement} (h : r.Satisfied claims) :
    supportingClaims claims r ≠ [] := by
  obtain ⟨⟨k, hk, hserve⟩, _⟩ := h
  exact List.ne_nil_of_mem (mem_supportingClaims.2 ⟨hk, hserve⟩)

/-! ## The supporting claims against an independent specification

`ServesSpec` states what it is for a claim to serve a requirement, as `Evident.Verification`
documents it, from the fields of the claim and of the requirement and from the meaning of a
range (`Domain.Holds`) only. It calls none of `Requirement.serves`, `Requirement.Serves`,
`Requirement.Supports`, `Requirement.Reads`, `Requirement.covers`, `Claim.sameRange`,
`Domain.sub`, `Domain.same`, `Status.ble` and `Claim.carried`. The two agree on every
requirement whose ranges are well-formed (`mem_supportingClaims_iff_spec`), which every
satisfied requirement is (`Requirement.WellRanged`). On a range that is not well-formed they
differ (`servesSpec_illFormed`): `Domain.sub` is a sufficient test of inclusion only. -/

/-- The status `s` reaches the level `l`, written from the diagram documented on `Status`:
every status reaches `refuted`, every status but `refuted` reaches `unknown`, `tested` and
`proven` reach `tested`, `assumed` and `proven` reach `assumed`, and only `proven` reaches
`proven`. -/
def LevelSpec : Assurance.Status → Assurance.Status → Prop
  | .refuted, _ => True
  | .unknown, s => s ≠ .refuted
  | .tested, s => s = .tested ∨ s = .proven
  | .assumed, s => s = .assumed ∨ s = .proven
  | .proven, s => s = .proven

/-- The range `stated` of a claim covers the range `asked` of a requirement: neither is given,
or both are and every input of `asked` is an input of `stated`. -/
def CoversSpec : Option Assurance.Domain → Option Assurance.Domain → Prop
  | none, none => True
  | some D, some E => ∀ x, D.Holds x → E.Holds x
  | _, _ => False

/-- Two ranges are the same: neither is given, or both are and they have the same inputs. -/
def SameRangeSpec : Option Assurance.Domain → Option Assurance.Domain → Prop
  | none, none => True
  | some D, some E => ∀ x, D.Holds x ↔ E.Holds x
  | _, _ => False

/-- The claim `c` meets what `r` asks of each record: its status reaches the level of `r`, it is
not `assumed`, and it names no assumption. -/
def GoodSpec (r : Assurance.Requirement) (c : Assurance.Claim) : Prop :=
  LevelSpec r.required c.status ∧ c.status ≠ .assumed ∧ c.assumptions = []

/-- **The claim `c` serves the requirement `r` among `claims`**, stated from the fields: `c` has
the claim id and the subject of `r`, its range covers the asked one, it meets what `r` asks, and
so does every claim of `claims` with that id and subject over the same range as `c`. -/
def ServesSpec (claims : List Assurance.Claim) (r : Assurance.Requirement)
    (c : Assurance.Claim) : Prop :=
  c.id = r.claim ∧ c.subject = r.subject ∧ CoversSpec r.domain c.domain ∧ GoodSpec r c ∧
    ∀ d ∈ claims, d.id = r.claim → d.subject = r.subject →
      SameRangeSpec d.domain c.domain → GoodSpec r d

private theorem levelSpec_iff (l s : Assurance.Status) : LevelSpec l s ↔ l ≤ s := by
  cases l <;> cases s <;> simp only [LevelSpec] <;> decide

private theorem goodSpec_iff (r : Assurance.Requirement) (c : Assurance.Claim) :
    GoodSpec r c ↔ r.required ≤ c.status ∧ c.carried = [] := by
  rw [Assurance.Claim.carried_eq_nil_iff, GoodSpec, levelSpec_iff]

private theorem coversSpec_iff {r : Assurance.Requirement} {c : Assurance.Claim}
    (hr : Assurance.Domain.wellFormedOpt r.domain = true) :
    CoversSpec r.domain c.domain ↔ r.covers c = true := by
  unfold Assurance.Requirement.covers
  cases hrd : r.domain <;> cases hcd : c.domain <;> simp only [CoversSpec, hrd] at hr ⊢ <;>
    try decide
  exact ⟨Assurance.Domain.sub_complete hr, fun h x => Assurance.Domain.sub_sound h x⟩

private theorem sameRangeSpec_iff {c d : Assurance.Claim}
    (hc : Assurance.Domain.wellFormedOpt c.domain = true)
    (hd : Assurance.Domain.wellFormedOpt d.domain = true) :
    SameRangeSpec d.domain c.domain ↔ d.sameRange c = true := by
  unfold Assurance.Claim.sameRange
  cases hdd : d.domain <;> cases hcd : c.domain <;>
    simp only [SameRangeSpec, hdd, hcd] at hc hd ⊢ <;> try decide
  exact (Assurance.Domain.same_iff_of_wellFormed hd hc).symm

/-- **The supporting claims are those that the specification names**, on well-formed ranges. -/
theorem mem_supportingClaims_iff_spec {r : Assurance.Requirement} {k : Assurance.Claim}
    (hw : r.WellRanged claims) :
    k ∈ supportingClaims claims r ↔ k ∈ claims ∧ ServesSpec claims r k := by
  rw [mem_supportingClaims]
  refine and_congr_right fun hk => ?_
  obtain ⟨hwr, hwc⟩ := hw
  simp only [Assurance.Requirement.Serves, Assurance.Requirement.Supports,
    Assurance.Requirement.Reads, ServesSpec, ← goodSpec_iff]
  constructor
  · rintro ⟨⟨⟨hid, hsub⟩, hcov⟩, hgood, hall⟩
    have hkw := hwc k hk ⟨hid, hsub⟩
    exact ⟨hid, hsub, (coversSpec_iff hwr).2 hcov, hgood, fun d hd hdi hds hsame =>
      hall d hd ⟨hdi, hds⟩ ((sameRangeSpec_iff hkw (hwc d hd ⟨hdi, hds⟩)).1 hsame)⟩
  · rintro ⟨hid, hsub, hcov, hgood, hall⟩
    have hkw := hwc k hk ⟨hid, hsub⟩
    exact ⟨⟨⟨hid, hsub⟩, (coversSpec_iff hwr).1 hcov⟩, hgood,
      fun d hd ⟨hdi, hds⟩ hsame =>
        hall d hd hdi hds ((sameRangeSpec_iff hkw (hwc d hd ⟨hdi, hds⟩)).2 hsame)⟩

/-- **The two judgments differ on a range that is not well-formed.** A requirement over the
empty range `20 ≤ x ≤ 10` and a claim over `0 ≤ x ≤ 1`: by the meaning of a range the claim
covers it (an empty range is inside every range), and `ServesSpec` holds; `Domain.sub` answers
`false`, and `supportingClaims` lists nothing. The library documents this answer as the
conservative one, and refuses such a range (`Requirement.WellRanged`). -/
theorem servesSpec_illFormed :
    let r : Assurance.Requirement :=
      { claim := "c", required := .proven, domain := some ⟨[("x", ⟨20, 10⟩)]⟩ }
    let k : Assurance.Claim :=
      { id := "c", status := .proven, evidence := "", scope := "", premises := [],
        assumptions := [], domain := some ⟨[("x", ⟨0, 1⟩)]⟩ }
    ServesSpec [k] r k ∧ supportingClaims [k] r = [] := by
  refine ⟨⟨rfl, rfl, fun x hx => ?_, ⟨rfl, by decide, rfl⟩, ?_⟩, by decide⟩
  · have := hx _ (List.mem_singleton.2 rfl)
    simp only [Assurance.Interval.Mem] at this
    omega
  · intro d hd _ _ _
    rw [List.mem_singleton.1 hd]
    exact ⟨rfl, by decide, rfl⟩

/-! ## The result -/

/-- **A result is the selected offer whose plan passes the check.** When `Offer.generate`
returns `g`: `Offer.selectFeasible` returned an offer `s`, `g.offer` is that offer, and the
record holds the record of the selection and the tie rule of `s`, and the offers left out. The
offer fits; its plan passes `Plan.check` with `g.code`, and the record's result of the check is
that code; `Plan.toRust?` or `Plan.toWgsl?` returns the function of `g.code`, by its site. The
requirements of the support are `Plan.requirements` for that code, in their order, and each
lists a claim at hand that serves it, and only such claims, each of which meets the independent
specification `ServesSpec`. -/
theorem Offer.generate_ok {offers : List (Offer m need conv)} {g : Offer.Generated m need conv}
    (h : Offer.generate req b claims available name p q offers = .ok g) :
    ∃ s, Offer.selectFeasible req b claims available name p q offers = .ok s ∧
      g.offer = s.offer ∧ g.record.selection = s.record ∧ g.record.tieRule = s.tieRule ∧
      g.record.dropped = Offer.dropped available name offers ∧ g.record.check = .ok g.code ∧
      ∃ hf : Fit need g.offer.chosen, g.offer.fit = .fits hf ∧
        Plan.check req claims available ⟨g.offer.chosen, hf⟩ g.offer.lowering b name =
          .ok g.code ∧
        g.record.support.map (·.1) =
          Plan.requirements req ⟨g.offer.chosen, hf⟩ g.offer.lowering b g.code ∧
        (∀ e ∈ g.record.support, e.2 ≠ [] ∧
          ∀ k ∈ e.2, k ∈ claims ∧
            e.1.Serves (fun c => e.1.required ≤ c.status ∧ c.carried = []) claims k ∧
            ServesSpec claims e.1 k) ∧
        match g.code with
        | .rust f =>
          Plan.toRust? req claims available ⟨g.offer.chosen, hf⟩ g.offer.lowering b name = .ok f
        | .wgsl f =>
          Plan.toWgsl? req claims available ⟨g.offer.chosen, hf⟩ g.offer.lowering b name
            = .ok f := by
  unfold Offer.generate at h
  split at h
  · cases h
  · next s hs =>
    obtain ⟨_, _, _, _, _, _, _, _, hf, code, hfit, _, _, hcr, hfur, hchk, hcheck⟩ :=
      Offer.selectFeasible_ok hs
    rw [hcheck] at h
    cases h
    refine ⟨s, hs, rfl, rfl, rfl, rfl, rfl, hf, hfit, hchk, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.map_map]
      rfl
    · intro e he
      simp only [List.mem_map, List.mem_cons] at he
      obtain ⟨r, hr, rfl⟩ := he
      have hsat : r.Satisfied claims := by
        rcases hr with rfl | hr
        · exact hcr
        · obtain ⟨f, hfu, rfl⟩ := hr
          exact hfur f hfu
      exact ⟨supportingClaims_ne_nil hsat, fun k hk =>
        ⟨(mem_supportingClaims.1 hk).1, (mem_supportingClaims.1 hk).2,
          ((mem_supportingClaims_iff_spec hsat.2.2).1 hk).2⟩⟩
    · cases code
      · unfold Plan.toRust?
        rw [hchk]
      · unfold Plan.toWgsl?
        rw [hchk]

/-- **Every offer that the feasible selection returns gives a result**, with that offer and the
code with which its plan passes `Plan.check`. -/
theorem Offer.generate_of_selectFeasible {offers : List (Offer m need conv)}
    {s : Offer.Selected m need conv}
    (hs : Offer.selectFeasible req b claims available name p q offers = .ok s) :
    ∃ g, Offer.generate req b claims available name p q offers = .ok g ∧ g.offer = s.offer := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcheck⟩ := Offer.selectFeasible_ok hs
  unfold Offer.generate
  rw [hs]
  simp only [hcheck]
  exact ⟨_, rfl, rfl⟩

/-- **A result exactly when the selected offer's plan passes the check.** `Offer.generate`
returns code exactly when `Offer.selectFeasible` returns an offer that fits and whose plan
passes `Plan.check`; the code is then the one `Plan.check` returns. -/
theorem Offer.generate_ok_iff {offers : List (Offer m need conv)} :
    (∃ g, Offer.generate req b claims available name p q offers = .ok g) ↔
      ∃ s, Offer.selectFeasible req b claims available name p q offers = .ok s ∧
        ∃ (hf : Fit need s.offer.chosen) (code : Code), s.offer.fit = .fits hf ∧
          Plan.check req claims available ⟨s.offer.chosen, hf⟩ s.offer.lowering b name = .ok code := by
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨s, hs, ho, _, _, _, _, hf, hfit, hchk, _⟩ := Offer.generate_ok h
    refine ⟨s, hs, ?_⟩
    obtain ⟨offer, code, record⟩ := g
    simp only at ho
    subst ho
    exact ⟨hf, code, hfit, hchk⟩
  · rintro ⟨s, hs, _⟩
    obtain ⟨g, hg, _⟩ := Offer.generate_of_selectFeasible hs
    exact ⟨g, hg⟩

/-- **A refusal: no offer was selected.** When `Offer.generate` refuses, the refusal holds the
record of the selection on the feasible candidates and the offers left out, and
`Offer.selectFeasible` returned no offer. -/
theorem Offer.generate_error {offers : List (Offer m need conv)} {e : Offer.GenerationRefusal}
    (h : Offer.generate req b claims available name p q offers = .error e) :
    e.selection = selectWith p q (Offer.feasibleCandidates req b claims available name offers) ∧
      e.dropped = Offer.dropped available name offers ∧
      ∀ s, Offer.selectFeasible req b claims available name p q offers ≠ .ok s := by
  have hno : ∀ s, Offer.selectFeasible req b claims available name p q offers ≠ .ok s :=
    fun s hs => by
      obtain ⟨g, hg, _⟩ := Offer.generate_of_selectFeasible hs
      rw [hg] at h
      cases h
  refine ⟨?_, ?_, hno⟩ <;>
  · unfold Offer.generate at h
    split at h
    · cases h
      rfl
    · next s hs => exact absurd hs (hno s)

/-! ## The evidence of the result -/

/-- **The support of the realization's own requirement.** The first entry of the support is the
requirement on the realization's claim about the code returned, and every claim it lists has the
realization's claim id and is about the site with the printed text of that code. -/
theorem Offer.generate_own_support {offers : List (Offer m need conv)}
    {g : Offer.Generated m need conv}
    (h : Offer.generate req b claims available name p q offers = .ok g) :
    ∃ ks, g.record.support.head? = some (g.offer.ownRequirement req b g.code, ks) ∧ ks ≠ [] ∧
      ∀ k ∈ ks, k ∈ claims ∧ k.id = g.offer.chosen.claim ∧
        k.subject = some (subject g.offer.chosen.site g.code.print) := by
  obtain ⟨s, hs, _, _, _, _, _, hf, _, _, hreq, hsup, _⟩ := Offer.generate_ok h
  cases hg : g.record.support with
  | nil => rw [hg] at hreq; cases hreq
  | cons e es =>
    rw [hg] at hreq hsup
    simp only [List.map_cons, Plan.requirements, List.cons.injEq] at hreq
    obtain ⟨hne, hks⟩ := hsup e (List.mem_cons_self ..)
    refine ⟨e.2, ?_, hne, fun k hk => ?_⟩
    · rw [List.head?_cons]
      exact congrArg some (Prod.ext hreq.1 rfl)
    · obtain ⟨hkc, _, hid, hsub, _⟩ := hks k hk
      rw [hreq.1] at hid hsub
      exact ⟨hkc, hid, hsub⟩

/-- **A claim about another text does not serve.** Let the offer `o'`, possibly of another model
or need, state the claim id of `o`, and let every claim at hand with that id be about the text of
a function `code'` at the site of `o'`, which is not the text of the code generated for `o`. Then
`o` is never the offer returned: its own requirement has no supporting claim. This is the
statement of `Offer.foreign_claim_unused` for the result of `Offer.generate`. -/
theorem Offer.generate_foreign_claim_unused {α' : Type} {m' : α' → Nat} {need' : Need Site α'}
    {conv' : Convention need'.interface} {o' : Offer m' need' conv'} {code' code : Code}
    {offers : List (Offer m need conv)} {o : Offer m need conv}
    (hc : o.code? name = some (.ok code)) (hclaim : o'.chosen.claim = o.chosen.claim)
    (hs : subject o'.chosen.site code'.print ≠ subject o.chosen.site code.print)
    (hk : ∀ k ∈ claims, k.id = o'.chosen.claim →
      k.subject = some (subject o'.chosen.site code'.print))
    {g : Offer.Generated m need conv}
    (h : Offer.generate req b claims available name p q offers = .ok g) : g.offer ≠ o := by
  intro ho
  obtain ⟨_, _, _, _, _, _, _, hf, hfit, hchk, _⟩ := Offer.generate_ok h
  obtain ⟨ks, _, hne, hks⟩ := Offer.generate_own_support h
  obtain ⟨k, hkm⟩ := List.exists_mem_of_ne_nil ks hne
  obtain ⟨hkc, hid, hsub⟩ := hks k hkm
  obtain ⟨offer, gcode, record⟩ := g
  simp only at ho hf hfit hchk hid hsub
  subst ho
  have hcode : offer.code? name = some (.ok gcode) := by
    unfold Offer.code?
    rw [hfit]
    exact congrArg some (Plan.check_ok_iff.1 hchk).1
  rw [hc] at hcode
  cases hcode
  exact hs (Option.some.inj ((hk k hkc (hid.trans hclaim.symm)).symm.trans hsub))

/-! ## Ties -/

/-- **Under the default, a result was chosen without a tie.** Under the rule `refuse`, the
selection's decision is `chosen` with the name of the offer returned, and no tie rule was
applied. -/
theorem Offer.generate_refuse {offers : List (Offer m need conv)}
    {g : Offer.Generated m need conv} (ht : q.tie = .refuse)
    (h : Offer.generate req b claims available name p q offers = .ok g) :
    g.record.tieRule = none ∧ ∃ d, g.record.selection.decision = .chosen g.offer.chosen.name d := by
  obtain ⟨s, hs, ho, hsel, htie, _⟩ := Offer.generate_ok h
  rw [hsel, htie, ho]
  exact Offer.selectFeasible_refuse ht hs

/-- **A tie refuses.** When the selection on the feasible candidates ends in a tie, nothing is
generated, and the refusal records the tie. Under the rule `refuse`, the decision of the
selection is never a broken tie (`selectWith_tie_not_broken`). -/
theorem Offer.generate_tie {offers : List (Offer m need conv)} {names : List String}
    (hd : (selectWith p q (Offer.feasibleCandidates req b claims available name offers)).decision
      = .tie names) :
    ∃ e, Offer.generate req b claims available name p q offers = .error e ∧
      e.selection.decision = .tie names := by
  have hsf : Offer.selectFeasible req b claims available name p q offers = .error (.tie names) := by
    unfold Offer.selectFeasible
    rw [hd]
  unfold Offer.generate
  rw [hsf]
  exact ⟨_, rfl, hd⟩

/-! ## Tolerance and cost -/

/-- The value of the bound of the error, read from a feasible candidate. -/
private theorem Offer.feasible_maxError {o : Offer m need conv} {c : Candidate}
    (hc : o.feasibleCandidate req b claims available name = some c) :
    (c.facts p).value? Metrics.maxError = some (errorBound o.chosen.accuracy) := by
  obtain ⟨_, _, _, _, _, _, _, _, hv, _⟩ := Offer.feasibleCandidate_spec hc
  simp [Selection.Facts.value?, Candidate.facts, hv, Offer.values]

/-- **Within the tolerance.** Under a hard bound `maxError ≤ t`, the realization returned states
an error of at most `t` (`errorBound`; for `t = 0` it is exact on every input, by
`errorBound_holds`). -/
theorem Offer.generate_within {offers : List (Offer m need conv)} {t : Nat}
    {g : Offer.Generated m need conv} (hb : { metric := Metrics.maxError, limit := t } ∈ q.hard)
    (h : Offer.generate req b claims available name p q offers = .ok g) :
    errorBound g.offer.chosen.accuracy ≤ t := by
  obtain ⟨s, hs, ho, _⟩ := Offer.generate_ok h
  obtain ⟨_, _, c, hc, _, _, he, _⟩ := Offer.selectFeasible_ok hs
  obtain ⟨v, hv, hadm⟩ := (Candidate.meets_of_exclusions_nil he).2.1 _ hb
  rw [Offer.feasible_maxError hc] at hv
  cases hv
  rw [ho]
  simpa [Quality.Bound.admits, Metrics.maxError] using hadm

/-- **Best on the first objective.** Under the rule `refuse`, no other feasible candidate without
a reason to exclude it is better than the result's on the first objective: each has a value for
it that is not better, or the same facts. -/
theorem Offer.generate_best_first {offers : List (Offer m need conv)} {mt : Metric}
    {ms : List Metric} {g : Offer.Generated m need conv} (ht : q.tie = .refuse)
    (hq : q.objectives = mt :: ms)
    (h : Offer.generate req b claims available name p q offers = .ok g) :
    ∃ c, g.offer.feasibleCandidate req b claims available name = some c ∧
      ∀ c' ∈ Offer.feasibleCandidates req b claims available name offers,
        exclusions q (c'.facts p) = [] →
          c'.facts p = c.facts p ∨ AtLeastAsGood mt (c.facts p) (c'.facts p) := by
  obtain ⟨s, hs, ho, hsel, _⟩ := Offer.generate_ok h
  obtain ⟨_, hrec, c, hc, hn, _, _, _⟩ := Offer.selectFeasible_ok hs
  obtain ⟨_, d, hd⟩ := Offer.generate_refuse ht h
  rw [hsel, hrec, ho] at hd
  obtain ⟨c0, hc0, hn0, _, hbest⟩ := selectWith_chosen_best_first hq hd
  have hnd := Offer.feasible_names_nodup hd fun _ => Decision.noConfusion
  have hcm : c ∈ Offer.feasibleCandidates req b claims available name offers :=
    List.mem_filterMap.2 ⟨s.offer, (Offer.selectFeasible_ok hs).1, hc⟩
  obtain rfl := eq_of_map_nodup hnd hc0 hcm (hn0.trans hn.symm)
  rw [ho]
  exact ⟨c0, hc, hbest⟩

/-- **The only admissible offer is the result.** When the feasible candidates have distinct names
and distinct subjects, and the feasible candidate of `o` is the only one without a reason to
exclude it, `Offer.generate` returns code from `o` itself, chosen without a tie. -/
theorem Offer.generate_of_only {offers : List (Offer m need conv)} {o : Offer m need conv}
    {c : Candidate} (ho : o ∈ offers)
    (hc : o.feasibleCandidate req b claims available name = some c)
    (hn : ((Offer.feasibleCandidates req b claims available name offers).map (·.name)).Nodup)
    (hsub : ((Offer.feasibleCandidates req b claims available name offers).map (·.subject)).Nodup)
    (he : exclusions q (c.facts p) = [])
    (hother : ∀ c' ∈ Offer.feasibleCandidates req b claims available name offers, c' ≠ c →
      exclusions q (c'.facts p) ≠ []) :
    ∃ g, Offer.generate req b claims available name p q offers = .ok g ∧
      g.offer = o ∧ g.record.tieRule = none := by
  have hd := selectWith_chosen_of_only hn hsub (List.mem_filterMap.2 ⟨o, ho, hc⟩) he hother
  obtain ⟨s, hs, hname, htie⟩ := Offer.selectFeasible_of_chosen hd
  obtain ⟨g, hg, hgo⟩ := Offer.generate_of_selectFeasible hs
  obtain ⟨hsm, _, c', hc', hn', _⟩ := Offer.selectFeasible_ok hs
  obtain ⟨s', hs', _, _, htie', _⟩ := Offer.generate_ok hg
  rw [hs] at hs'
  cases hs'
  have heq : s.offer = o :=
    Offer.eq_of_feasible_name (f := Offer.feasibleCandidate req b claims available name) hn hsm ho
      hc' hc (hn'.trans hname)
  exact ⟨g, hg, hgo.trans heq, by rw [htie', htie]⟩

end Evidentc.Realization
