import Evidentc.Realization.Generate

/-!
# Generation under a caller's profile of levels

**Research prototype under a provisional assumption.** This module is not a decision of the
shared policy (Q-p) and does not change `Offer.generate`, which still refuses a non-empty
profile. It tries one design: a profile of levels, applied to each offer as further requirements
about that offer's own code. The assumption, until the maintainer decides:

* a requirement of the profile is accepted only if its level is `proven` or `tested`, its claim
  id is not the code link's (`codeLinkClaim`), it states a domain, and it states no subject
  (`Offer.profileAccepted`);
* any other requirement refuses the whole generation, naming every such requirement
  (`ProfiledRefusal.unsupported`, `generateProfiled_unsupported`).

`Offer.generateProfiled input`:

1. refuses when the profile has an unsupported requirement;
2. collects the offers of the input as `Offer.generate` does, and refuses their collisions;
3. for each offer, before the selection: when the domain of a requirement is not shown by
   `Domain.sub` to contain the input range the offer is used over (the range of its lowering
   over the bounds of the input, as the code link asks), the offer is dropped as
   `profileDomain`, naming the first such requirement; an undecided inclusion drops too, since
   unknown is not met (`Offer.profileCovers`). Then, for an offer whose code is printed, the
   profile retargeted to the subject of that code (`Offer.retargetTo`: the site and the printed
   text; the domain as stated) is checked, and an offer that does not meet it is dropped, with
   the failing requirements reported by reference (`Offer.profileDrops`);
4. runs `Offer.generate` on the kept offers with the empty profile;
5. passes the retargeted profile to `Plan.check` through the request (`Offer.requestFor`), as
   further requirements after those of the caller, and returns the code that check returns
   (`Offer.profiledCode`). The check passes for the offer chosen (`profiled_check_ok`).

**What is proved.** `generateProfiled_profile`: every result, a refusal included, carries the
input profile. `generateProfiled_ok`: on success every requirement of the profile, retargeted to
the code returned, is satisfied by the claims, is in the record of the profile's support
(`profileSupport`, whose origin is the profile), and is among the requirements that `Plan.check`
checked to return that code; its domain contains the range the offer chosen is used over.
`generateProfiled_unsupported`: an unsupported requirement refuses,
and the refusal names it. `generateProfiled_empty`: with the empty profile the result is that of
`Offer.generate`. `generateProfiled_perm`: the order of the offers does not change the result.

**Not stated.** A profile requirement that states a subject is refused until that is decided
(Q7); the domain is taken as stated, not replaced by the offer's range, and must contain it
(Q1). Allowed and forbidden
assumptions and sites cannot be stated in a plain profile and are not handled.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-! ## Which requirements are accepted -/

/-- **A requirement of the profile is accepted** when its level is `proven` or `tested`, its
claim id is not the code link's, it states a domain, and it states no subject (provisional
assumption). -/
def Offer.profileAccepted (r : Assurance.Requirement) : Bool :=
  (r.required == .proven || r.required == .tested) && r.claim != codeLinkClaim &&
    r.domain.isSome && r.subject.isNone

/-- The requirements of a profile that are not accepted, in order. -/
def Offer.unsupportedOf (p : Assurance.Profile) : Assurance.Profile :=
  p.filter fun r => !Offer.profileAccepted r

/-! ## The profile for an offer -/

/-- A requirement retargeted to the subject of the code `code` of the offer `o`: the site and
the printed text; the claim id, the level and the domain as stated. -/
def Offer.retargetTo (o : Offer m need conv) (code : Code) (r : Assurance.Requirement) :
    Assurance.Requirement :=
  { r with subject := some (subject o.site code.print) }

/-- The profile of the input, retargeted to the code `code` of the offer `o`. -/
def Offer.profileFor (input : GenerationInput m need conv) (o : Offer m need conv)
    (code : Code) : Assurance.Profile :=
  input.profile.map (o.retargetTo code)

/-- A requirement at level `proven` or `tested`, as a further requirement. -/
def Offer.asFurther (r : Assurance.Requirement) : Option Further :=
  match h : r.required with
  | .proven => some ⟨r, .proven, h⟩
  | .tested => some ⟨r, .tested, h⟩
  | _ => none

/-- **The request for an offer**: the request of the input, with the profile retargeted to the
code of the offer after the further requirements of the caller. -/
def Offer.requestFor (input : GenerationInput m need conv) (o : Offer m need conv)
    (code : Code) : Request :=
  { input.request with
    further := input.request.further ++ (Offer.profileFor input o code).filterMap Offer.asFurther }

/-- The input range the offer `o` is used over: the range of its lowering over the bounds of the
input, as the code link asks. -/
def Offer.usedRange (input : GenerationInput m need conv) (o : Offer m need conv) :
    Assurance.Domain :=
  o.lowering.range input.range.bounds.intervals

/-- Whether the domain of `r` is shown by `Domain.sub` to contain the range `used`. Without a
domain, or when the inclusion is not shown, it is not. -/
def Offer.profileCovers (used : Assurance.Domain) (r : Assurance.Requirement) : Bool :=
  match r.domain with
  | some d => used.sub d
  | none => false

/-- Why the profile drops an offer: a requirement whose domain is not shown to contain the range
the offer is used over (`profileDomain`, the first such); or, when its code is printed, the
profile retargeted to it is not met. An offer whose code is not printed and whose range is
covered is left to the selection, which drops it. -/
def Offer.profileDrop? (input : GenerationInput m need conv) (o : Offer m need conv) :
    Option DropReason :=
  match input.profile.find? fun r => !Offer.profileCovers (Offer.usedRange input o) r with
  | some r => some (.profileDomain r)
  | none =>
    match o.code? input.name with
    | .error _ => none
    | .ok code =>
      match Assurance.check input.claims (Offer.profileFor input o code) with
      | .met => none
      | .unmet failing => some (.unmetAssurance failing)

/-- The offers the profile keeps, in order. -/
def Offer.profileKept (input : GenerationInput m need conv) : List (Offer m need conv) :=
  input.offers.filter fun o => (Offer.profileDrop? input o).isNone

/-- The offers the profile drops, with why, in the order of their keys. -/
def Offer.profileDrops (input : GenerationInput m need conv) : List (CandidateId × DropReason) :=
  sortDrops (input.offers.filterMap fun o => (Offer.profileDrop? input o).map (o.candidateId, ·))

/-- The input on which `Offer.generate` runs: the empty profile and the kept offers. -/
def Offer.baseInput (input : GenerationInput m need conv) : GenerationInput m need conv :=
  { input with profile := [], offers := Offer.profileKept input }

/-! ## The result -/

/-- A generation under a profile: the generation on the kept offers, the code that `Plan.check`
returned with the profile in the request, the input profile, each requirement of the profile
retargeted to the code with the claims that serve it, and the offers the profile dropped, by
reference. -/
structure Offer.ProfiledGenerated (m : α → Nat) (need : Need Site α)
    (conv : Convention need.interface) where
  generated : Offer.Generated m need conv
  code : Code
  profile : Assurance.Profile
  profileSupport : List (Assurance.Requirement × List Assurance.Claim)
  profileDropped : List (CandidateId × DropReason)

/-- A refusal under a profile, with the input profile: unsupported requirements, named; or a
refusal of the generation, with the offers the profile dropped. -/
inductive Offer.ProfiledRefusal where
  | unsupported (profile : Assurance.Profile) (requirements : Assurance.Profile)
  | refusal (profile : Assurance.Profile) (e : Offer.GenerationRefusal)
      (profileDropped : List (CandidateId × DropReason))

/-- The profile a refusal carries. -/
def Offer.ProfiledRefusal.profile : Offer.ProfiledRefusal → Assurance.Profile
  | .unsupported p _ => p
  | .refusal p _ _ => p

variable {input : GenerationInput m need conv}

/-- An offer the profile keeps, whose code is `code`, meets the profile retargeted to it. -/
theorem Offer.profileKept_met {o : Offer m need conv} {code : Code}
    (ho : o ∈ Offer.profileKept input) (hc : o.code? input.name = .ok code) :
    Assurance.check input.claims (Offer.profileFor input o code) = .met := by
  have hn := (List.mem_filter.1 ho).2
  unfold Offer.profileDrop? at hn
  split at hn
  · simp at hn
  rw [hc] at hn
  simp only at hn
  revert hn
  cases Assurance.check input.claims (Offer.profileFor input o code) with
  | met => intro; rfl
  | unmet _ => intro hn; cases hn

/-- **An offer the profile keeps is used over a range that every requirement's domain is shown to
contain.** -/
theorem Offer.profileKept_covers {o : Offer m need conv} (ho : o ∈ Offer.profileKept input) :
    ∀ r ∈ input.profile, Offer.profileCovers (Offer.usedRange input o) r = true := by
  have hn := (List.mem_filter.1 ho).2
  unfold Offer.profileDrop? at hn
  split at hn
  · simp at hn
  · next hf =>
    intro r hr
    have := List.find?_eq_none.1 hf r hr
    simpa using this

/-- Every requirement at level `proven` or `tested` is kept as a further requirement, as it
is. -/
theorem Offer.asFurther_requirement {r : Assurance.Requirement}
    (h : r.required = .proven ∨ r.required = .tested) :
    ∃ f, Offer.asFurther r = some f ∧ f.requirement = r := by
  unfold Offer.asFurther
  rcases h with h | h <;> split <;> simp_all

/-- The requirements of the further requirements built by `asFurther`. -/
private theorem filterMap_asFurther {p : Assurance.Profile} :
    ∀ x ∈ (p.filterMap Offer.asFurther).map (·.requirement), x ∈ p := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  obtain ⟨r, hr, hfr⟩ := List.mem_filterMap.1 hf
  unfold Offer.asFurther at hfr
  split at hfr <;> cases hfr <;> exact hr

/-- The offer that the generation on the kept offers chose is kept by the profile. -/
theorem Offer.chosen_kept {g : Offer.Generated m need conv}
    (hg : Offer.generate (Offer.baseInput input) = .ok g) :
    g.chosen.offer ∈ Offer.profileKept input := by
  obtain ⟨os, s, -, hs, hc, -⟩ := Offer.generate_ok hg
  have hmem := (Offer.selectFeasible_ok hs).2.1
  have he := Offer.collect_ok_eq os.collected
  rw [he] at hmem
  rw [hc]
  exact hmem

/-- **The check under the profile passes** for the offer that the generation on the kept
offers chose: `Plan.check`, with the profile retargeted to its code in the request, returns
that code. -/
theorem profiled_check_ok {g : Offer.Generated m need conv}
    (hg : Offer.generate (Offer.baseInput input) = .ok g) :
    Plan.check (Offer.requestFor input g.chosen.offer g.code) input.claims input.available
      g.chosen.plan g.chosen.offer.lowering input.range.bounds input.name = .ok g.code := by
  obtain ⟨os, s, -, hs, hc, hcode, -, hck, -⟩ := Offer.generate_ok hg
  obtain ⟨hpc, hsite, hmet⟩ := Plan.check_ok_iff.1 hck
  have hmem := (Offer.selectFeasible_ok hs).2.1
  have hkept : s.chosen.offer ∈ Offer.profileKept input := by
    have he := Offer.collect_ok_eq os.collected
    rw [he] at hmem
    exact hmem
  have hv := (Offer.feasible?_ok (Offer.mem_feasibleOffers.1 (Offer.selectFeasible_ok hs).1).2).2
  have hpm := Offer.profileKept_met hkept hv.2.2.2.1
  rw [← hcode] at hpm
  rw [← hc] at hpm
  refine Plan.check_ok_iff.2 ⟨hpc, hsite, Assurance.check_met_iff.2 fun r hr => ?_⟩
  have hall := Assurance.check_met_iff.1 hmet
  simp only [Plan.requirements, Offer.requestFor, List.map_append, List.mem_cons,
    List.mem_append] at hr
  rcases hr with rfl | hr | hr
  · exact hall _ (List.mem_cons_self ..)
  · exact hall _ (List.mem_cons_of_mem _ hr)
  · exact Assurance.check_met_iff.1 hpm r (filterMap_asFurther r hr)

/-- **The code that `Plan.check` returns under the profile** for the offer chosen; the check
passes (`hc`), so its error branch does not occur. -/
def Offer.profiledCode (input : GenerationInput m need conv) (g : Offer.Generated m need conv)
    (hc : Plan.check (Offer.requestFor input g.chosen.offer g.code) input.claims input.available
      g.chosen.plan g.chosen.offer.lowering input.range.bounds input.name = .ok g.code) : Code :=
  match hp : Plan.check (Offer.requestFor input g.chosen.offer g.code) input.claims
      input.available g.chosen.plan g.chosen.offer.lowering input.range.bounds input.name with
  | .ok code => code
  | .error _ => absurd (hp.symm.trans hc) (fun h => nomatch h)

theorem Offer.profiledCode_eq {g : Offer.Generated m need conv} (hc) :
    Offer.profiledCode input g hc = g.code := by
  unfold Offer.profiledCode
  split
  · next code hp => rw [hc] at hp; cases hp; rfl
  · next rs hp => rw [hc] at hp; cases hp

/-- **Generation under a profile of levels** (research prototype). -/
def Offer.generateProfiled (input : GenerationInput m need conv) :
    Except Offer.ProfiledRefusal (Offer.ProfiledGenerated m need conv) :=
  match Offer.unsupportedOf input.profile with
  | _ :: _ => .error (.unsupported input.profile (Offer.unsupportedOf input.profile))
  | [] =>
    match Offer.collect input.offers with
    | .error cs => .error (.refusal input.profile (.collisions (sortCollisions cs)) [])
    | .ok _ =>
      match hg : Offer.generate (Offer.baseInput input) with
      | .error e => .error (.refusal input.profile e (Offer.reportDrops (Offer.profileDrops input)))
      | .ok g =>
        let code := Offer.profiledCode input g (profiled_check_ok hg)
        .ok ⟨g, code, input.profile,
          (Offer.profileFor input g.chosen.offer code).map
            fun r => (r, supportingClaims input.claims r),
          Offer.reportDrops (Offer.profileDrops input)⟩

/-! ## What is proved -/

/-- The result of a generation under a supported profile whose offers collect. -/
private theorem generateProfiled_eq (hu : Offer.unsupportedOf input.profile = [])
    {os : List (Offer m need conv)} (hos : Offer.collect input.offers = .ok os) :
    Offer.generateProfiled input =
      match Offer.generate (Offer.baseInput input) with
      | .error e => .error (.refusal input.profile e (Offer.reportDrops (Offer.profileDrops input)))
      | .ok g => .ok ⟨g, g.code, input.profile,
          (Offer.profileFor input g.chosen.offer g.code).map
            fun r => (r, supportingClaims input.claims r),
          Offer.reportDrops (Offer.profileDrops input)⟩ := by
  unfold Offer.generateProfiled
  rw [hu, hos]
  simp only
  split
  · next e he => simp only [he]
  · next g hg => simp only [hg, Offer.profiledCode_eq]

/-- **Every result carries the input profile**, a refusal as well as a success. -/
theorem generateProfiled_profile :
    (∀ r, Offer.generateProfiled input = .ok r → r.profile = input.profile) ∧
      ∀ e, Offer.generateProfiled input = .error e → e.profile = input.profile := by
  unfold Offer.generateProfiled
  constructor
  · intro r h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl
  · intro e h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h

/-- **An unsupported requirement refuses, and the refusal names it.** -/
theorem generateProfiled_unsupported {r : Assurance.Requirement} (hr : r ∈ input.profile)
    (hn : Offer.profileAccepted r = false) :
    ∃ rs, Offer.generateProfiled input = .error (.unsupported input.profile rs) ∧ r ∈ rs := by
  have hm : r ∈ Offer.unsupportedOf input.profile := List.mem_filter.2 ⟨hr, by simp [hn]⟩
  refine ⟨Offer.unsupportedOf input.profile, ?_, hm⟩
  unfold Offer.generateProfiled
  split
  · rfl
  · next h => rw [h] at hm; cases hm

/-- **On success, every requirement of the profile is met, recorded and checked**: retargeted to
the code returned, it is satisfied by the claims, it is in the support of the profile with the
claims that serve it, and it is among the requirements that `Plan.check`, with the profile in the
request, checked to return that code. Its subject is that of the code returned, at the site of the
offer chosen, and its domain is shown by `Domain.sub` to contain the range that offer is used
over (so, by `Domain.sub_sound`, every input of that range is in it). -/
theorem generateProfiled_ok {g : Offer.ProfiledGenerated m need conv}
    (h : Offer.generateProfiled input = .ok g) :
    g.profile = input.profile ∧ g.code = g.generated.code ∧
      Plan.check (Offer.requestFor input g.generated.chosen.offer g.code) input.claims
        input.available g.generated.chosen.plan g.generated.chosen.offer.lowering
        input.range.bounds input.name = .ok g.code ∧
      ∀ r ∈ input.profile,
        let r' := g.generated.chosen.offer.retargetTo g.code r
        r'.subject = some (subject g.generated.chosen.offer.site g.code.print) ∧
        (∃ d, r.domain = some d ∧
          (Offer.usedRange input g.generated.chosen.offer).sub d = true) ∧
        r'.Satisfied input.claims ∧
        (r', supportingClaims input.claims r') ∈ g.profileSupport ∧
        r' ∈ Plan.requirements (Offer.requestFor input g.generated.chosen.offer g.code)
          g.generated.chosen.plan g.generated.chosen.offer.lowering input.range.bounds g.code := by
  have hu : Offer.unsupportedOf input.profile = [] := by
    unfold Offer.generateProfiled at h
    split at h
    · cases h
    · assumption
  obtain ⟨os, hos⟩ : ∃ os, Offer.collect input.offers = .ok os := by
    unfold Offer.generateProfiled at h
    rw [hu] at h
    simp only at h
    split at h
    · cases h
    · next os hos => exact ⟨os, hos⟩
  rw [generateProfiled_eq hu hos] at h
  split at h
  · cases h
  · next g0 hg =>
    cases h
    have hck := profiled_check_ok hg
    refine ⟨rfl, rfl, hck, fun r hr => ?_⟩
    have hacc : Offer.profileAccepted r = true := by
      have : r ∉ Offer.unsupportedOf input.profile := by rw [hu]; simp
      simpa [Offer.unsupportedOf, hr] using this
    have hlev : r.required = .proven ∨ r.required = .tested := by
      simp only [Offer.profileAccepted, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hacc
      exact hacc.1.1.1
    have hmem : g0.chosen.offer.retargetTo g0.code r ∈
        Offer.profileFor input g0.chosen.offer g0.code :=
      List.mem_map_of_mem hr
    have hreq : g0.chosen.offer.retargetTo g0.code r ∈ Plan.requirements
        (Offer.requestFor input g0.chosen.offer g0.code) g0.chosen.plan g0.chosen.offer.lowering
        input.range.bounds g0.code := by
      obtain ⟨f, hf, hfr⟩ := Offer.asFurther_requirement (r := g0.chosen.offer.retargetTo g0.code r)
        (by simpa [Offer.retargetTo] using hlev)
      simp only [Plan.requirements, Offer.requestFor, List.map_append, List.mem_cons,
        List.mem_append]
      exact .inr (.inr (List.mem_map.2 ⟨f, List.mem_filterMap.2 ⟨_, hmem, hf⟩, hfr⟩))
    obtain ⟨-, -, hmet⟩ := Plan.check_ok_iff.1 hck
    have hcov := Offer.profileKept_covers (Offer.chosen_kept hg) r hr
    have hdom : ∃ d, r.domain = some d ∧
        (Offer.usedRange input g0.chosen.offer).sub d = true := by
      unfold Offer.profileCovers at hcov
      split at hcov
      · next d hd => exact ⟨d, hd, hcov⟩
      · cases hcov
    exact ⟨rfl, hdom, Assurance.check_met_iff.1 hmet _ hreq, List.mem_map_of_mem hmem, hreq⟩

/-- With the empty profile the check does not drop an offer. -/
private theorem profileDrop?_nil (hp : input.profile = []) (o : Offer m need conv) :
    Offer.profileDrop? input o = none := by
  unfold Offer.profileDrop?
  rw [hp]
  simp only [List.find?_nil]
  split
  · rfl
  · simp only [Offer.profileFor, hp, List.map_nil]
    rfl

/-- **With the empty profile, the result is that of `Offer.generate`**: the same refusal, with
no offer dropped by the profile, or the same generation with the same code and no profile
support. -/
theorem generateProfiled_empty (hp : input.profile = []) :
    Offer.generateProfiled input =
      match Offer.generate input with
      | .error e => .error (.refusal [] e [])
      | .ok g => .ok ⟨g, g.code, [], [], []⟩ := by
  have hu : Offer.unsupportedOf input.profile = [] := by rw [hp]; rfl
  have hkept : Offer.profileKept input = input.offers :=
    List.filter_eq_self.2 fun o _ => by simp [profileDrop?_nil hp]
  have hdrops : Offer.profileDrops input = [] := by
    unfold Offer.profileDrops
    rw [List.filterMap_eq_nil_iff.2 fun o _ => by simp [profileDrop?_nil hp]]
    simp [sortDrops]
  have hbase : Offer.baseInput input = input := by
    unfold Offer.baseInput
    rw [hkept, ← hp]
  cases hos : Offer.collect input.offers with
  | error cs =>
    unfold Offer.generateProfiled
    rw [hu, hos, (Offer.generate_collision hp hos).1, hp]
  | ok os =>
    rw [generateProfiled_eq hu hos, hbase, hdrops, hp]
    cases Offer.generate input with
    | error e => rfl
    | ok g => simp [Offer.profileFor, hp, Offer.reportDrops]

private theorem generateProfiled_of_unsupported {u : Assurance.Requirement}
    {us : Assurance.Profile} (hu : Offer.unsupportedOf input.profile = u :: us) :
    Offer.generateProfiled input = .error (.unsupported input.profile (u :: us)) := by
  unfold Offer.generateProfiled
  rw [hu]

private theorem generateProfiled_of_collision (hu : Offer.unsupportedOf input.profile = [])
    {cs : List Collision} (hos : Offer.collect input.offers = .error cs) :
    Offer.generateProfiled input =
      .error (.refusal input.profile (.collisions (sortCollisions cs)) []) := by
  unfold Offer.generateProfiled
  rw [hu, hos]

/-- The keys of drops are a sublist of the keys of the offers. -/
private theorem drops_keys_sublist (d : Offer m need conv → Option DropReason) :
    ∀ l : List (Offer m need conv),
      ((l.filterMap fun o => (d o).map (o.candidateId, ·)).map (·.1)).Sublist
        (l.map Offer.candidateId)
  | [] => List.Sublist.slnil
  | o :: l => by
    have ih := drops_keys_sublist d l
    cases h : d o with
    | none => simp only [List.filterMap_cons, h, Option.map_none, List.map_cons]; exact ih.cons _
    | some r =>
      simp only [List.filterMap_cons, h, Option.map_some, List.map_cons]
      exact ih.cons_cons _

/-- **The order of the offers does not change the result** under a profile. -/
theorem generateProfiled_perm {offers' : List (Offer m need conv)}
    (hp : input.offers.Perm offers') :
    Offer.generateProfiled { input with offers := offers' } = Offer.generateProfiled input := by
  let input' : GenerationInput m need conv := { input with offers := offers' }
  cases hu : Offer.unsupportedOf input.profile with
  | cons u us =>
    rw [generateProfiled_of_unsupported (input := input') hu, generateProfiled_of_unsupported hu]
  | nil =>
    have hbase := Offer.generate_perm (input := { input with profile := [] }) hp
    cases hos : Offer.collect input.offers with
    | error cs =>
      obtain ⟨cs', hos'⟩ : ∃ cs', Offer.collect offers' = .error cs' :=
        Offer.collect_error_iff.2 fun hn =>
          Offer.collect_error_iff.1 ⟨cs, hos⟩ ((hp.map _).nodup_iff.2 hn)
      have h1 := (Offer.generate_collision (input := { input with profile := [] }) rfl hos).1
      have h2 := (Offer.generate_collision
        (input := { input with profile := [], offers := offers' }) rfl hos').1
      have heq := h2.symm.trans (hbase.trans h1)
      simp only [Except.error.injEq, Offer.GenerationRefusal.collisions.injEq] at heq
      rw [generateProfiled_of_collision (input := input') hu hos',
        generateProfiled_of_collision hu hos, heq]
    | ok os =>
      obtain ⟨rfl, hn⟩ := Offer.collect_ok_iff.1 hos
      have hos' : Offer.collect offers' = .ok offers' :=
        Offer.collect_of_nodup ((hp.map _).nodup_iff.1 hn)
      have hkept : (Offer.profileKept input).Perm (Offer.profileKept input') := hp.filter _
      have hgen :
          Offer.generate (Offer.baseInput input') = Offer.generate (Offer.baseInput input) :=
        Offer.generate_perm (input := Offer.baseInput input) hkept
      have hdrops : Offer.profileDrops input' = Offer.profileDrops input := by
        unfold Offer.profileDrops
        exact sortDrops_perm ((hp.filterMap _).symm)
          ((drops_keys_sublist _ offers').nodup ((hp.map _).nodup_iff.1 hn))
      rw [generateProfiled_eq (input := input') hu hos', generateProfiled_eq hu hos, hgen, hdrops]
      rfl

end Evidentc.Realization
