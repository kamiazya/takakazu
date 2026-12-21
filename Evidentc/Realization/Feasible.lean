import Evidentc.Realization.Offer

/-!
# A selection among the offers that can pass the check

`Offer.select` (`Evidentc.Realization.Offer`) chooses among candidates derived from offers,
and leaves to `Plan.check` the site of the chosen offer and the further requirements of the
request: a chosen offer can still be refused there (`Offer.select_ok`). This module chooses
only among offers whose plan can pass `Plan.check`, in this order:

1. the candidates are derived from the realizations (`Offer.toCandidate`);
2. an offer whose fit decision is `unfit` gives no candidate (its `FitDecision`: the domain,
   the accuracy or the site of the need), and neither does an offer whose code is not
   generated;
3. an offer whose site is not among the available ones gives no candidate
   (`Offer.feasibleCandidate`). Such an offer is left out before the selection: it is in
   neither the candidates considered nor the excluded ones of the record, and no reason is
   recorded for it. The product has no model of capabilities other than the site, and none is
   added;
4. the own requirements of the candidate are the plan's requirements (`Plan.requirements`):
   the requirement on the realization's claim about the generated code, then the further
   requirements of the request, each as written, as `Plan.check` passes them;
5. `selectWith` excludes every candidate whose claims do not meet them (its assurance step),
   with the hard constraints and the profile of the caller, and the candidates left are the
   feasible set;
6. it compares those by the objectives, in their order;
7. a tie is broken only by the requirement's rule `leastName`, among the tied candidates only;
   under the default `refuse` a tie is refused;
8. `Offer.selectFeasible` returns the offer whose candidate was chosen, the record of the
   selection and the tie rule that was applied, if any (`Offer.Selected`);
9. `Plan.check` is still the step that returns code (`Offer.check`);
10. and the code is that of `Plan.code?` for the chosen plan.

What is proved (`Offer.selectFeasible_ok`): the offer returned is one of the offers, its
derived candidate is the one chosen or the one the tie rule chose, it fits, its code is
generated, its site is available, the claims meet its own requirement and every further
requirement, and its plan passes `Plan.check` with that code, with the same claims as the
selection. A tie is broken only under the rule `leastName`, never under `refuse`, and the offer
then is the least-named among the tied candidates, each of which passes `Plan.check`
(`Offer.selectFeasible_tieBroken`). The result does not depend on the order of the offers
(`Offer.selectFeasible_perm`). A candidate is feasible exactly when its plan passes the check,
before the caller's profile and hard constraints (`Offer.feasible_iff_check`). Only this
direction is shown for the selection: an offer that passes `Plan.check` can still be excluded
by the caller's profile `p` or hard constraints.

**The further requirements are the same for every offer.** They are passed as written, with
one list of claims, so they hold for every offer or for none: when one does not hold, no offer
is returned (`Offer.selectFeasible_further`). An offer cannot be the only one that fails a
further requirement.

The profile `p` and the quality requirement `q` are the caller's, as for `Offer.select`. `p` is
asked in addition to the own requirements, each of its requirements that states no subject about
the candidate's own subject (`Candidate.profile`); it is not where the request's further
requirements go. Passing `req.further` in `p` as well asks them twice, once as written and once
retargeted, and can refuse an offer whose plan passes `Plan.check`. The
order of the reasons in the record of an excluded candidate is that of `selectWith`.

The library builds this module by its globs. `Evidentc.lean` does not import it.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric TieRule)
open Selection (Candidate Decision Record)

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- **The candidate of an offer that can pass the check**: the derived candidate
(`Offer.toCandidate`) when its site is available, with the plan's requirements as its own
requirements (the requirement on the realization's claim, then the further requirements of
the request). None for an offer that does not fit, whose code is not generated, or whose site
is not available. -/
def Offer.feasibleCandidate (req : Request) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (o : Offer m need conv) : Option Candidate :=
  (o.toCandidate req b claims name).bind fun c =>
    if available.contains o.chosen.site then
      some { c with own := c.own ++ req.further.map (·.requirement) }
    else none

/-- The candidates of the offers that can pass the check. -/
def Offer.feasibleCandidates (req : Request) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (offers : List (Offer m need conv)) : List Candidate :=
  offers.filterMap (Offer.feasibleCandidate req b claims available name)

/-- The result of a selection among feasible offers: the offer, the record of `selectWith`,
and the tie rule that was applied (`none` when a candidate was chosen without a tie). -/
structure Offer.Selected (m : α → Nat) (need : Need Site α) (conv : Convention need.interface)
    where
  offer : Offer m need conv
  record : Record
  tieRule : Option TieRule

/-- The first offer whose feasible candidate has the name `n`. -/
def Offer.findFeasible (req : Request) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (offers : List (Offer m need conv)) (n : String) : Option (Offer m need conv) :=
  offers.find? fun o => (o.feasibleCandidate req b claims available name).any (·.name == n)

/-- **One body for choosing an offer from a selection**: the offer whose feasible candidate the
decision names, with the tie rule if one was applied. For a decision `chosen`, the offer of that
candidate; for a decision `tieBroken`, the offer of the candidate that the rule chose, with the
rule of `q` recorded; any other decision as it is. `Offer.selectFeasible` is it with
`selectWith p q`, and `Offer.selectUnder` with the record under the policy. -/
def Offer.selectFrom (req : Request) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (q : Quality.Requirement) (decide : List Candidate → Decision)
    (offers : List (Offer m need conv)) : Except Decision (Offer m need conv × Option TieRule) :=
  match decide (Offer.feasibleCandidates req b claims available name offers) with
  | .chosen n d =>
    match Offer.findFeasible req b claims available name offers n with
    | some o => .ok (o, none)
    | none => .error (.chosen n d)
  | .tieBroken n names =>
    match Offer.findFeasible req b claims available name offers n with
    | some o => .ok (o, some q.tie)
    | none => .error (.tieBroken n names)
  | d => .error d

/-- **The selection among the offers that can pass the check.** `selectWith` decides on the
feasible candidates; for a decision `chosen`, the offer of that candidate; for a decision
`tieBroken`, which only the rule `leastName` gives, the offer of the candidate that the rule
chose, with the rule recorded; any other decision as it is (`Offer.selectFrom`,
`Offer.selectFeasible_eq`). -/
def Offer.selectFeasible (req : Request) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (p : Assurance.Profile) (q : Quality.Requirement) (offers : List (Offer m need conv)) :
    Except Decision (Offer.Selected m need conv) :=
  (Offer.selectFrom req b claims available name q (fun cs => (selectWith p q cs).decision)
      offers).map fun r =>
    { offer := r.1, tieRule := r.2,
      record := selectWith p q (Offer.feasibleCandidates req b claims available name offers) }

/-- `Offer.selectFeasible`, unfolded. -/
theorem Offer.selectFeasible_eq (req : Request) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (p : Assurance.Profile) (q : Quality.Requirement) (offers : List (Offer m need conv)) :
    Offer.selectFeasible req b claims available name p q offers =
      match (selectWith p q (Offer.feasibleCandidates req b claims available name offers)).decision
      with
      | .chosen n d =>
        match Offer.findFeasible req b claims available name offers n with
        | some o =>
          .ok { offer := o, tieRule := none,
                record := selectWith p q
                  (Offer.feasibleCandidates req b claims available name offers) }
        | none => .error (.chosen n d)
      | .tieBroken n names =>
        match Offer.findFeasible req b claims available name offers n with
        | some o =>
          .ok { offer := o, tieRule := some q.tie,
                record := selectWith p q
                  (Offer.feasibleCandidates req b claims available name offers) }
        | none => .error (.tieBroken n names)
      | d => .error d := by
  unfold Offer.selectFeasible Offer.selectFrom
  dsimp only
  cases (selectWith p q (Offer.feasibleCandidates req b claims available name offers)).decision with
  | chosen n d =>
    dsimp only
    cases Offer.findFeasible req b claims available name offers n <;> rfl
  | tieBroken n names =>
    dsimp only
    cases Offer.findFeasible req b claims available name offers n <;> rfl
  | _ => rfl

variable {req : Request} {b : Bounds need conv} {claims : List Assurance.Claim}
  {available : List Site} {name : String} {p : Assurance.Profile} {q : Quality.Requirement}

/-! ## The feasible candidate -/

/-- **What a feasible candidate is.** It comes from an offer that fits, whose code is
generated and whose site is available; it is the derived candidate of the offer with the
further requirements added to its own; its name is the realization's, its claims are those
given, and its own requirements are exactly the plan's requirements about the generated
code. -/
theorem Offer.feasibleCandidate_spec {o : Offer m need conv} {c : Candidate}
    (hc : o.feasibleCandidate req b claims available name = some c) :
    ∃ (hf : Fit need o.chosen) (code : Code),
      o.fit = .fits hf ∧ Plan.code? ⟨o.chosen, hf⟩ o.lowering name = .ok code ∧
      o.chosen.site ∈ available ∧
      o.toCandidate req b claims name =
        some { c with own := [Plan.claimRequirement req ⟨o.chosen, hf⟩ o.lowering b code] } ∧
      c.name = o.chosen.name ∧ c.subject = subject o.chosen.site code.print ∧
      c.values = o.values ∧ c.claims = claims ∧
      c.own = Plan.requirements req ⟨o.chosen, hf⟩ o.lowering b code := by
  unfold Offer.feasibleCandidate at hc
  cases hc0 : o.toCandidate req b claims name with
  | none => rw [hc0] at hc; cases hc
  | some c0 =>
    rw [hc0, Option.bind_some] at hc
    by_cases hs : available.contains o.chosen.site = true
    · simp only [hs, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      obtain ⟨hf, code, hfit, _, hcode, hn, hsub, hv, hcl, hown⟩ := Offer.toCandidate_spec hc0
      refine ⟨hf, code, hfit, hcode, List.contains_iff_mem.1 hs, ?_, hn, hsub, hv, hcl, ?_⟩
      · rw [← hown]
      · rw [hown]
        rfl
    · simp at hc
      exact absurd (List.contains_iff_mem.2 hc.1) hs

/-- **Every offer that fits, whose code is generated and whose site is available has a
feasible candidate**, with the plan's requirements as its own. -/
theorem Offer.feasibleCandidate_of_code {o : Offer m need conv} {hf : Fit need o.chosen}
    {code : Code} (hfit : o.fit = .fits hf)
    (hcode : Plan.code? ⟨o.chosen, hf⟩ o.lowering name = .ok code)
    (hs : o.chosen.site ∈ available) :
    o.feasibleCandidate req b claims available name =
      some { name := o.chosen.name, subject := subject o.chosen.site code.print,
             values := o.values, claims,
             own := Plan.requirements req ⟨o.chosen, hf⟩ o.lowering b code } := by
  unfold Offer.feasibleCandidate Offer.toCandidate Offer.code?
  rw [hfit]
  simp only [hcode]
  simp only [Option.bind_some, List.contains_iff_mem.2 hs, ↓reduceIte]
  rfl

/-- The claims meet the own requirements of a feasible candidate exactly when they meet the
plan's requirements: the plan then passes `Plan.check`, with the same claims. -/
theorem Offer.check_of_feasible {o : Offer m need conv} {c : Candidate}
    (hc : o.feasibleCandidate req b claims available name = some c)
    (hmet : ∀ r ∈ c.own, r.Satisfied c.claims) :
    ∃ (hf : Fit need o.chosen) (code : Code),
      o.fit = .fits hf ∧ Plan.code? ⟨o.chosen, hf⟩ o.lowering name = .ok code ∧
      o.chosen.site ∈ available ∧
      (Plan.claimRequirement req ⟨o.chosen, hf⟩ o.lowering b code).Satisfied claims ∧
      (∀ f ∈ req.further, f.requirement.Satisfied claims) ∧
      Plan.check req claims available ⟨o.chosen, hf⟩ o.lowering b name = .ok code := by
  obtain ⟨hf, code, hfit, hcode, hs, _, _, _, _, hcl, hown⟩ := Offer.feasibleCandidate_spec hc
  rw [hown, hcl] at hmet
  refine ⟨hf, code, hfit, hcode, hs, hmet _ (List.mem_cons_self ..),
    fun f hfu => hmet _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hfu)),
    Plan.check_ok_iff.2 ⟨hcode, hs, Assurance.check_met_iff.2 hmet⟩⟩

/-- **Feasible exactly when the plan passes the check.** For an offer that fits, its plan
passes `Plan.check` exactly when the offer has a feasible candidate whose claims meet its own
requirements, by the verdict of `Assurance.check`. -/
theorem Offer.feasible_iff_check {o : Offer m need conv} {hf : Fit need o.chosen}
    (hfit : o.fit = .fits hf) :
    (∃ code, Plan.check req claims available ⟨o.chosen, hf⟩ o.lowering b name = .ok code) ↔
      ∃ c, o.feasibleCandidate req b claims available name = some c ∧
        Assurance.check c.claims c.own = .met := by
  constructor
  · rintro ⟨code, h⟩
    obtain ⟨hcode, hs, hmet⟩ := Plan.check_ok_iff.1 h
    exact ⟨_, Offer.feasibleCandidate_of_code hfit hcode hs, hmet⟩
  · rintro ⟨c, hc, hmet⟩
    obtain ⟨hf', code, hfit', _, _, _, _, h⟩ :=
      Offer.check_of_feasible hc (Assurance.check_met_iff.1 hmet)
    rw [hfit] at hfit'
    cases hfit'
    exact ⟨code, h⟩

/-- **A feasible candidate without a reason to exclude it passes the check.** -/
theorem Offer.check_of_admitted {o : Offer m need conv} {c : Candidate}
    (hc : o.feasibleCandidate req b claims available name = some c)
    (he : exclusions q (c.facts p) = []) :
    ∃ (hf : Fit need o.chosen) (code : Code),
      o.fit = .fits hf ∧ Plan.code? ⟨o.chosen, hf⟩ o.lowering name = .ok code ∧
      o.chosen.site ∈ available ∧
      (Plan.claimRequirement req ⟨o.chosen, hf⟩ o.lowering b code).Satisfied claims ∧
      (∀ f ∈ req.further, f.requirement.Satisfied claims) ∧
      Plan.check req claims available ⟨o.chosen, hf⟩ o.lowering b name = .ok code := by
  have hmet := Assurance.check_met_iff.1 (Candidate.meets_of_exclusions_nil he).2.2
  exact Offer.check_of_feasible hc fun r hr =>
    hmet r (by rw [Candidate.profile_eq]; exact List.mem_append_left _ hr)

/-! ## The offer of a name -/

/-- Two offers of a list whose feasible candidates have one name are one offer, when the names
of the feasible candidates are distinct. -/
theorem Offer.eq_of_feasible_name {β : Type} {f : β → Option Candidate} :
    ∀ {l : List β} {a a' : β} {c c' : Candidate}, ((l.filterMap f).map (·.name)).Nodup →
      a ∈ l → a' ∈ l → f a = some c → f a' = some c' → c.name = c'.name → a = a'
  | [], _, _, _, _, _, ha, _, _, _, _ => by cases ha
  | x :: t, a, a', c, c', hn, ha, ha', hfa, hfa', hname => by
    rcases List.mem_cons.1 ha with rfl | hat <;> rcases List.mem_cons.1 ha' with rfl | hat'
    · rfl
    · by_cases hx : a' = a
      · exact hx.symm
      · rw [List.filterMap_cons, hfa, List.map_cons, List.nodup_cons] at hn
        exact absurd (hname ▸ List.mem_map_of_mem (List.mem_filterMap.2 ⟨a', hat', hfa'⟩)) hn.1
    · by_cases hx : a = a'
      · exact hx
      · rw [List.filterMap_cons, hfa', List.map_cons, List.nodup_cons] at hn
        exact absurd (hname ▸ List.mem_map_of_mem (List.mem_filterMap.2 ⟨a, hat, hfa⟩)) hn.1
    · rw [List.filterMap_cons] at hn
      cases hx : f x with
      | none => rw [hx] at hn; exact Offer.eq_of_feasible_name hn hat hat' hfa hfa' hname
      | some y =>
        rw [hx, List.map_cons, List.nodup_cons] at hn
        exact Offer.eq_of_feasible_name hn.2 hat hat' hfa hfa' hname

/-- The offer found for a name is one of the offers, and its feasible candidate has that
name. -/
theorem Offer.findFeasible_spec {offers : List (Offer m need conv)} {n : String}
    {o : Offer m need conv}
    (h : Offer.findFeasible req b claims available name offers n = some o) :
    o ∈ offers ∧ ∃ c, o.feasibleCandidate req b claims available name = some c ∧ c.name = n := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have hpred := List.find?_some h
  cases hc : o.feasibleCandidate req b claims available name with
  | none => simp [hc] at hpred
  | some c =>
    simp only [hc, Option.any_some, beq_iff_eq] at hpred
    exact ⟨c, rfl, hpred⟩

/-- An offer is found for every name of a feasible candidate. -/
theorem Offer.findFeasible_isSome {offers : List (Offer m need conv)} {n : String}
    {c : Candidate} (hc : c ∈ Offer.feasibleCandidates req b claims available name offers)
    (hn : c.name = n) :
    ∃ o, Offer.findFeasible req b claims available name offers n = some o := by
  obtain ⟨o, ho, hoc⟩ := List.mem_filterMap.1 hc
  cases hfind : Offer.findFeasible req b claims available name offers n with
  | some o' => exact ⟨o', rfl⟩
  | none =>
    have := List.find?_eq_none.1 hfind o ho
    simp [hoc, hn] at this

/-- The offer found for a name does not depend on the order of the offers, when the names of
the feasible candidates are distinct. -/
theorem Offer.findFeasible_perm {offers offers' : List (Offer m need conv)} {n : String}
    (hp : offers.Perm offers')
    (hnd : ((Offer.feasibleCandidates req b claims available name offers).map (·.name)).Nodup) :
    Offer.findFeasible req b claims available name offers n =
      Offer.findFeasible req b claims available name offers' n := by
  have hnd' : ((Offer.feasibleCandidates req b claims available name offers').map
      (·.name)).Nodup := ((hp.filterMap _).map _).nodup_iff.1 hnd
  cases h1 : Offer.findFeasible req b claims available name offers n with
  | none =>
    cases h2 : Offer.findFeasible req b claims available name offers' n with
    | none => rfl
    | some o' =>
      obtain ⟨ho', c', hc', hn'⟩ := Offer.findFeasible_spec h2
      obtain ⟨o, ho⟩ := Offer.findFeasible_isSome (offers := offers)
        (List.mem_filterMap.2 ⟨o', hp.mem_iff.2 ho', hc'⟩) hn'
      rw [h1] at ho
      cases ho
  | some o =>
    obtain ⟨ho, c, hc, hn⟩ := Offer.findFeasible_spec h1
    obtain ⟨o', ho'⟩ := Offer.findFeasible_isSome (offers := offers')
      (List.mem_filterMap.2 ⟨o, hp.mem_iff.1 ho, hc⟩) hn
    rw [ho']
    obtain ⟨ho'm, c', hc', hn'⟩ := Offer.findFeasible_spec ho'
    exact congrArg some
      (Offer.eq_of_feasible_name hnd ho (hp.mem_iff.2 ho'm) hc hc' (hn.trans hn'.symm))

/-- The names of the feasible candidates are distinct whenever the decision is not
`duplicateNames`. -/
theorem Offer.feasible_names_nodup {offers : List (Offer m need conv)} {dec : Decision}
    (hd : (selectWith p q (Offer.feasibleCandidates req b claims available name offers)).decision
      = dec) (hne : ∀ ns, dec ≠ .duplicateNames ns) :
    ((Offer.feasibleCandidates req b claims available name offers).map (·.name)).Nodup :=
  Classical.byContradiction fun hn => hne _ (hd ▸ selectWith_duplicateNames_iff.2 ⟨hn, rfl⟩)

/-! ## The selected offer -/

/-- The candidate of the offer found for a name that `selectWith` decided is the candidate it
decided on: it has no reason to be excluded. -/
private theorem Offer.found_admitted {offers : List (Offer m need conv)} {n : String}
    {o : Offer m need conv} {c : Candidate}
    (hfind : Offer.findFeasible req b claims available name offers n = some o)
    (hc : o.feasibleCandidate req b claims available name = some c) (hn : c.name = n)
    (hnd : ((Offer.feasibleCandidates req b claims available name offers).map (·.name)).Nodup)
    (hex : ∃ c0 ∈ Offer.feasibleCandidates req b claims available name offers,
      c0.name = n ∧ exclusions q (c0.facts p) = []) :
    exclusions q (c.facts p) = [] := by
  obtain ⟨c0, hc0, hn0, he0⟩ := hex
  have hcm : c ∈ Offer.feasibleCandidates req b claims available name offers :=
    List.mem_filterMap.2 ⟨o, (Offer.findFeasible_spec hfind).1, hc⟩
  obtain rfl := eq_of_map_nodup hnd hc0 hcm (hn0.trans hn.symm)
  exact he0

/-- **The offer that the feasible selection returns can pass the check, and passes it.** When
`Offer.selectFeasible` returns `s`: the offer is one of `offers`; the record is that of
`selectWith` on the feasible candidates; the offer's feasible candidate has its realization's
name, the claims given, and no reason to be excluded; either it was chosen and no tie rule was
applied, or the rule `leastName`, stated by the requirement, broke a tie in its favour. The
offer fits, its code is generated, its site is available, the claims meet the plan's
requirement on its realization's claim and every further requirement of the request, and its
plan passes `Plan.check` with that code, with the same claims, as `Offer.check` says. -/
theorem Offer.selectFeasible_ok {offers : List (Offer m need conv)}
    {s : Offer.Selected m need conv}
    (h : Offer.selectFeasible req b claims available name p q offers = .ok s) :
    s.offer ∈ offers ∧
      s.record = selectWith p q (Offer.feasibleCandidates req b claims available name offers) ∧
      ∃ c, s.offer.feasibleCandidate req b claims available name = some c ∧
        c.name = s.offer.chosen.name ∧ c.claims = claims ∧ exclusions q (c.facts p) = [] ∧
        ((∃ d, s.record.decision = .chosen c.name d ∧ s.tieRule = none) ∨
          (∃ names, s.record.decision = .tieBroken c.name names ∧ q.tie = .leastName ∧
            s.tieRule = some .leastName)) ∧
        ∃ (hf : Fit need s.offer.chosen) (code : Code),
          s.offer.fit = .fits hf ∧ Plan.code? ⟨s.offer.chosen, hf⟩ s.offer.lowering name = .ok code ∧
          s.offer.chosen.site ∈ available ∧
          (Plan.claimRequirement req ⟨s.offer.chosen, hf⟩ s.offer.lowering b code).Satisfied claims ∧
          (∀ f ∈ req.further, f.requirement.Satisfied claims) ∧
          Plan.check req claims available ⟨s.offer.chosen, hf⟩ s.offer.lowering b name = .ok code ∧
          s.offer.check req claims available b name = some (.ok code) := by
  -- The offer, its candidate and the decision.
  have key : ∃ c, s.offer ∈ offers ∧
      s.record = selectWith p q (Offer.feasibleCandidates req b claims available name offers) ∧
      s.offer.feasibleCandidate req b claims available name = some c ∧
      exclusions q (c.facts p) = [] ∧
      ((∃ d, s.record.decision = .chosen c.name d ∧ s.tieRule = none) ∨
        (∃ names, s.record.decision = .tieBroken c.name names ∧ q.tie = .leastName ∧
          s.tieRule = some .leastName)) := by
    rw [Offer.selectFeasible_eq] at h
    split at h
    · next n d hd =>
      split at h
      · next o hfind =>
        cases h
        obtain ⟨ho, c, hc, hn⟩ := Offer.findFeasible_spec hfind
        have hnd := Offer.feasible_names_nodup hd fun _ => Decision.noConfusion
        obtain ⟨c0, hc0, hn0, he0⟩ := selectWith_chosen_mem hd
        refine ⟨c, ho, rfl, hc,
          Offer.found_admitted hfind hc hn hnd ⟨c0, hc0, hn0, he0⟩, .inl ⟨d, ?_, rfl⟩⟩
        rw [hn]
        exact hd
      · cases h
    · next n names hd =>
      split at h
      · next o hfind =>
        cases h
        obtain ⟨ho, c, hc, hn⟩ := Offer.findFeasible_spec hfind
        have hnd := Offer.feasible_names_nodup hd fun _ => Decision.noConfusion
        obtain ⟨ht, hmem, _, hall⟩ := selectWith_tieBroken hd
        refine ⟨c, ho, rfl, hc, Offer.found_admitted hfind hc hn hnd (hall n hmem),
          .inr ⟨names, ?_, ht, by rw [ht]⟩⟩
        rw [hn]
        exact hd
      · cases h
    · cases h
  obtain ⟨c, ho, hrec, hc, he, hdec⟩ := key
  obtain ⟨_, _, _, _, _, _, hn, _, _, hcl, _⟩ := Offer.feasibleCandidate_spec hc
  obtain ⟨hf, code, hfit, hcode, hs, hcr, hfur, hchk⟩ := Offer.check_of_admitted hc he
  refine ⟨ho, hrec, c, hc, hn, hcl, he, hdec, hf, code, hfit, hcode, hs, hcr, hfur, hchk, ?_⟩
  unfold Offer.check
  rw [hfit]
  simp only [hchk]

/-- **The generated code.** The code with which the selected offer passes the check is the
function `Offer.code?` (that is, `Plan.code?` for its plan) generates, and `Plan.toRust?` or
`Plan.toWgsl?` returns that function, by its site. -/
theorem Offer.selectFeasible_code {offers : List (Offer m need conv)}
    {s : Offer.Selected m need conv}
    (h : Offer.selectFeasible req b claims available name p q offers = .ok s) :
    ∃ (hf : Fit need s.offer.chosen) (code : Code),
      s.offer.code? name = some (.ok code) ∧
      s.offer.check req claims available b name = some (.ok code) ∧
      match code with
      | .rust f => Plan.toRust? req claims available ⟨s.offer.chosen, hf⟩ s.offer.lowering b name
          = .ok f
      | .wgsl f => Plan.toWgsl? req claims available ⟨s.offer.chosen, hf⟩ s.offer.lowering b name
          = .ok f := by
  obtain ⟨_, _, _, _, _, _, _, _, hf, code, hfit, hcode, _, _, _, hchk, hcheck⟩ :=
    Offer.selectFeasible_ok h
  refine ⟨hf, code, ?_, hcheck, ?_⟩
  · unfold Offer.code?
    rw [hfit]
    simp only [hcode]
  · cases code
    · rw [Plan.toRust?_eq, hchk]
    · rw [Plan.toWgsl?_eq, hchk]

/-- **Under the default, a tie is refused.** Under the rule `refuse`, the offer returned was
chosen without a tie, and no tie rule was applied. -/
theorem Offer.selectFeasible_refuse {offers : List (Offer m need conv)}
    {s : Offer.Selected m need conv} (ht : q.tie = .refuse)
    (h : Offer.selectFeasible req b claims available name p q offers = .ok s) :
    s.tieRule = none ∧ ∃ d, s.record.decision = .chosen s.offer.chosen.name d := by
  obtain ⟨_, _, c, _, hn, _, _, hdec, _⟩ := Offer.selectFeasible_ok h
  rcases hdec with ⟨d, hd, hr⟩ | ⟨_, _, hl, _⟩
  · exact ⟨hr, d, hn ▸ hd⟩
  · rw [ht] at hl
    cases hl

/-- **A tie is broken only by the stated rule, among the tied feasible candidates.** When a tie
rule was applied, it is `leastName`, which the requirement states; the decision is
`tieBroken` with the offer's name; that name is one of the tied names and the least of them;
and each tied name is that of an offer whose feasible candidate has no reason to be excluded,
and whose plan passes `Plan.check`. -/
theorem Offer.selectFeasible_tieBroken {offers : List (Offer m need conv)}
    {s : Offer.Selected m need conv} {t : TieRule}
    (h : Offer.selectFeasible req b claims available name p q offers = .ok s)
    (ht : s.tieRule = some t) :
    t = .leastName ∧ q.tie = .leastName ∧
      ∃ names, s.record.decision = .tieBroken s.offer.chosen.name names ∧
        s.offer.chosen.name ∈ names ∧ (∀ n' ∈ names, s.offer.chosen.name ≤ n') ∧
        ∀ n' ∈ names, ∃ o' ∈ offers, o'.chosen.name = n' ∧
          ∃ c', o'.feasibleCandidate req b claims available name = some c' ∧
            exclusions q (c'.facts p) = [] ∧
            ∃ (hf : Fit need o'.chosen) (code : Code),
              Plan.check req claims available ⟨o'.chosen, hf⟩ o'.lowering b name = .ok code := by
  obtain ⟨_, hrec, c, _, hn, _, _, hdec, _⟩ := Offer.selectFeasible_ok h
  rcases hdec with ⟨_, _, hr⟩ | ⟨names, hd, hl, hr⟩
  · rw [hr] at ht
    cases ht
  · rw [hr] at ht
    cases ht
    rw [hrec] at hd
    obtain ⟨_, hmem, hle, hall⟩ := selectWith_tieBroken hd
    refine ⟨rfl, hl, names, hrec ▸ hn ▸ hd, hn ▸ hmem, hn ▸ hle, fun n' hn' => ?_⟩
    obtain ⟨c', hc', hname', he'⟩ := hall n' hn'
    obtain ⟨o', ho', hoc'⟩ := List.mem_filterMap.1 hc'
    obtain ⟨_, _, _, _, _, _, hn'', _⟩ := Offer.feasibleCandidate_spec hoc'
    obtain ⟨hf, code, _, _, _, _, _, hchk⟩ := Offer.check_of_admitted hoc' he'
    exact ⟨o', ho', hn''.symm.trans hname', c', hoc', he', hf, code, hchk⟩

/-- **No offer is returned when a further requirement does not hold.** The further
requirements are the same for every offer, so an offer cannot be the only one that fails
one. -/
theorem Offer.selectFeasible_further {offers : List (Offer m need conv)} {f : Further}
    (hf : f ∈ req.further) (hn : ¬ f.requirement.Satisfied claims)
    (s : Offer.Selected m need conv) :
    Offer.selectFeasible req b claims available name p q offers ≠ .ok s := fun h => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfur, _⟩ := Offer.selectFeasible_ok h
  exact hn (hfur f hf)

/-- **A decision `chosen` on the feasible candidates returns an offer.** When `selectWith`
chooses the name `n` among the feasible candidates, `Offer.selectFeasible` returns an offer
with that name, without a tie rule. -/
theorem Offer.selectFeasible_of_chosen {offers : List (Offer m need conv)} {n : String}
    {d : Option Metric}
    (hd : (selectWith p q (Offer.feasibleCandidates req b claims available name offers)).decision
      = .chosen n d) :
    ∃ s, Offer.selectFeasible req b claims available name p q offers = .ok s ∧
      s.offer.chosen.name = n ∧ s.tieRule = none := by
  obtain ⟨c, hc, hn, _⟩ := selectWith_chosen_mem hd
  obtain ⟨o, ho⟩ := Offer.findFeasible_isSome hc hn
  obtain ⟨_, c', hc', hn'⟩ := Offer.findFeasible_spec ho
  obtain ⟨_, _, _, _, _, _, hname, _⟩ := Offer.feasibleCandidate_spec hc'
  refine ⟨_, by rw [Offer.selectFeasible_eq, hd]; simp only [ho]; rfl, ?_, rfl⟩
  exact hname.symm.trans hn'

/-- **A tie broken by the rule `leastName` returns an offer.** When `selectWith` breaks a tie
among the feasible candidates in favour of `n`, `Offer.selectFeasible` returns an offer with
that name, with the rule recorded. -/
theorem Offer.selectFeasible_of_tieBroken {offers : List (Offer m need conv)} {n : String}
    {names : List String}
    (hd : (selectWith p q (Offer.feasibleCandidates req b claims available name offers)).decision
      = .tieBroken n names) :
    ∃ s, Offer.selectFeasible req b claims available name p q offers = .ok s ∧
      s.offer.chosen.name = n ∧ s.tieRule = some .leastName := by
  obtain ⟨ht, hmem, _, hall⟩ := selectWith_tieBroken hd
  obtain ⟨c, hc, hn, _⟩ := hall n hmem
  obtain ⟨o, ho⟩ := Offer.findFeasible_isSome hc hn
  obtain ⟨_, c', hc', hn'⟩ := Offer.findFeasible_spec ho
  obtain ⟨_, _, _, _, _, _, hname, _⟩ := Offer.feasibleCandidate_spec hc'
  refine ⟨_, by rw [Offer.selectFeasible_eq, hd]; simp only [ho]; rfl, ?_, ?_⟩
  · exact hname.symm.trans hn'
  · show some q.tie = some .leastName
    rw [ht]

/-- **The order of the offers does not matter.** -/
theorem Offer.selectFeasible_perm {offers offers' : List (Offer m need conv)}
    (hp : offers.Perm offers') :
    Offer.selectFeasible req b claims available name p q offers =
      Offer.selectFeasible req b claims available name p q offers' := by
  have hrec : selectWith p q (Offer.feasibleCandidates req b claims available name offers) =
      selectWith p q (Offer.feasibleCandidates req b claims available name offers') :=
    selectWith_perm (hp.filterMap _)
  rw [Offer.selectFeasible_eq, Offer.selectFeasible_eq]
  rw [hrec]
  cases hd : (selectWith p q
    (Offer.feasibleCandidates req b claims available name offers')).decision with
  | chosen n d =>
    have hnd := Offer.feasible_names_nodup ((congrArg Record.decision hrec).trans hd) fun _ => Decision.noConfusion
    simp only
    rw [Offer.findFeasible_perm hp hnd]
  | tieBroken n names =>
    have hnd := Offer.feasible_names_nodup ((congrArg Record.decision hrec).trans hd) fun _ => Decision.noConfusion
    simp only
    rw [Offer.findFeasible_perm hp hnd]
  | _ => rfl

/-! ## The selection and the generation under a policy

`Offer.selectUnder pol` selects among the feasible candidates of `pol.request`, with each own
requirement allowing the list that `pol` gives it (`Policy.allowOwn`) and no caller profile;
`Offer.generateUnder pol` then checks the chosen offer's plan under the same policy
(`Plan.checkUnder`). The functions that read the policy for the selection are private to this
module and are used only on candidates built here. -/

/-- The allowed lists of the policy, in the order of the plan's requirements: the own claim's,
then each further requirement's. -/
private def Policy.lists (pol : Policy) : List (List String) :=
  pol.ownAllowed :: pol.further.map (·.allowed)

/-- `c.own` has the shape of the plan's requirements under `pol`: a first requirement about
`c.subject`, at `pol.evidence`, over a range; then exactly the further requirements of `pol`. -/
private def Policy.shaped (pol : Policy) (c : Candidate) : Bool :=
  match c.own with
  | r :: rs => r.subject == some c.subject && r.required == pol.evidence.toStatus &&
      r.domain.isSome && rs == pol.further.map (·.requirement)
  | [] => false

/-- Every list of the policy is empty, computed (`Policy.strict?_iff`). -/
def Policy.strict? (pol : Policy) : Bool :=
  pol.ownAllowed.isEmpty && pol.further.all (·.allowed.isEmpty)

theorem Policy.strict?_iff (pol : Policy) : pol.strict? = true ↔ pol.Strict := by
  simp [Policy.strict?, Policy.Strict, List.isEmpty_iff, List.all_eq_true]

/-- The own requirements of `c` with the allowed lists of `pol`, when `c.own` has the shape of
the plan's requirements under `pol`; otherwise every list is empty. -/
private def Policy.allowOwn (pol : Policy) (c : Candidate) : Assurance.AllowingProfile :=
  if Policy.shaped pol c then
    (c.own.zip (Policy.lists pol)).map fun (r, a) => { toRequirement := r, allowed := a }
  else c.own.map fun r => { toRequirement := r }

/-- The result of a selection under a policy. -/
structure Offer.PolicySelected (m : α → Nat) (need : Need Site α)
    (conv : Convention need.interface) where
  /-- The offer chosen. -/
  offer : Offer m need conv
  /-- The policy of the selection. -/
  policy : Policy
  /-- The record of the selection, with no caller profile. -/
  record : Selection.AllowingRecord
  /-- The tie rule that was applied, if any. -/
  tieRule : Option TieRule

/-- **Select under the policy.** The candidates are `Offer.feasibleCandidate pol.request`; the
record is `selectWithAllowingWith (Policy.allowOwn pol) [] q`, with no caller profile, so every
requirement it asks is one that `Plan.checkUnder pol` asks, with the same list. `q` holds the
preferences and ranking only. -/
def Offer.selectUnder (pol : Policy) (q : Quality.Requirement) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (offers : List (Offer m need conv)) : Except Decision (Offer.PolicySelected m need conv) :=
  (Offer.selectFrom pol.request b claims available name q
      (fun cs => (selectWithAllowingWith (Policy.allowOwn pol) [] q cs).record.decision)
      offers).map fun r =>
    { offer := r.1, policy := pol, tieRule := r.2,
      record := selectWithAllowingWith (Policy.allowOwn pol) [] q
        (Offer.feasibleCandidates pol.request b claims available name offers) }

/-- **From the offers to code, under one policy.** One policy, one claim list, one name, one
set of bounds and sites for both steps: `Offer.selectUnder pol`, then `Plan.checkUnder pol` on
the chosen offer's plan. The last branch, an offer that does not fit, is never taken: the
selection returns only offers that fit (`Offer.selectUnder_check`). -/
def Offer.generateUnder (pol : Policy) (q : Quality.Requirement) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (offers : List (Offer m need conv)) :
    Except (Decision ⊕ List Refusal) (Offer.PolicySelected m need conv × Generated) :=
  match Offer.selectUnder pol q b claims available name offers with
  | .error d => .error (.inl d)
  | .ok s =>
    match s.offer.fit with
    | .fits hf =>
      match Plan.checkUnder pol claims available ⟨s.offer.chosen, hf⟩ s.offer.lowering b name with
      | .ok g => .ok (s, g)
      | .error rs => .error (.inr rs)
    | .unfit _ _ => .error (.inr [])

section Under

variable {pol : Policy} {q : Quality.Requirement} {b : Bounds need conv}
  {claims : List Assurance.Claim} {available : List Site} {name : String}

/-- The allowed lists of a plan's requirements under a policy are the policy's lists. -/
private theorem policyRequirements_allowed (p : Plan m need) (l : Lowering conv p.chosen)
    (code : Code) :
    (Plan.policyRequirements pol p l b code).map (·.allowed) = Policy.lists pol := by
  simp [Plan.policyRequirements, Policy.lists, List.map_map, Function.comp_def]

/-- **The derived candidates of the offers have the shape that `Policy.allowOwn` asks**, and
the policy's lists are then those of the plan's requirements under the policy. -/
private theorem Offer.feasibleCandidate_allowOwn {o : Offer m need conv} {c : Candidate}
    (hc : o.feasibleCandidate pol.request b claims available name = some c) :
    ∃ (hf : Fit need o.chosen) (code : Code),
      o.fit = .fits hf ∧ Plan.code? ⟨o.chosen, hf⟩ o.lowering name = .ok code ∧
      o.chosen.site ∈ available ∧ c.name = o.chosen.name ∧ c.claims = claims ∧
      Policy.allowOwn pol c = Plan.policyRequirements pol ⟨o.chosen, hf⟩ o.lowering b code := by
  obtain ⟨hf, code, hfit, hcode, hs, _, hn, hsub, _, hcl, hown⟩ := Offer.feasibleCandidate_spec hc
  refine ⟨hf, code, hfit, hcode, hs, hn, hcl, ?_⟩
  have hshape : Policy.shaped pol c = true := by
    unfold Policy.shaped
    rw [hown]
    simp [Plan.requirements, Plan.claimRequirement, hsub, Policy.request]
  unfold Policy.allowOwn
  rw [ite_eq_left hshape, hown, ← policyRequirements_allowed (pol := pol) (b := b)
    ⟨o.chosen, hf⟩ o.lowering code, ← Plan.policyRequirements_toRequirement]
  generalize Plan.policyRequirements pol ⟨o.chosen, hf⟩ o.lowering b code = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.zip_cons_cons]
    exact congrArg _ ih

/-- What a candidate is asked under `Policy.allowOwn` with no caller profile. -/
private theorem allowingProfileWith_allowOwn (c : Candidate) :
    c.allowingProfileWith (Policy.allowOwn pol) [] = Policy.allowOwn pol c := by
  simp [Selection.Candidate.allowingProfileWith]

/-- The offer and the record of a selection under a policy, with the facts of the offer's
feasible candidate. -/
private theorem Offer.selectUnder_spec {offers : List (Offer m need conv)}
    {s : Offer.PolicySelected m need conv}
    (h : Offer.selectUnder pol q b claims available name offers = .ok s) :
    s.policy = pol ∧ s.offer ∈ offers ∧
      s.record = selectWithAllowingWith (Policy.allowOwn pol) [] q
        (Offer.feasibleCandidates pol.request b claims available name offers) ∧
      ∃ (c : Candidate) (hf : Fit need s.offer.chosen) (code : Code),
        c ∈ Offer.feasibleCandidates pol.request b claims available name offers ∧
        s.offer.fit = .fits hf ∧ Plan.code? ⟨s.offer.chosen, hf⟩ s.offer.lowering name = .ok code ∧
        s.offer.chosen.site ∈ available ∧ c.name = s.offer.chosen.name ∧ c.claims = claims ∧
        Policy.allowOwn pol c =
          Plan.policyRequirements pol ⟨s.offer.chosen, hf⟩ s.offer.lowering b code ∧
        s.record.record.decision.decided = some c.name ∧
        ((Offer.feasibleCandidates pol.request b claims available name offers).map
          (·.name)).Nodup ∧
        Assurance.checkAllowing claims
          (Plan.policyRequirements pol ⟨s.offer.chosen, hf⟩ s.offer.lowering b code) = [] := by
  unfold Offer.selectUnder at h
  cases hsel : Offer.selectFrom pol.request b claims available name q
      (fun cs => (selectWithAllowingWith (Policy.allowOwn pol) [] q cs).record.decision)
      offers with
  | error d => rw [hsel] at h; cases h
  | ok r =>
    rw [hsel] at h
    cases h
    obtain ⟨o, t⟩ := r
    -- The decision names the feasible candidate of the offer found.
    have key : ∃ c, o ∈ offers ∧
        o.feasibleCandidate pol.request b claims available name = some c ∧
        (selectWithAllowingWith (Policy.allowOwn pol) [] q
          (Offer.feasibleCandidates pol.request b claims available name offers)).record.decision.decided
          = some c.name := by
      unfold Offer.selectFrom at hsel
      dsimp only at hsel
      split at hsel
      · next n d hd =>
        split at hsel
        · next o' hfind =>
          cases hsel
          obtain ⟨ho, c, hc, hn⟩ := Offer.findFeasible_spec hfind
          refine ⟨c, ho, hc, ?_⟩
          rw [hd]
          exact congrArg some hn.symm
        · cases hsel
      · next n names hd =>
        split at hsel
        · next o' hfind =>
          cases hsel
          obtain ⟨ho, c, hc, hn⟩ := Offer.findFeasible_spec hfind
          refine ⟨c, ho, hc, ?_⟩
          rw [hd]
          exact congrArg some hn.symm
        · cases hsel
      · cases hsel
    obtain ⟨c, ho, hc, hdec⟩ := key
    have hcm : c ∈ Offer.feasibleCandidates pol.request b claims available name offers :=
      List.mem_filterMap.2 ⟨o, ho, hc⟩
    obtain ⟨hnd, c0, hc0, hn0, hm0⟩ := selectRecordWith_decided hdec
    have hcc : c0 = c := eq_of_map_nodup hnd hc0 hcm hn0
    rw [hcc] at hm0
    obtain ⟨hf, code, hfit, hcode, hs, hn, hcl, hallow⟩ := Offer.feasibleCandidate_allowOwn hc
    rw [allowingProfileWith_allowOwn, hallow, hcl] at hm0
    exact ⟨rfl, ho, rfl, c, hf, code, hcm, hfit, hcode, hs, hn, hcl, hallow, hdec, hnd, hm0⟩

/-- The policy of a selection under a policy is that policy. -/
theorem Offer.selectUnder_policy {offers : List (Offer m need conv)}
    {s : Offer.PolicySelected m need conv}
    (h : Offer.selectUnder pol q b claims available name offers = .ok s) : s.policy = pol :=
  (Offer.selectUnder_spec h).1

/-- **Selected under a policy is not refused at plan time on assurance.** The offer that
`Offer.selectUnder pol` returns is one of the offers, it fits, and its plan passes
`Plan.checkUnder pol` with the same claims, sites, bounds and name. -/
theorem Offer.selectUnder_check {offers : List (Offer m need conv)}
    {s : Offer.PolicySelected m need conv}
    (h : Offer.selectUnder pol q b claims available name offers = .ok s) :
    s.policy = pol ∧ s.offer ∈ offers ∧
    ∃ (hf : Fit need s.offer.chosen) (g : Generated), s.offer.fit = .fits hf ∧
      Plan.checkUnder pol claims available ⟨s.offer.chosen, hf⟩ s.offer.lowering b name = .ok g := by
  obtain ⟨hpol, ho, _, _, hf, code, _, hfit, hcode, hs, _, _, _, _, _, hm⟩ :=
    Offer.selectUnder_spec h
  exact ⟨hpol, ho, hf, _, hfit, Plan.checkUnder_ok_iff.2 ⟨code, hcode, hs, hm, rfl⟩⟩

/-- **The per-requirement form, for a candidate admitted without being chosen.** For a feasible
candidate of an offer whose claims meet the plan's requirements under the policy (the verdict
that the selection gives it, by `Offer.feasibleCandidate_allowOwn`), the check of its plan under
the policy refuses it on no assurance requirement. -/
theorem Offer.feasibleCandidate_no_unmetAssurance {o : Offer m need conv} {c : Candidate}
    {f : Fit need o.chosen} {code : Code}
    (hc : o.feasibleCandidate pol.request b claims available name = some c)
    (hcode : Plan.code? ⟨o.chosen, f⟩ o.lowering name = .ok code)
    (hm : Assurance.checkAllowing claims
      (Plan.policyRequirements pol ⟨o.chosen, f⟩ o.lowering b code) = []) (hf : o.fit = .fits f) :
    ∀ rs, Plan.checkUnder pol claims available ⟨o.chosen, f⟩ o.lowering b name = .error rs →
      ∀ r ∈ rs, ∀ q, r ≠ .unmetAssurance q := by
  obtain ⟨f', _, hfit, _, hs, _⟩ := Offer.feasibleCandidate_spec hc
  rw [hf] at hfit
  cases hfit
  intro rs hrs
  rw [Plan.checkUnder_ok_iff.2 ⟨code, hcode, hs, hm, rfl⟩] at hrs
  cases hrs

/-- **The empty policy selects as the strict feasible selection.** Under the strict policy of
a request, the offer selected is the offer that `Offer.selectFeasible` selects with no caller
profile. -/
theorem Offer.selectUnder_strict (req : Request) (offers : List (Offer m need conv)) :
    (Offer.selectUnder req.strict q b claims available name offers).map (·.offer) =
      (Offer.selectFeasible req b claims available name [] q offers).map (·.offer) := by
  have hown : ∀ c ∈ Offer.feasibleCandidates req.strict.request b claims available name offers,
      Policy.allowOwn req.strict c = c.own.map fun r => { toRequirement := r } := by
    intro c hc
    obtain ⟨o, _, hoc⟩ := List.mem_filterMap.1 hc
    obtain ⟨_, code, _, hcode, _, _, _, hallow⟩ := Offer.feasibleCandidate_allowOwn hoc
    obtain ⟨_, code', _, hcode', _, _, _, _, _, _, hown'⟩ := Offer.feasibleCandidate_spec hoc
    rw [hcode] at hcode'
    cases hcode'
    rw [hallow, Plan.policyRequirements_strict, hown', Request.strict_request]
  have hdec : (selectWithAllowingWith (Policy.allowOwn req.strict) [] q
      (Offer.feasibleCandidates req.strict.request b claims available name offers)).record.decision =
      (selectWith [] q
        (Offer.feasibleCandidates req.strict.request b claims available name offers)).decision := by
    rw [selectWithAllowingWith_record, selectRecordWith_congr hown]
    rfl
  unfold Offer.selectUnder Offer.selectFeasible
  have hsel : Offer.selectFrom req.strict.request b claims available name q
      (fun cs => (selectWithAllowingWith (Policy.allowOwn req.strict) [] q cs).record.decision)
      offers =
      Offer.selectFrom req.strict.request b claims available name q
        (fun cs => (selectWith [] q cs).decision) offers := by
    unfold Offer.selectFrom
    dsimp only
    rw [hdec]
  rw [hsel, Request.strict_request]
  cases Offer.selectFrom req b claims available name q (fun cs => (selectWith [] q cs).decision)
    offers <;> rfl

/-- **The strict view of the record is `some []` exactly when the policy is strict.** -/
theorem Offer.selectUnder_profile {offers : List (Offer m need conv)}
    {s : Offer.PolicySelected m need conv}
    (h : Offer.selectUnder pol q b claims available name offers = .ok s) :
    s.record.record.profile = some [] ↔ pol.Strict := by
  obtain ⟨_, _, hrec, c, _, _, hcm, _⟩ := Offer.selectUnder_spec h
  have hlists : ∀ c' ∈ Offer.feasibleCandidates pol.request b claims available name offers,
      (Policy.allowOwn pol c').any (!·.allowed.isEmpty) = !pol.strict? := by
    intro c' hc'
    obtain ⟨o', _, hoc'⟩ := List.mem_filterMap.1 hc'
    obtain ⟨_, _, _, _, _, _, _, hallow'⟩ := Offer.feasibleCandidate_allowOwn hoc'
    have hall : ∀ fs : List AllowingFurther,
        (fs.any fun x => !x.allowed.isEmpty) = !fs.all fun x => x.allowed.isEmpty := by
      intro fs
      induction fs with
      | nil => rfl
      | cons f fs ih => simp [ih]
    rw [hallow']
    simp [Plan.policyRequirements, Policy.strict?, List.any_map, Function.comp_def, hall]
  have hany : allowsOwn (Policy.allowOwn pol)
      (Offer.feasibleCandidates pol.request b claims available name offers) = !pol.strict? := by
    unfold allowsOwn
    cases hv : pol.strict?
    · exact List.any_eq_true.2 ⟨c, hcm, by simp [hlists c hcm, hv]⟩
    · exact List.any_eq_false.2 fun c' hc' => by simp [hlists c' hc', hv]
  rw [hrec, selectWithAllowingWith_record, selectRecordWith_profile, hany, ← Policy.strict?_iff]
  cases pol.strict? <;> simp [recordProfile]

/-- **The adopted assumptions reach the generated result.** When `Offer.generateUnder` returns a
selection and a result: the result states the policy of the selection, which is `pol`; the
selection record states the chosen offer with the names of the result's adopted assumptions;
each requirement of the result is met with only its adopted names allowed; and when none is
adopted, its requirements are met by the plain `Assurance.check`. -/
theorem Offer.generateUnder_adopted {offers : List (Offer m need conv)}
    {s : Offer.PolicySelected m need conv} {g : Generated}
    (h : Offer.generateUnder pol q b claims available name offers = .ok (s, g)) :
    g.policy = pol ∧ g.policy = s.policy ∧
    s.record.adopted = some (s.offer.chosen.name, adoptedNames g.adopted) ∧
    (∀ e ∈ g.adopted, e.1.toRequirement.SatisfiedAllowing e.2 claims) ∧
    ((∀ e ∈ g.adopted, e.2 = []) →
      Assurance.check claims (g.adopted.map (·.1.toRequirement)) = .met) := by
  unfold Offer.generateUnder at h
  cases hs : Offer.selectUnder pol q b claims available name offers with
  | error d => rw [hs] at h; cases h
  | ok s' =>
    rw [hs] at h
    obtain ⟨hpol, _, hrec, c, hf, code, hcm, hfit, hcode, _, hn, hcl, hallow, hdec, hnd, _⟩ :=
      Offer.selectUnder_spec hs
    simp only [hfit] at h
    cases hg : Plan.checkUnder pol claims available ⟨s'.offer.chosen, hf⟩ s'.offer.lowering b name
      with
    | error rs => rw [hg] at h; cases h
    | ok g' =>
      rw [hg] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hs', hg'⟩ := h
      rw [← hs', ← hg']
      obtain ⟨hcode', _, hm, hgpol, hadopt⟩ := Plan.checkUnder_code hg
      rw [hcode] at hcode'
      cases hcode'
      have hsat := (Plan.checkUnder_adopted_allowed hg).2
      have h4 : ∀ e ∈ g'.adopted, e.1.toRequirement.SatisfiedAllowing e.2 claims := by
        intro e he
        rw [hadopt] at he
        unfold adoptedBy at he
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
        exact Assurance.Requirement.SatisfiedWith.imp (fun k hk hrk hgood => ⟨hgood.1,
          fun a ha => by
            simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_filter,
              List.contains_iff_mem]
            exact ⟨k, ⟨hk, (Assurance.Requirement.reads_iff _ _).2 hrk⟩, ha, hgood.2 a ha⟩⟩)
          (hsat r hr)
      refine ⟨hgpol, hgpol.trans hpol.symm, ?_, h4, fun hnil =>
        Assurance.check_met_iff.2 fun r hr => ?_⟩
      · rw [hrec] at hdec ⊢
        obtain ⟨c0, hc0, hn0, _, had⟩ := selectWithAllowingWith_adopted hdec
        have hcc : c0 = c := eq_of_map_nodup hnd hc0 hcm hn0
        rw [hcc] at had
        rw [had, allowingProfileWith_allowOwn, hallow, hcl, hn, hadopt]
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
        have hse := h4 e he
        rw [hnil e he] at hse
        exact Assurance.Requirement.satisfied_iff_satisfiedAllowing_nil.2 hse

end Under

end Evidentc.Realization
