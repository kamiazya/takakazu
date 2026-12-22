import Evidentc.Realization.Offer

/-!
# A selection among the offers that can pass the check

`Offer.selectFeasible` chooses only among offers whose plan can pass `Plan.check`, in this
order:

1. the candidates are derived from the realizations (`Offer.toCandidate`);
2. an offer whose fit decision is `unfit` gives no candidate (its `FitDecision`: the domain,
   the accuracy or the site of the need), and neither does an offer whose code is not
   generated;
3. an offer whose site is not among the available ones gives no candidate
   (`Offer.feasibleCandidate`). Such an offer is left out before the selection: it is in
   neither the candidates considered nor the excluded ones of the record. The product has no
   model of capabilities other than the site, and none is added;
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
   selection and the code from which that candidate was built (`Offer.Selected`); the tie rule
   that was applied is read from the decision (`Offer.Selected.tieRule`). Otherwise it returns
   the record of the selection, whose decision says why nothing was chosen.

Within `Offer.selectFeasible`, each offer's code is generated once and `selectWith` is run once:
the candidate, its code and the offer are computed together and the offer of the chosen name is
looked up among them.

What is proved (`Offer.selectFeasible_ok`): the offer returned is one of the offers, its
derived candidate is the one chosen or the one the tie rule chose, it fits, the code returned
is the one `Plan.code?` generates for its plan, its site is available, the claims meet its own
requirement and every further requirement, and its plan passes `Plan.check` with that code,
with the same claims as the selection. A refusal holds the record of `selectWith` on the
feasible candidates (`Offer.selectFeasible_error`). Under the default rule a tie is refused
(`Offer.selectFeasible_refuse`). The result does not depend on the order of the offers
(`Offer.selectFeasible_perm`). A candidate is feasible exactly when its plan passes the check,
before the caller's profile and hard constraints (`Offer.feasible_iff_check`). Only this
direction is shown for the selection: an offer that passes `Plan.check` can still be excluded
by the caller's profile `p` or hard constraints.

**The further requirements are the same for every offer.** They are passed as written, with
one list of claims, so they hold for every offer or for none: when one does not hold, no offer
is returned (`Offer.selectFeasible_further`). An offer cannot be the only one that fails a
further requirement.

The profile `p` and the quality requirement `q` are the caller's. `p` is asked in addition to
the own requirements, each of its requirements that states no subject about the candidate's
own subject (`Candidate.profile`); it is not where the request's further requirements go.
Passing `req.further` in `p` as well asks them twice, once as written and once retargeted, and
can refuse an offer whose plan passes `Plan.check`. The order of the reasons in the record of
an excluded candidate is that of `selectWith`. The record of a selection holds the requirements
of the excluded candidates as they were asked, with the printed text of their code in the
subject; `Offer.generate` reports it by reference (`Offer.report`).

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
and the function generated for the offer's plan, from which its feasible candidate was built.
-/
structure Offer.Selected (m : α → Nat) (need : Need Site α) (conv : Convention need.interface)
    where
  offer : Offer m need conv
  record : Record
  code : Code

/-- The tie rule that was applied: `leastName` when the decision of the record is
`tieBroken`, which only that rule gives (`selectWith_tieBroken`), and none otherwise. -/
def Offer.Selected.tieRule (s : Offer.Selected m need conv) : Option TieRule :=
  match s.record.decision with
  | .tieBroken _ _ => some .leastName
  | _ => none

/-- The feasible candidate of an offer together with the function it was built from. -/
private def Offer.feasible? (req : Request) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (o : Offer m need conv) : Option (Candidate × Code) :=
  match o.fit with
  | .fits h =>
    match Plan.code? ⟨o.chosen, h⟩ o.lowering name with
    | .ok code =>
      if available.contains o.chosen.site then
        some ({ name := o.chosen.name, subject := subject o.chosen.site code.print,
                values := o.values, claims,
                own := Plan.requirements req ⟨o.chosen, h⟩ o.lowering b code }, code)
      else none
    | .error _ => none
  | .unfit _ _ => none

/-- Each offer with a feasible candidate, with that candidate and its code, in the order of the
offers. -/
private def Offer.found (req : Request) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (offers : List (Offer m need conv)) : List (Offer m need conv × Candidate × Code) :=
  offers.filterMap fun o => (o.feasible? req b claims available name).map (o, ·)

/-- The first offer found whose candidate has the name `n`, with the record. -/
private def Offer.pick (found : List (Offer m need conv × Candidate × Code)) (record : Record)
    (n : String) : Except Record (Offer.Selected m need conv) :=
  match found.find? (·.2.1.name == n) with
  | some x => .ok { offer := x.1, record, code := x.2.2 }
  | none => .error record

/-- The offer of the name that the record of the selection decided on. -/
private def Offer.decideOn (found : List (Offer m need conv × Candidate × Code))
    (record : Record) : Except Record (Offer.Selected m need conv) :=
  match record.decision with
  | .chosen n _ => Offer.pick found record n
  | .tieBroken n _ => Offer.pick found record n
  | _ => .error record

/-- **The selection among the offers that can pass the check.** `selectWith` decides on the
feasible candidates; for a decision `chosen`, the offer of that candidate; for a decision
`tieBroken`, which only the rule `leastName` gives, the offer of the candidate that the rule
chose; with the record and the code of that candidate. For any other decision, the record. -/
def Offer.selectFeasible (req : Request) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (p : Assurance.Profile) (q : Quality.Requirement) (offers : List (Offer m need conv)) :
    Except Record (Offer.Selected m need conv) :=
  let found := Offer.found req b claims available name offers
  Offer.decideOn found (selectWith p q (found.map (·.2.1)))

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
private theorem Offer.feasibleCandidate_of_code {o : Offer m need conv} {hf : Fit need o.chosen}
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
private theorem Offer.check_of_feasible {o : Offer m need conv} {c : Candidate}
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
private theorem Offer.check_of_admitted {o : Offer m need conv} {c : Candidate}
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

/-- The names of the feasible candidates are distinct whenever the decision is not
`duplicateNames`. -/
theorem Offer.feasible_names_nodup {offers : List (Offer m need conv)} {dec : Decision}
    (hd : (selectWith p q (Offer.feasibleCandidates req b claims available name offers)).decision
      = dec) (hne : ∀ ns, dec ≠ .duplicateNames ns) :
    ((Offer.feasibleCandidates req b claims available name offers).map (·.name)).Nodup :=
  Classical.byContradiction fun hn => hne _ (hd ▸ selectWith_duplicateNames_iff.2 ⟨hn, rfl⟩)

/-! ## The candidates found, and the offer of a name -/

private theorem Offer.feasibleCandidate_eq (o : Offer m need conv) :
    o.feasibleCandidate req b claims available name =
      (o.feasible? req b claims available name).map (·.1) := by
  obtain ⟨r, l, fit⟩ := o
  cases fit with
  | unfit _ _ => rfl
  | fits h =>
    simp only [Offer.feasibleCandidate, Offer.toCandidate, Offer.code?, Offer.feasible?]
    cases Plan.code? ⟨r, h⟩ l name with
    | error e => rfl
    | ok code =>
      by_cases hs : available.contains r.site = true
      · simp only [Option.bind_some, hs, ↓reduceIte, Option.map_some]
        rfl
      · simp only [Option.bind_some, hs, Bool.false_eq_true, ↓reduceIte, Option.map_none]

private theorem Offer.feasible?_spec {o : Offer m need conv} {c : Candidate} {code : Code}
    (h : o.feasible? req b claims available name = some (c, code)) :
    o.feasibleCandidate req b claims available name = some c ∧
      ∃ hf : Fit need o.chosen, o.fit = .fits hf ∧
        Plan.code? ⟨o.chosen, hf⟩ o.lowering name = .ok code ∧
        c.subject = subject o.chosen.site code.print := by
  refine ⟨by rw [Offer.feasibleCandidate_eq, h]; rfl, ?_⟩
  obtain ⟨r, l, fit⟩ := o
  cases fit with
  | unfit _ _ => simp [Offer.feasible?] at h
  | fits hf =>
    refine ⟨hf, rfl, ?_⟩
    simp only [Offer.feasible?] at h
    cases hcode : Plan.code? ⟨r, hf⟩ l name with
    | error e => rw [hcode] at h; cases h
    | ok code' =>
      rw [hcode] at h
      by_cases hs : available.contains r.site = true
      · simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      · simp at h
        exact absurd (List.contains_iff_mem.2 h.1) hs

private theorem Offer.mem_found {offers : List (Offer m need conv)}
    {x : Offer m need conv × Candidate × Code}
    (hx : x ∈ Offer.found req b claims available name offers) :
    x.1 ∈ offers ∧ x.1.feasible? req b claims available name = some x.2 := by
  obtain ⟨o, ho, hox⟩ := List.mem_filterMap.1 hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hox
  exact ⟨ho, hy⟩

private theorem Offer.found_candidates {offers : List (Offer m need conv)} :
    (Offer.found req b claims available name offers).map (·.2.1) =
      Offer.feasibleCandidates req b claims available name offers := by
  unfold Offer.found Offer.feasibleCandidates
  rw [List.map_filterMap]
  congr 1
  funext o
  rw [Offer.feasibleCandidate_eq, Option.map_map]
  rfl

private theorem Offer.selectFeasible_eq {offers : List (Offer m need conv)} :
    Offer.selectFeasible req b claims available name p q offers =
      Offer.decideOn (Offer.found req b claims available name offers)
        (selectWith p q ((Offer.found req b claims available name offers).map (·.2.1))) :=
  rfl

private theorem Offer.pick_ok {found : List (Offer m need conv × Candidate × Code)}
    {record : Record} {n : String} {s : Offer.Selected m need conv}
    (h : Offer.pick found record n = .ok s) :
    ∃ x ∈ found, x.2.1.name = n ∧ s = { offer := x.1, record, code := x.2.2 } := by
  unfold Offer.pick at h
  split at h
  · next x hx =>
    cases h
    exact ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx, rfl⟩
  · cases h

private theorem Offer.pick_error {found : List (Offer m need conv × Candidate × Code)}
    {record r : Record} {n : String} (h : Offer.pick found record n = .error r) : r = record := by
  unfold Offer.pick at h
  split at h
  · cases h
  · cases h
    rfl

private theorem Offer.pick_isSome {found : List (Offer m need conv × Candidate × Code)}
    {record : Record} {n : String} (h : ∃ x ∈ found, x.2.1.name = n) :
    ∃ s, Offer.pick found record n = .ok s := by
  obtain ⟨x, hx, hn⟩ := h
  unfold Offer.pick
  cases hf : found.find? (·.2.1.name == n) with
  | some y => exact ⟨_, rfl⟩
  | none => exact absurd (List.find?_eq_none.1 hf x hx) (by simp [hn])

/-- On lists whose keys are distinct, the first element with a key does not depend on the
order. -/
private theorem Offer.find?_perm {β : Type} {key : β → String} {l l' : List β} {n : String}
    (hp : l.Perm l') (hnd : (l.map key).Nodup) :
    l.find? (key · == n) = l'.find? (key · == n) := by
  cases h1 : l.find? (key · == n) with
  | none =>
    symm
    rw [List.find?_eq_none] at h1 ⊢
    exact fun x hx => h1 x (hp.mem_iff.2 hx)
  | some x =>
    have hx := List.mem_of_find?_eq_some h1
    have hpx := List.find?_some h1
    cases h2 : l'.find? (key · == n) with
    | none =>
      rw [List.find?_eq_none] at h2
      exact absurd hpx (h2 x (hp.mem_iff.1 hx))
    | some y =>
      have hy := List.mem_of_find?_eq_some h2
      have hpy := List.find?_some h2
      simp only [beq_iff_eq] at hpx hpy
      exact congrArg some (eq_of_map_nodup hnd hx (hp.mem_iff.2 hy) (hpx.trans hpy.symm))

private theorem Offer.decideOn_ok {found : List (Offer m need conv × Candidate × Code)}
    {record : Record} {s : Offer.Selected m need conv} (h : Offer.decideOn found record = .ok s) :
    s.record = record ∧
      ∃ x ∈ found, s.offer = x.1 ∧ s.code = x.2.2 ∧
        ((∃ d, record.decision = .chosen x.2.1.name d) ∨
          ∃ names, record.decision = .tieBroken x.2.1.name names) := by
  unfold Offer.decideOn at h
  split at h
  · next n d hd =>
    obtain ⟨x, hx, hn, rfl⟩ := Offer.pick_ok h
    exact ⟨rfl, x, hx, rfl, rfl, .inl ⟨d, by rw [hn]; exact hd⟩⟩
  · next n names hd =>
    obtain ⟨x, hx, hn, rfl⟩ := Offer.pick_ok h
    exact ⟨rfl, x, hx, rfl, rfl, .inr ⟨names, by rw [hn]; exact hd⟩⟩
  · cases h

private theorem Offer.decideOn_error {found : List (Offer m need conv × Candidate × Code)}
    {record r : Record} (h : Offer.decideOn found record = .error r) : r = record := by
  unfold Offer.decideOn at h
  split at h
  · exact Offer.pick_error h
  · exact Offer.pick_error h
  · cases h
    rfl

/-! ## The selected offer -/

/-- **The offer that the feasible selection returns can pass the check, and passes it.** When
`Offer.selectFeasible` returns `s`: the offer is one of `offers`; the record is that of
`selectWith` on the feasible candidates; the offer's feasible candidate has its realization's
name, the claims given, no reason to be excluded, and the site with the printed text of
`s.code` as its subject; either it was chosen and no tie rule was applied, or the rule
`leastName`, stated by the requirement, broke a tie in its favour. The offer fits, `s.code` is
the function `Plan.code?` generates for its plan, its site is available, the claims meet the
plan's requirement on its realization's claim and every further requirement of the request,
and its plan passes `Plan.check` with `s.code`, with the same claims. -/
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
        c.subject = subject s.offer.chosen.site s.code.print ∧
        ∃ hf : Fit need s.offer.chosen,
          s.offer.fit = .fits hf ∧
          Plan.code? ⟨s.offer.chosen, hf⟩ s.offer.lowering name = .ok s.code ∧
          s.offer.chosen.site ∈ available ∧
          (Plan.claimRequirement req ⟨s.offer.chosen, hf⟩ s.offer.lowering b s.code).Satisfied
            claims ∧
          (∀ f ∈ req.further, f.requirement.Satisfied claims) ∧
          Plan.check req claims available ⟨s.offer.chosen, hf⟩ s.offer.lowering b name =
            .ok s.code := by
  rw [Offer.selectFeasible_eq] at h
  obtain ⟨hrec, ⟨o, c, code⟩, hx, ho, hcode, hdec⟩ := Offer.decideOn_ok h
  rw [Offer.found_candidates] at hrec hdec
  obtain ⟨hxo, hxf⟩ := Offer.mem_found hx
  obtain ⟨hfc, hf0, _, hpc, hsub⟩ := Offer.feasible?_spec hxf
  have hcm : c ∈ Offer.feasibleCandidates req b claims available name offers :=
    List.mem_filterMap.2 ⟨o, hxo, hfc⟩
  have hnd : ((Offer.feasibleCandidates req b claims available name offers).map
      (·.name)).Nodup := by
    rcases hdec with ⟨d, hd⟩ | ⟨names, hd⟩
    · exact Offer.feasible_names_nodup hd fun _ => Decision.noConfusion
    · exact Offer.feasible_names_nodup hd fun _ => Decision.noConfusion
  have he : exclusions q (c.facts p) = [] := by
    rcases hdec with ⟨d, hd⟩ | ⟨names, hd⟩
    · obtain ⟨c0, hc0, hn0, he0⟩ := selectWith_chosen_mem hd
      obtain rfl := eq_of_map_nodup hnd hc0 hcm hn0
      exact he0
    · obtain ⟨_, hmem, _, hall⟩ := selectWith_tieBroken hd
      obtain ⟨c0, hc0, hn0, he0⟩ := hall _ hmem
      obtain rfl := eq_of_map_nodup hnd hc0 hcm hn0
      exact he0
  obtain ⟨offer, record, scode⟩ := s
  simp only at ho hcode hrec ⊢
  subst ho hcode hrec
  obtain ⟨_, _, _, _, _, _, hn, _, _, hcl, _⟩ := Offer.feasibleCandidate_spec hfc
  obtain ⟨hf, code', hfit, hcode', hs, hcr, hfur, hchk⟩ := Offer.check_of_admitted hfc he
  obtain rfl : code' = scode := Except.ok.inj (hcode'.symm.trans hpc)
  refine ⟨hxo, rfl, c, hfc, hn, hcl, he, ?_, hsub, hf, hfit, hcode', hs, hcr, hfur, hchk⟩
  rcases hdec with ⟨d, hd⟩ | ⟨names, hd⟩
  · exact .inl ⟨d, hd, by unfold Offer.Selected.tieRule; rw [hd]⟩
  · exact .inr ⟨names, hd, (selectWith_tieBroken hd).1, by unfold Offer.Selected.tieRule; rw [hd]⟩

/-- **A refusal holds the record of the selection.** When `Offer.selectFeasible` returns no
offer, it returns the record of `selectWith` on the feasible candidates. -/
theorem Offer.selectFeasible_error {offers : List (Offer m need conv)} {r : Record}
    (h : Offer.selectFeasible req b claims available name p q offers = .error r) :
    r = selectWith p q (Offer.feasibleCandidates req b claims available name offers) := by
  rw [Offer.selectFeasible_eq] at h
  rw [Offer.decideOn_error h, Offer.found_candidates]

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
private theorem Offer.selectFeasible_tieBroken {offers : List (Offer m need conv)}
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

/-- A name that the selection decided on, of a feasible candidate, gives its offer. -/
private theorem Offer.selectFeasible_of_decided {offers : List (Offer m need conv)} {n : String}
    (hc : ∃ c ∈ Offer.feasibleCandidates req b claims available name offers, c.name = n)
    (hd : (∃ d, (selectWith p q (Offer.feasibleCandidates req b claims available name
        offers)).decision = .chosen n d) ∨
      ∃ names, (selectWith p q (Offer.feasibleCandidates req b claims available name
        offers)).decision = .tieBroken n names) :
    ∃ s, Offer.selectFeasible req b claims available name p q offers = .ok s ∧
      s.offer.chosen.name = n := by
  obtain ⟨c, hcm, hn⟩ := hc
  rw [← Offer.found_candidates] at hcm hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcm
  obtain ⟨s, hs⟩ := Offer.pick_isSome (record := selectWith p q
    ((Offer.found req b claims available name offers).map (·.2.1))) ⟨x, hx, hn⟩
  refine ⟨s, ?_, ?_⟩
  · rw [Offer.selectFeasible_eq]
    unfold Offer.decideOn
    rcases hd with ⟨d, hd⟩ | ⟨names, hd⟩
    · simp only [hd]
      exact hs
    · simp only [hd]
      exact hs
  · obtain ⟨⟨o, c', code⟩, hx', hn', rfl⟩ := Offer.pick_ok hs
    obtain ⟨_, hxf⟩ := Offer.mem_found hx'
    obtain ⟨hfc, _⟩ := Offer.feasible?_spec hxf
    obtain ⟨_, _, _, _, _, _, hname, _⟩ := Offer.feasibleCandidate_spec hfc
    exact hname.symm.trans hn'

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
  obtain ⟨s, hs, hname⟩ := Offer.selectFeasible_of_decided ⟨c, hc, hn⟩ (.inl ⟨d, hd⟩)
  obtain ⟨_, hrec, _⟩ := Offer.selectFeasible_ok hs
  refine ⟨s, hs, hname, ?_⟩
  unfold Offer.Selected.tieRule
  rw [hrec, hd]

/-- **A tie broken by the rule `leastName` returns an offer.** When `selectWith` breaks a tie
among the feasible candidates in favour of `n`, `Offer.selectFeasible` returns an offer with
that name, with the rule recorded. -/
private theorem Offer.selectFeasible_of_tieBroken {offers : List (Offer m need conv)}
    {n : String} {names : List String}
    (hd : (selectWith p q (Offer.feasibleCandidates req b claims available name offers)).decision
      = .tieBroken n names) :
    ∃ s, Offer.selectFeasible req b claims available name p q offers = .ok s ∧
      s.offer.chosen.name = n ∧ s.tieRule = some .leastName := by
  obtain ⟨_, hmem, _, hall⟩ := selectWith_tieBroken hd
  obtain ⟨c, hc, hn, _⟩ := hall n hmem
  obtain ⟨s, hs, hname⟩ := Offer.selectFeasible_of_decided ⟨c, hc, hn⟩ (.inr ⟨names, hd⟩)
  obtain ⟨_, hrec, _⟩ := Offer.selectFeasible_ok hs
  refine ⟨s, hs, hname, ?_⟩
  unfold Offer.Selected.tieRule
  rw [hrec, hd]

/-- **The order of the offers does not matter.** -/
theorem Offer.selectFeasible_perm {offers offers' : List (Offer m need conv)}
    (hp : offers.Perm offers') :
    Offer.selectFeasible req b claims available name p q offers =
      Offer.selectFeasible req b claims available name p q offers' := by
  rw [Offer.selectFeasible_eq, Offer.selectFeasible_eq]
  have hfp : (Offer.found req b claims available name offers).Perm
      (Offer.found req b claims available name offers') := hp.filterMap _
  have hrec : selectWith p q ((Offer.found req b claims available name offers).map (·.2.1)) =
      selectWith p q ((Offer.found req b claims available name offers').map (·.2.1)) :=
    selectWith_perm (hfp.map _)
  have hkeys : ((Offer.found req b claims available name offers).map (·.2.1.name)) =
      (Offer.feasibleCandidates req b claims available name offers).map (·.name) := by
    rw [← Offer.found_candidates, List.map_map]
    rfl
  rw [hrec]
  unfold Offer.decideOn
  cases hd : (selectWith p q
    ((Offer.found req b claims available name offers').map (·.2.1))).decision with
  | chosen n d =>
    have hnd := Offer.feasible_names_nodup (dec := (selectWith p q
      ((Offer.found req b claims available name offers').map (·.2.1))).decision)
      (by rw [← Offer.found_candidates, hrec]) (by rw [hd]; exact fun _ => Decision.noConfusion)
    simp only [Offer.pick]
    rw [Offer.find?_perm hfp (hkeys ▸ hnd)]
  | tieBroken n names =>
    have hnd := Offer.feasible_names_nodup (dec := (selectWith p q
      ((Offer.found req b claims available name offers').map (·.2.1))).decision)
      (by rw [← Offer.found_candidates, hrec]) (by rw [hd]; exact fun _ => Decision.noConfusion)
    simp only [Offer.pick]
    rw [Offer.find?_perm hfp (hkeys ▸ hnd)]
  | _ => rfl

end Evidentc.Realization
