import Evidentc.Realization.Offer

/-!
# Collecting offers by their candidate identity, and the candidates of a selection

`Offer.collect offers` keeps one offer for each `CandidateId` of the input, or reports the
collisions:

* offers with one `CandidateId` are one candidate. They are merged only when their **entry
  summaries** are equal: the list, entry by entry, of the claim id, the tag of the fit (`fits`,
  `unfit` with its reason, `unknown` with its reason), whether a proof is present, and the
  accuracy of the contract (`Offer.summary`). So the values of a merged candidate, read from the
  accuracy, do not depend on which offer comes first. The representative is the first such
  offer of the input, and the others are dropped: nothing they carry is used. Their labels may
  differ, since a label is not part of the identity;
* when the summaries of two offers with one `CandidateId` differ, that is a `Collision`, with the
  `CandidateId` and the labels of its offers. No offer is picked: the result is the list of every
  collision, and no offer at all is returned (`collect_error_iff`, `collect_error_mem`).

When the result is a list of offers (`collect_ok_*`), each is an offer of the input, the first
with its `CandidateId`, no two share a `CandidateId`, every `CandidateId` of the input is that of
one of them, and every offer of the input with its `CandidateId` has its summary.

`Offer.toCandidate o name claims` is the candidate of the selection for an offer, keyed by its
`CandidateId`. It is formed only when exactly one entry of the offer fits (`Offer.fitting`): its
values are that entry's (`Offer.values`), and its subject is the site with the text of the
function that the offer generates under `name` (`Offer.code?`). With no fitting entry the offer
is not a candidate (`noFit`); with two or more it is reported as `ambiguous`, since which entry
builds the values is open (Q-i8); when the code is not generated, `notGenerated`. No entry is
ever picked among several. `toCandidate` is public because the selection over the feasible
offers is built in another module (`Evidentc.Realization.Feasible`, the next step).

**What is stated, and what is not.**

* The summary compares claim ids, fit tags, the presence of proofs and accuracies, but not the
  domains of the contracts: a domain is a predicate, and comparing it needs a tag (Q-i3). Two
  entries with one summary may therefore state different domains, and a difference in the
  domain alone is not a collision.
* `collect` reads no claim. A refutation is a record of evidence, and is judged by the assurance
  model when the asks of a candidate are checked (identity rule 4), downstream of `collect`: it
  neither causes a collision nor hides one, and a merged candidate is asked about with all the
  claims at hand.
* Two offers with different `CandidateId`s may print the same subject (the printer is not proved
  injective); the selection refuses them with `duplicateSubjects`.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-! ## Summaries -/

/-- The tag of a fit decision: the case and its reason, without the proof. -/
inductive FitTag where
  | fits
  | unfit (why : FitReason)
  | unknown (why : FitReason)
  deriving DecidableEq, Repr

/-- The tag of a fit decision. -/
def FitDecision.tag {c : Contract m need.interface} {s : Site} : FitDecision need c s → FitTag
  | .fits _ => .fits
  | .unfit why _ => .unfit why
  | .unknown why => .unknown why

/-- What is compared of an entry when offers with one `CandidateId` are merged. -/
structure EntrySummary where
  claim : String
  fit : FitTag
  proven : Bool
  accuracy : Accuracy
  deriving DecidableEq, Repr

/-- The summary of an entry: its claim id, the tag of its fit, whether a proof is present, and
the accuracy of its contract. -/
def Entry.summary {impl : Implementation need.interface} {s : Site} (e : Entry m need impl s) :
    EntrySummary :=
  ⟨e.claim, e.fit.tag, e.proof.isSome, e.contract.accuracy⟩

/-- The summary of an offer: those of its entries, in order. -/
def Offer.summary (o : Offer m need conv) : List EntrySummary := o.entries.map (·.summary)

/-! ## Collecting -/

/-- Two offers with one `CandidateId` and different summaries: the `CandidateId`, and the labels
of every offer of the input with it, for reports. -/
structure Collision where
  id : CandidateId
  labels : List String
  deriving DecidableEq

/-- The keys of a list, each once, in the order of their first occurrence. -/
def firstKeys : List CandidateId → List CandidateId
  | [] => []
  | k :: ks => k :: (firstKeys ks).filter (· != k)

theorem mem_firstKeys {k : CandidateId} : ∀ {l : List CandidateId}, k ∈ firstKeys l ↔ k ∈ l
  | [] => by simp [firstKeys]
  | k' :: ks => by
    simp only [firstKeys, List.mem_cons, List.mem_filter, mem_firstKeys, bne_iff_ne, ne_eq]
    by_cases h : k = k' <;> simp [h]

theorem firstKeys_nodup : ∀ (l : List CandidateId), (firstKeys l).Nodup
  | [] => List.nodup_nil
  | k :: ks => by
    simp only [firstKeys]
    exact List.nodup_cons.2 ⟨by simp, (firstKeys_nodup ks).filter _⟩

/-- The offers of the input with the `CandidateId` `id`, in order. -/
def Offer.withId (offers : List (Offer m need conv)) (id : CandidateId) :
    List (Offer m need conv) :=
  offers.filter (·.candidateId == id)

/-- The outcome for one `CandidateId`: the first offer with it, when every offer with it has its
summary, and otherwise the collision. -/
def Offer.classify (offers : List (Offer m need conv)) (id : CandidateId) :
    Except Collision (Offer m need conv) :=
  match Offer.withId offers id with
  | [] => .error ⟨id, []⟩
  | o :: rest =>
    if rest.all (·.summary == o.summary) then .ok o
    else .error ⟨id, (o :: rest).map (·.label)⟩

/-- The errors of a list of outcomes. -/
def errorsOf {ε β : Type} (rs : List (Except ε β)) : List ε :=
  rs.filterMap fun | .error e => some e | .ok _ => none

/-- The values of a list of outcomes. -/
def valuesOf {ε β : Type} (rs : List (Except ε β)) : List β :=
  rs.filterMap fun | .ok b => some b | .error _ => none

/-- The outcome for each `CandidateId` of the input, in the order of first occurrence. -/
def Offer.outcomes (offers : List (Offer m need conv)) :
    List (Except Collision (Offer m need conv)) :=
  (firstKeys (offers.map Offer.candidateId)).map (Offer.classify offers)

/-- **Collect the offers by `CandidateId`**: one offer for each, or every collision. -/
def Offer.collect (offers : List (Offer m need conv)) :
    Except (List Collision) (List (Offer m need conv)) :=
  match errorsOf (Offer.outcomes offers) with
  | [] => .ok (valuesOf (Offer.outcomes offers))
  | cs => .error cs

theorem mem_errorsOf {ε β : Type} {rs : List (Except ε β)} {e : ε} :
    e ∈ errorsOf rs ↔ .error e ∈ rs := by
  simp only [errorsOf, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, he⟩
    cases r <;> simp at he
    exact he ▸ hr
  · exact fun h => ⟨_, h, rfl⟩

theorem mem_valuesOf {ε β : Type} {rs : List (Except ε β)} {b : β} :
    b ∈ valuesOf rs ↔ .ok b ∈ rs := by
  simp only [valuesOf, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hb⟩
    cases r <;> simp at hb
    exact hb ▸ hr
  · exact fun h => ⟨_, h, rfl⟩

theorem mem_withId {offers : List (Offer m need conv)} {id : CandidateId} {o : Offer m need conv} :
    o ∈ Offer.withId offers id ↔ o ∈ offers ∧ o.candidateId = id := by
  simp [Offer.withId]

/-- An offer kept for `id` is the first offer of the input with `id`, and every offer with `id`
has its summary. -/
theorem Offer.classify_ok {offers : List (Offer m need conv)} {id : CandidateId}
    {o : Offer m need conv} (h : Offer.classify offers id = .ok o) :
    Offer.withId offers id = o :: (Offer.withId offers id).tail ∧
      ∀ o' ∈ offers, o'.candidateId = id → o'.summary = o.summary := by
  unfold Offer.classify at h
  generalize hw : Offer.withId offers id = w at h
  match w, h with
  | o₀ :: rest, h =>
    simp only at h
    split at h
    · next hall =>
      obtain rfl : o₀ = o := Except.ok.inj h
      refine ⟨rfl, fun o' ho' hid => ?_⟩
      have : o' ∈ Offer.withId offers id := mem_withId.2 ⟨ho', hid⟩
      rw [hw] at this
      rcases List.mem_cons.1 this with rfl | hr
      · rfl
      · exact beq_iff_eq.1 (List.all_eq_true.1 hall o' hr)
    · cases h

/-- A collision for a `CandidateId` of the input: two of its offers have different summaries. -/
theorem Offer.classify_error {offers : List (Offer m need conv)} {id : CandidateId} {c : Collision}
    (hid : id ∈ offers.map Offer.candidateId) (h : Offer.classify offers id = .error c) :
    c.id = id ∧ ∃ o ∈ offers, ∃ o' ∈ offers, o.candidateId = id ∧ o'.candidateId = id ∧
      o.summary ≠ o'.summary := by
  obtain ⟨o₁, ho₁, rfl⟩ := List.mem_map.1 hid
  unfold Offer.classify at h
  generalize hw : Offer.withId offers o₁.candidateId = w at h
  match w, h with
  | [], _ =>
    have : o₁ ∈ ([] : List (Offer m need conv)) := hw ▸ mem_withId.2 ⟨ho₁, rfl⟩
    cases this
  | o₀ :: rest, h =>
    simp only at h
    split at h
    · cases h
    · next hall =>
      cases h
      refine ⟨rfl, ?_⟩
      obtain ⟨o', hr, hne⟩ : ∃ o' ∈ rest, ¬ (o'.summary == o₀.summary) = true := by
        simpa using hall
      have h0 := mem_withId.1 (hw ▸ List.mem_cons_self .. : o₀ ∈ Offer.withId offers _)
      have h1 := mem_withId.1 (hw ▸ List.mem_cons_of_mem _ hr : o' ∈ Offer.withId offers _)
      exact ⟨o', h1.1, o₀, h0.1, h1.2, h0.2, fun he => hne (beq_iff_eq.2 he)⟩

/-- **The offers collected are offers of the input**, each the first of the input with its
`CandidateId`, and every offer of the input with that `CandidateId` has its summary: the dropped
duplicates had equal summaries. -/
theorem Offer.collect_ok_mem {offers os : List (Offer m need conv)}
    (h : Offer.collect offers = .ok os) {o : Offer m need conv} (ho : o ∈ os) :
    o ∈ offers ∧ (Offer.withId offers o.candidateId).head? = some o ∧
      ∀ o' ∈ offers, o'.candidateId = o.candidateId → o'.summary = o.summary := by
  unfold Offer.collect at h
  split at h
  · next he =>
    cases h
    obtain ⟨k, -, hk⟩ := List.mem_map.1 (mem_valuesOf.1 ho)
    have hc := Offer.classify_ok hk
    have hm : o ∈ Offer.withId offers k := by rw [hc.1]; exact List.mem_cons_self ..
    obtain ⟨hmo, hid⟩ := mem_withId.1 hm
    subst hid
    exact ⟨hmo, by rw [hc.1]; rfl, hc.2⟩
  · cases h

/-- The `CandidateId`s of the values of the outcomes are a sublist of the keys. -/
private theorem valuesOf_sublist (offers : List (Offer m need conv)) :
    ∀ ks : List CandidateId,
      ((valuesOf (ks.map (Offer.classify offers))).map Offer.candidateId).Sublist ks
  | [] => List.Sublist.slnil
  | k :: ks => by
    have ih := valuesOf_sublist offers ks
    cases hk : Offer.classify offers k with
    | error c =>
      simp only [valuesOf, List.map_cons, List.filterMap_cons, hk] at ih ⊢
      exact ih.cons _
    | ok o =>
      simp only [valuesOf, List.map_cons, List.filterMap_cons, hk, List.map_cons] at ih ⊢
      have hid : o.candidateId = k := (mem_withId.1 (by
        rw [(Offer.classify_ok hk).1]; exact List.mem_cons_self ..)).2
      rw [hid]
      exact ih.cons_cons _

/-- **No two offers collected share a `CandidateId`.** -/
theorem Offer.collect_ok_nodup {offers os : List (Offer m need conv)}
    (h : Offer.collect offers = .ok os) : (os.map Offer.candidateId).Nodup := by
  unfold Offer.collect at h
  split at h
  · cases h
    exact (valuesOf_sublist offers _).nodup (firstKeys_nodup _)
  · cases h

/-- **Nothing is dropped silently**: every `CandidateId` of the input is that of an offer
collected. -/
theorem Offer.collect_ok_complete {offers os : List (Offer m need conv)}
    (h : Offer.collect offers = .ok os) {o' : Offer m need conv} (ho' : o' ∈ offers) :
    ∃ o ∈ os, o.candidateId = o'.candidateId := by
  unfold Offer.collect at h
  split at h
  · next he =>
    cases h
    have hk : o'.candidateId ∈ firstKeys (offers.map Offer.candidateId) :=
      mem_firstKeys.2 (List.mem_map_of_mem ho')
    cases hc : Offer.classify offers o'.candidateId with
    | error c =>
      have : c ∈ errorsOf (Offer.outcomes offers) :=
        mem_errorsOf.2 (List.mem_map.2 ⟨_, hk, hc⟩)
      rw [he] at this
      cases this
    | ok o =>
      refine ⟨o, mem_valuesOf.2 (List.mem_map.2 ⟨_, hk, hc⟩), ?_⟩
      exact (mem_withId.1 (by rw [(Offer.classify_ok hc).1]; exact List.mem_cons_self ..)).2
  · cases h

/-- **A collision is reported exactly when** two offers of the input with one `CandidateId` have
different summaries; then no offer is returned. -/
theorem Offer.collect_error_iff {offers : List (Offer m need conv)} :
    (∃ cs, Offer.collect offers = .error cs) ↔
      ∃ o ∈ offers, ∃ o' ∈ offers, o.candidateId = o'.candidateId ∧ o.summary ≠ o'.summary := by
  constructor
  · rintro ⟨cs, h⟩
    unfold Offer.collect at h
    split at h
    · cases h
    · next he =>
      obtain ⟨c, hc⟩ : ∃ c, c ∈ errorsOf (Offer.outcomes offers) := by
        cases hl : errorsOf (Offer.outcomes offers) with
        | nil => exact absurd hl he
        | cons c _ => exact ⟨c, List.mem_cons_self ..⟩
      obtain ⟨k, hk, hck⟩ := List.mem_map.1 (mem_errorsOf.1 hc)
      obtain ⟨-, o, ho, o', ho', h1, h2, hne⟩ := Offer.classify_error (mem_firstKeys.1 hk) hck
      exact ⟨o, ho, o', ho', h1.trans h2.symm, hne⟩
  · rintro ⟨o, ho, o', ho', hid, hne⟩
    have hk : o.candidateId ∈ firstKeys (offers.map Offer.candidateId) :=
      mem_firstKeys.2 (List.mem_map_of_mem ho)
    cases hc : Offer.classify offers o.candidateId with
    | ok o₀ =>
      have hs := (Offer.classify_ok hc).2
      exact absurd ((hs o ho rfl).trans (hs o' ho' hid.symm).symm) hne
    | error c =>
      have hmem : c ∈ errorsOf (Offer.outcomes offers) :=
        mem_errorsOf.2 (List.mem_map.2 ⟨_, hk, hc⟩)
      unfold Offer.collect
      split
      · next he => rw [he] at hmem; cases hmem
      · exact ⟨_, rfl⟩

/-- **Each collision reported** names a `CandidateId` of two offers of the input with different
summaries. -/
theorem Offer.collect_error_mem {offers : List (Offer m need conv)} {cs : List Collision}
    (h : Offer.collect offers = .error cs) {c : Collision} (hc : c ∈ cs) :
    ∃ o ∈ offers, ∃ o' ∈ offers, o.candidateId = c.id ∧ o'.candidateId = c.id ∧
      o.summary ≠ o'.summary := by
  unfold Offer.collect at h
  split at h
  · cases h
  · next he =>
    cases h
    obtain ⟨k, hk, hck⟩ := List.mem_map.1 (mem_errorsOf.1 hc)
    obtain ⟨hcid, o, ho, o', ho', h1, h2, hne⟩ := Offer.classify_error (mem_firstKeys.1 hk) hck
    exact ⟨o, ho, o', ho', hcid ▸ h1, hcid ▸ h2, hne⟩

/-! ## The candidate of an offer -/

/-- The entries of the offer that fit, in order, with the proof that they fit. -/
def Offer.fitting (o : Offer m need conv) : List o.Fitting :=
  o.entries.attach.filterMap fun e =>
    match h : e.1.fit with
    | .fits hf => some ⟨e.1, e.2, hf, h⟩
    | _ => none

/-- Why an offer is not a candidate. -/
inductive Unformed where
  /-- No entry of the offer fits. -/
  | noFit
  /-- Several entries fit, this many: which one builds the values is open (Q-i8). -/
  | ambiguous (n : Nat)
  /-- The function of the offer is not generated. -/
  | notGenerated (r : Refusal)
  deriving DecidableEq, Repr

/-- **The candidate of the selection for an offer**, keyed by its `CandidateId`, with the values
of its one fitting entry, the subject of the function it generates under `name`, and the claims
at hand. -/
def Offer.toCandidate (o : Offer m need conv) (name : String) (claims : List Assurance.Claim) :
    Except Unformed (Selection.Candidate CandidateId) :=
  match o.fitting with
  | [] => .error .noFit
  | [e] =>
    match o.code? name with
    | .ok code =>
      .ok { key := o.candidateId, subject := subject o.site code.print, values := o.values e,
            claims }
    | .error r => .error (.notGenerated r)
  | fs => .error (.ambiguous fs.length)

/-- **A candidate comes from the unique fitting entry**: its key is the offer's `CandidateId`, its
values are those of the one entry that fits, its subject is that of the function the offer
generates, and its claims are those given. -/
theorem Offer.toCandidate_ok {o : Offer m need conv} {name : String}
    {claims : List Assurance.Claim} {c : Selection.Candidate CandidateId}
    (h : o.toCandidate name claims = .ok c) :
    ∃ e, o.fitting = [e] ∧ ∃ code, o.code? name = .ok code ∧
      c = { key := o.candidateId, subject := subject o.site code.print, values := o.values e,
            claims } := by
  unfold Offer.toCandidate at h
  split at h
  · cases h
  · next e he =>
    split at h
    · next code hcode => cases h; exact ⟨e, he, code, hcode, rfl⟩
    · cases h
  · cases h

/-- With two fitting entries or more, the offer is reported as `ambiguous`, and is not a
candidate. -/
theorem Offer.toCandidate_ambiguous {o : Offer m need conv} (name : String)
    (claims : List Assurance.Claim) (h : 2 ≤ o.fitting.length) :
    o.toCandidate name claims = .error (.ambiguous o.fitting.length) := by
  unfold Offer.toCandidate
  split
  · next he => rw [he] at h; cases h
  · next e he => rw [he] at h; simp at h
  · rfl

/-- With no fitting entry, the offer is not a candidate. -/
theorem Offer.toCandidate_noFit {o : Offer m need conv} (name : String)
    (claims : List Assurance.Claim) (h : o.fitting = []) :
    o.toCandidate name claims = .error .noFit := by
  unfold Offer.toCandidate
  rw [h]

/-- **The fitting entries are the entries that fit**: an entry of the offer is listed exactly
when its fit is `fits`. -/
theorem Offer.mem_fitting {o : Offer m need conv} {e : Entry m need o.impl o.site} :
    (∃ x ∈ o.fitting, x.1 = e) ↔ e ∈ o.entries ∧ ∃ h, e.fit = .fits h := by
  simp only [Offer.fitting, List.mem_filterMap, List.mem_attach, true_and]
  constructor
  · rintro ⟨x, ⟨⟨e', he'⟩, hsome⟩, rfl⟩
    revert hsome
    split
    · next hf hfe => intro hs; cases hs; exact ⟨he', hf, hfe⟩
    · intro hs; cases hs
  · rintro ⟨he, hf, hfe⟩
    refine ⟨⟨e, he, hf, hfe⟩, ⟨⟨e, he⟩, ?_⟩, rfl⟩
    split
    · next hf' hfe' => rfl
    · next hn => exact absurd hfe (hn hf)

end Evidentc.Realization
