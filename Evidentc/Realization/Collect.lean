import Evidentc.Realization.Offer

/-!
# Collecting offers by their candidate identity, and the candidates of a selection

`Offer.collect offers` returns the offers when no two of them share a `CandidateId`, or reports
the collisions. **Nothing is merged**:

* two or more offers with one `CandidateId` are a `Collision`, with the `CandidateId` and the
  labels of all of them, in the order of strings (`sortLabels`), whatever else the offers state.
  No offer is picked: the result is the list of every collision, and no offer at all is returned
  (`collect_error_iff`, `collect_error_mem`, `collect_error_complete`);
* so the contract of a candidate, with its domain and its proof, is that of the one offer with
  its `CandidateId`, and never depends on the order of the input. An earlier version merged
  offers whose entries agreed on claim ids, fit tags, proofs present and accuracies; but the
  domain of a contract is a predicate, which is not compared (it needs a tag, Q-i3), so two
  offers merged that way could state different domains, and which one was kept depended on the
  order.

When the result is a list of offers (`collect_ok_iff`), it is the input itself, in its order
(`collect_ok_eq`): no two share a `CandidateId` (`collect_ok_nodup`), each is the only offer of
the input with its `CandidateId` (`collect_ok_mem`), and every offer of the input is returned
(`collect_ok_complete`).

`Offer.toCandidate o name claims` is the candidate of the selection for an offer, keyed by its
`CandidateId`. It is formed only when exactly one entry of the offer fits (`Offer.fitting`): its
values are that entry's (`Offer.values`), and its subject is the site with the text of the
function that the offer generates under `name` (`Offer.code?`). With no fitting entry the offer
is not a candidate (`noFit`); with two or more it is reported as `ambiguous`, since which entry
builds the values is open (Q-i8); when the code is not generated, `notGenerated`. No entry is
ever picked among several. `toCandidate` is public because the selection over the feasible
offers is built in another module (`Evidentc.Realization.Feasible`, the next step).

**What is stated, and what is not.**

* Exact duplicates collide too. An offer carries proofs and contracts whose domains are
  predicates, so two offers with one `CandidateId` that state the same thing cannot be told
  apart from two that differ only in a domain; both are refused, and a caller removes its own
  duplicates before `collect`.
* `collect` reads no claim. A refutation is a record of evidence, and is judged by the assurance
  model when the asks of a candidate are checked (identity rule 4), downstream of `collect`: it
  neither causes a collision nor hides one.
* Two offers with different `CandidateId`s may print the same subject (the printer is not proved
  injective); the selection refuses them with `duplicateSubjects`.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-! ## Collecting -/

/-- Two or more offers with one `CandidateId`: the `CandidateId`, and the labels of every offer
of the input with it, sorted, for reports. -/
structure Collision where
  id : CandidateId
  labels : List String
  deriving DecidableEq

/-- The keys of a list, each once, in the order of their first occurrence. -/
def Internal.firstKeys : List CandidateId → List CandidateId
  | [] => []
  | k :: ks => k :: (Internal.firstKeys ks).filter (· != k)

theorem Internal.mem_firstKeys {k : CandidateId} :
    ∀ {l : List CandidateId}, k ∈ Internal.firstKeys l ↔ k ∈ l
  | [] => by simp [Internal.firstKeys]
  | k' :: ks => by
    simp only [Internal.firstKeys, List.mem_cons, List.mem_filter, Internal.mem_firstKeys,
      bne_iff_ne, ne_eq]
    by_cases h : k = k' <;> simp [h]

theorem Internal.firstKeys_nodup : ∀ (l : List CandidateId), (Internal.firstKeys l).Nodup
  | [] => List.nodup_nil
  | k :: ks => by
    simp only [Internal.firstKeys]
    exact List.nodup_cons.2 ⟨by simp, (Internal.firstKeys_nodup ks).filter _⟩

/-- The offers of the input with the `CandidateId` `id`, in order. -/
def Internal.Offer.withId (offers : List (Offer m need conv)) (id : CandidateId) :
    List (Offer m need conv) :=
  offers.filter (·.candidateId == id)

/-- Labels in the order of strings (`Selection.KeyOrder.string`). -/
def Internal.sortLabels (l : List String) : List String :=
  l.mergeSort fun a b => Selection.KeyOrder.string.le a b

/-- The outcome for one `CandidateId`: its offer, when exactly one offer of the input has it,
and otherwise the collision, with the labels of all of them, sorted. -/
def Internal.Offer.classify (offers : List (Offer m need conv)) (id : CandidateId) :
    Except Collision (Offer m need conv) :=
  match Internal.Offer.withId offers id with
  | [o] => .ok o
  | os => .error ⟨id, Internal.sortLabels (os.map (·.label))⟩

/-- The errors of a list of outcomes. -/
def Internal.errorsOf {ε β : Type} (rs : List (Except ε β)) : List ε :=
  rs.filterMap fun | .error e => some e | .ok _ => none

/-- The outcome for each `CandidateId` of the input, in the order of first occurrence. -/
def Internal.Offer.outcomes (offers : List (Offer m need conv)) :
    List (Except Collision (Offer m need conv)) :=
  (Internal.firstKeys (offers.map Offer.candidateId)).map (Internal.Offer.classify offers)

/-- **Collect the offers by `CandidateId`**: the offers, when no two share a `CandidateId`, or
every collision. Nothing is merged. -/
def Offer.collect (offers : List (Offer m need conv)) :
    Except (List Collision) (List (Offer m need conv)) :=
  match Internal.errorsOf (Internal.Offer.outcomes offers) with
  | [] => .ok offers
  | cs => .error cs

private theorem mem_errorsOf {ε β : Type} {rs : List (Except ε β)} {e : ε} :
    e ∈ Internal.errorsOf rs ↔ .error e ∈ rs := by
  simp only [Internal.errorsOf, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, he⟩
    cases r <;> simp at he
    exact he ▸ hr
  · exact fun h => ⟨_, h, rfl⟩

private theorem mem_withId {offers : List (Offer m need conv)} {id : CandidateId}
    {o : Offer m need conv} :
    o ∈ Internal.Offer.withId offers id ↔ o ∈ offers ∧ o.candidateId = id := by
  simp [Internal.Offer.withId]

/-- The number of times `id` occurs among the `CandidateId`s is the number of its offers. -/
private theorem count_candidateId (offers : List (Offer m need conv)) (id : CandidateId) :
    (offers.map Offer.candidateId).count id = (Internal.Offer.withId offers id).length := by
  simp only [List.count, List.countP_eq_length_filter, List.filter_map, List.length_map,
    Internal.Offer.withId]
  rfl

/-- A list has no repeated element exactly when each occurs at most once. -/
private theorem nodup_iff_count {β : Type} [BEq β] [LawfulBEq β] :
    ∀ {l : List β}, l.Nodup ↔ ∀ a, l.count a ≤ 1
  | [] => by simp
  | x :: l => by
    rw [List.nodup_cons, nodup_iff_count]
    constructor
    · rintro ⟨hx, hl⟩ a
      rw [List.count_cons]
      by_cases h : x = a
      · subst h
        rw [List.count_eq_zero.2 hx]
        simp
      · have hb : (x == a) = false := by simpa using h
        simp only [hb]
        exact hl a
    · intro h
      refine ⟨fun hx => ?_, fun a => ?_⟩
      · have h1 := h x
        have h2 := List.count_pos_iff.2 hx
        rw [List.count_cons] at h1
        simp at h1
        omega
      · have h1 := h a
        rw [List.count_cons] at h1
        omega

/-- **An offer is kept for `id` exactly when it is the only offer of the input with `id`.** -/
private theorem Offer.classify_ok_iff {offers : List (Offer m need conv)} {id : CandidateId}
    {o : Offer m need conv} :
    Internal.Offer.classify offers id = .ok o ↔ Internal.Offer.withId offers id = [o] := by
  unfold Internal.Offer.classify
  split
  · next o' h => rw [h]; exact ⟨(fun h' => by cases h'; rfl), fun h' => by cases h'; rfl⟩
  · next os h => exact ⟨(fun h' => by cases h'), fun h' => absurd h' (h o)⟩

/-- **A collision for a `CandidateId` of the input**: at least two of its offers, with all their
labels, sorted. -/
private theorem Offer.classify_error {offers : List (Offer m need conv)} {id : CandidateId}
    {c : Collision}
    (hid : id ∈ offers.map Offer.candidateId) (h : Internal.Offer.classify offers id = .error c) :
    c.id = id ∧ 2 ≤ (Internal.Offer.withId offers id).length ∧
      c.labels = Internal.sortLabels ((Internal.Offer.withId offers id).map (·.label)) := by
  obtain ⟨o₁, ho₁, rfl⟩ := List.mem_map.1 hid
  have hm : o₁ ∈ Internal.Offer.withId offers o₁.candidateId := mem_withId.2 ⟨ho₁, rfl⟩
  unfold Internal.Offer.classify at h
  generalize Internal.Offer.withId offers o₁.candidateId = w at h hm ⊢
  match w, h, hm with
  | [], _, hm => cases hm
  | [_], h, _ => cases h
  | _ :: _ :: _, h, _ =>
    simp only at h
    cases h
    exact ⟨rfl, by simp, rfl⟩

/-- No collision, exactly when no two offers share a `CandidateId`. -/
private theorem errorsOf_nil_iff {offers : List (Offer m need conv)} :
    Internal.errorsOf (Internal.Offer.outcomes offers) = [] ↔
      (offers.map Offer.candidateId).Nodup := by
  rw [nodup_iff_count]
  constructor
  · intro he k
    rw [count_candidateId]
    cases hc : Internal.Offer.classify offers k with
    | ok o => rw [Offer.classify_ok_iff.1 hc]; simp
    | error c =>
      by_cases hk : k ∈ offers.map Offer.candidateId
      · have : c ∈ Internal.errorsOf (Internal.Offer.outcomes offers) :=
          mem_errorsOf.2 (List.mem_map.2 ⟨k, Internal.mem_firstKeys.2 hk, hc⟩)
        rw [he] at this
        cases this
      · rw [← count_candidateId, List.count_eq_zero.2 hk]
        exact Nat.zero_le _
  · intro hn
    apply List.eq_nil_iff_forall_not_mem.2
    intro c hc
    obtain ⟨k, hk, hck⟩ := List.mem_map.1 (mem_errorsOf.1 hc)
    have h2 := (Offer.classify_error (Internal.mem_firstKeys.1 hk) hck).2.1
    have h1 := hn k
    rw [count_candidateId] at h1
    omega

/-- **The offers are returned exactly when no two share a `CandidateId`**, and they are then the
offers of the input, in its order: nothing is merged, dropped or reordered. -/
theorem Offer.collect_ok_iff {offers os : List (Offer m need conv)} :
    Offer.collect offers = .ok os ↔ os = offers ∧ (offers.map Offer.candidateId).Nodup := by
  unfold Offer.collect
  split
  · next he =>
    exact ⟨(fun h => by cases h; exact ⟨rfl, errorsOf_nil_iff.1 he⟩),
      fun ⟨h, _⟩ => by rw [h]⟩
  · next cs he =>
    constructor
    · intro h
      cases h
    · rintro ⟨-, hn⟩
      exact absurd (errorsOf_nil_iff.2 hn) he

/-- **The offers collected are the offers of the input.** -/
private theorem Offer.collect_ok_eq {offers os : List (Offer m need conv)}
    (h : Offer.collect offers = .ok os) : os = offers :=
  (Offer.collect_ok_iff.1 h).1

/-- **No two offers collected share a `CandidateId`.** -/
theorem Internal.Offer.collect_ok_nodup {offers os : List (Offer m need conv)}
    (h : Offer.collect offers = .ok os) : (os.map Offer.candidateId).Nodup := by
  obtain ⟨rfl, hn⟩ := Offer.collect_ok_iff.1 h
  exact hn

/-- **Each offer collected is an offer of the input, the only one with its `CandidateId`.** -/
theorem Internal.Offer.collect_ok_mem {offers os : List (Offer m need conv)}
    (h : Offer.collect offers = .ok os) {o : Offer m need conv} (ho : o ∈ os) :
    o ∈ offers ∧ Internal.Offer.withId offers o.candidateId = [o] := by
  obtain ⟨rfl, hn⟩ := Offer.collect_ok_iff.1 h
  refine ⟨ho, ?_⟩
  have h1 := (nodup_iff_count.1 hn) o.candidateId
  rw [count_candidateId] at h1
  have hm : o ∈ Internal.Offer.withId os o.candidateId := mem_withId.2 ⟨ho, rfl⟩
  match hw : Internal.Offer.withId os o.candidateId, hm, h1 with
  | [], hm, _ => cases hm
  | [x], hm, _ => rw [List.mem_singleton.1 hm]
  | _ :: _ :: _, _, h1 => simp at h1

/-- **Nothing is dropped**: every offer of the input is collected. -/
private theorem Offer.collect_ok_complete {offers os : List (Offer m need conv)}
    (h : Offer.collect offers = .ok os) {o : Offer m need conv} (ho : o ∈ offers) : o ∈ os := by
  rw [Offer.collect_ok_eq h]
  exact ho

/-- **A collision is reported exactly when** two offers of the input share a `CandidateId`,
whatever else they state; then no offer is returned. -/
theorem Offer.collect_error_iff {offers : List (Offer m need conv)} :
    (∃ cs, Offer.collect offers = .error cs) ↔ ¬ (offers.map Offer.candidateId).Nodup := by
  constructor
  · rintro ⟨cs, h⟩ hn
    unfold Offer.collect at h
    rw [errorsOf_nil_iff.2 hn] at h
    cases h
  · intro hn
    unfold Offer.collect
    split
    · next he => exact absurd (errorsOf_nil_iff.1 he) hn
    · exact ⟨_, rfl⟩

/-- **Each collision reported** names a `CandidateId` of at least two offers of the input, with
the labels of all of them, sorted. -/
theorem Offer.collect_error_mem {offers : List (Offer m need conv)} {cs : List Collision}
    (h : Offer.collect offers = .error cs) {c : Collision} (hc : c ∈ cs) :
    2 ≤ (Internal.Offer.withId offers c.id).length ∧
      c.labels = Internal.sortLabels ((Internal.Offer.withId offers c.id).map (·.label)) := by
  unfold Offer.collect at h
  split at h
  · cases h
  · cases h
    obtain ⟨k, hk, hck⟩ := List.mem_map.1 (mem_errorsOf.1 hc)
    obtain ⟨hcid, h2, hl⟩ := Offer.classify_error (Internal.mem_firstKeys.1 hk) hck
    rw [hcid]
    exact ⟨h2, hl⟩

/-- **Every repeated `CandidateId` is reported**: each `CandidateId` of two or more offers of
the input is that of a collision. -/
theorem Offer.collect_error_complete {offers : List (Offer m need conv)} {cs : List Collision}
    (h : Offer.collect offers = .error cs) {id : CandidateId}
    (h2 : 2 ≤ (Internal.Offer.withId offers id).length) : ∃ c ∈ cs, c.id = id := by
  have hid : id ∈ offers.map Offer.candidateId := by
    match hw : Internal.Offer.withId offers id, h2 with
    | o :: _, _ =>
      have := mem_withId.1 (hw ▸ List.mem_cons_self .. : o ∈ Internal.Offer.withId offers id)
      exact List.mem_map.2 ⟨o, this.1, this.2⟩
  cases hc : Internal.Offer.classify offers id with
  | ok o => rw [Offer.classify_ok_iff.1 hc] at h2; simp at h2
  | error c =>
    unfold Offer.collect at h
    split at h
    · cases h
    · cases h
      exact ⟨c, mem_errorsOf.2 (List.mem_map.2 ⟨id, Internal.mem_firstKeys.2 hid, hc⟩),
        (Offer.classify_error hid hc).1⟩

/-! ## The candidate of an offer -/

/-- The entries of the offer that fit, in order, with the proof that they fit. -/
def Internal.Offer.fitting (o : Offer m need conv) : List o.Fitting :=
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
  match Internal.Offer.fitting o with
  | [] => .error .noFit
  | [e] =>
    match Internal.Offer.code? o name with
    | .ok code =>
      .ok { key := o.candidateId, subject := subject o.site code.print,
            values := Internal.Offer.values o e, claims }
    | .error r => .error (.notGenerated r)
  | fs => .error (.ambiguous fs.length)

/-- **A candidate comes from the unique fitting entry**: its key is the offer's `CandidateId`, its
values are those of the one entry that fits, its subject is that of the function the offer
generates, and its claims are those given. -/
theorem Offer.toCandidate_ok {o : Offer m need conv} {name : String}
    {claims : List Assurance.Claim} {c : Selection.Candidate CandidateId}
    (h : o.toCandidate name claims = .ok c) :
    ∃ e, Internal.Offer.fitting o = [e] ∧ ∃ code, Internal.Offer.code? o name = .ok code ∧
      c = { key := o.candidateId, subject := subject o.site code.print,
            values := Internal.Offer.values o e, claims } := by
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
    (claims : List Assurance.Claim) (h : 2 ≤ (Internal.Offer.fitting o).length) :
    o.toCandidate name claims = .error (.ambiguous (Internal.Offer.fitting o).length) := by
  unfold Offer.toCandidate
  split
  · next he => rw [he] at h; cases h
  · next e he => rw [he] at h; simp at h
  · rfl

/-- With no fitting entry, the offer is not a candidate. -/
theorem Offer.toCandidate_noFit {o : Offer m need conv} (name : String)
    (claims : List Assurance.Claim) (h : Internal.Offer.fitting o = []) :
    o.toCandidate name claims = .error .noFit := by
  unfold Offer.toCandidate
  rw [h]

/-- **The fitting entries are the entries that fit**: an entry of the offer is listed exactly
when its fit is `fits`. -/
theorem Internal.Offer.mem_fitting {o : Offer m need conv} {e : Entry m need o.impl o.site} :
    (∃ x ∈ Internal.Offer.fitting o, x.1 = e) ↔
      e ∈ o.entries ∧ ∃ h, e.fit = .fits h := by
  simp only [Internal.Offer.fitting, List.mem_filterMap, List.mem_attach, true_and]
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
