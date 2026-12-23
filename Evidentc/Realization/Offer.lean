import Evidentc.Realization.Range
import Evidentc.Realization.Select

/-!
# Offers: a realization's implementation at an execution site, with its contracts

An offer is what can be generated and selected: an implementation of the need's interface with
its lowering to the `u32` frontend, the execution site at which it is offered, and the contracts
stated of it, each with its fit and its proof, kept paired. The site is a field of the offer
and not of the implementation or of a contract: the proof of a contract is about the
implementation and reads no site, so one proof serves every offer of the implementation.

* `ImplId` and `CandidateId`, the identities, built from structure only. `ImplId` is the lowered
  model (`Frontend.Model`), compared structurally. `CandidateId` is the `ImplId` and the site.
  The model `m`, the interface and the convention `conv` are indices of the type of an offer,
  so inside one call they are fixed by type and are not components of the key. Neither identity
  reads a label, a theorem name, a claim id, a contract or a verdict;
* `CandidateId.order`, the order of the keys that a selection over offers passes to
  `selectWith` (`Selection.KeyOrder`): the order of an injective encoding of the key as a list
  of numbers (`Internal.CandidateId.encode`, `Internal.CandidateId.encode_injective`),
  lexicographic. A tie under the rule `leastName` is therefore broken by the structure of the
  candidates, never by their labels;
* `Entry`, one contract of the implementation, with its fit at the offer's site
  (`FitDecision`: `fits`, `unfit` or `unknown`), its proof when there is one, and the id of the
  claim that records the evidence for it;
* `Offer`, the implementation, its lowering, the site, the entries and a label for reports;
* `Internal.Offer.Member` and `Offer.Fitting`, the entries of an offer, and those of them that
  fit: the functions below take an entry of the offer, never one built apart from it;
* `Internal.Offer.plan?`, the plan of an entry: present exactly when the fit is `fits` and the
  proof is present (`Offer.plan?_some_iff`). An entry with tested evidence only never becomes a
  plan;
* `Internal.Offer.asks`, what is asked of the claims for an entry: the code link and the entry's
  claim. It omits the request's further requirements: a check built on `asks` alone must add
  them;
* `Internal.Offer.values`, the values of a fitting entry for a quality requirement, read from
  its contract; an entry that does not fit has none;
* `Internal.Offer.code?`, the function generated for the offer, from its lowering and its site
  only (`Internal.Offer.planOf_code?`); `Internal.Offer.code?_of_candidateId`: two offers with
  one key generate the same code under every name, so the subject of their asks is the same.

**Decided here, and provisional.**

* **The claim id of an entry is free text and a lookup key only**, as `Plan.claim` is. It is
  paired with the entry's contract, and nothing checks that it names that contract. Comparing
  contracts by a tag is open (Q-i3), and until it exists the id is the key by which a record is
  found, never evidence of anything.
* **The code link is asked on every ask** (`Offer.linkRequirement`, `asks_link`). A proof of a
  contract is about the implementation; that the printed code at the site means the lowered
  model is the printer's, trusted and not proved. So no proof of the implementation alone makes
  a candidate's ask met: a record about the code at the candidate's site must be at hand. Its
  content is provisional, pending what such evidence must be (Q-i6): the fixed claim id
  `codeLinkClaim`, the subject `subject site code.print`, the ask's own evidence level, and the
  range `Lowering.range` of the bounds. A tested ask therefore also needs a link record, at the
  level `tested`: this is stricter than asking the link for `proven` only.
* **There is no output language apart from the site.** The site is `Backend.Target`, which is
  also the language of the printer. A separate language, and with it a `CandidateId` with both,
  is the later step on the execution site (E5/C5). Until then one WGSL text at two GPUs is one
  candidate.
* **The model is compared structurally**: `Frontend.Model` derives `DecidableEq`, and the
  order is that of an encoding of the model, proved injective in this module. No digest
  of a printed form is used as an identity. How an implementation is named outside one
  elaboration, where `m` and `conv` are no longer fixed by type, is open (Q-i1).

What is not established here: which of several fitting entries of one candidate builds the
asks and the values (Q-i8; each function takes the entry explicitly); that the claim id of an
entry names its contract (Q-i3); that the printer is injective, so two candidates with different
keys may still print the same subject, which is why the selection keeps `duplicateSubjects`.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification

/-! ## The structural key of a lowered model -/

namespace Encoding

/-- A string as its length, then the numbers of its characters. -/
private def string (s : String) : List Nat := s.length :: s.toList.map Char.toNat

/-- A list of strings as its length, then each string. -/
private def strings (ss : List String) : List Nat := ss.length :: ss.flatMap string

private theorem string_prefix {s t : String} {r r' : List Nat}
    (h : string s ++ r = string t ++ r') :
    s = t ∧ r = r' := by
  simp only [string, List.cons_append, List.cons.injEq] at h
  obtain ⟨hl, h⟩ := h
  have := List.append_inj h (by simp [String.length_toList, hl])
  exact ⟨String.toList_inj.1 ((List.map_inj_right fun _ _ => Char.toNat_inj.1).1 this.1),
    this.2⟩

private theorem flatMap_prefix :
    ∀ {ss ts : List String} {r r' : List Nat}, ss.length = ts.length →
      ss.flatMap string ++ r = ts.flatMap string ++ r' → ss = ts ∧ r = r'
  | [], [], _, _, _, h => ⟨rfl, by simpa using h⟩
  | s :: ss, t :: ts, _, _, hl, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := string_prefix h
    obtain ⟨rfl, rfl⟩ := flatMap_prefix (by simpa using hl) h2
    exact ⟨rfl, rfl⟩

private theorem strings_prefix {ss ts : List String} {r r' : List Nat}
    (h : strings ss ++ r = strings ts ++ r') : ss = ts ∧ r = r' := by
  simp only [strings, List.cons_append, List.cons.injEq] at h
  exact flatMap_prefix h.1 h.2

end Encoding

/-- An expression as a list of numbers: the number of its constructor, then its fields. -/
private def Encoding.exp {n : Nat} : Frontend.Exp n → List Nat
  | .var i _ => [0, i]
  | .lit v => [1, v.toNat]
  | .xor a b => 2 :: (exp a ++ exp b)
  | .and a b => 3 :: (exp a ++ exp b)
  | .or a b => 4 :: (exp a ++ exp b)
  | .not a => 5 :: exp a
  | .add a b => 6 :: (exp a ++ exp b)
  | .sub a b => 7 :: (exp a ++ exp b)
  | .mul a b => 8 :: (exp a ++ exp b)
  | .div a b => 9 :: (exp a ++ exp b)
  | .rem a b => 10 :: (exp a ++ exp b)
  | .shl a k => 11 :: (exp a ++ [k])
  | .shr a k => 12 :: (exp a ++ [k])
  | .rotl a k => 13 :: (exp a ++ [k])
  | .shlBy a b => 14 :: (exp a ++ exp b)
  | .shrBy a b => 15 :: (exp a ++ exp b)

/-- A body as a list of numbers: `0` and the result, or `1`, the name, the bound expression and
the rest. -/
private def Encoding.body {n : Nat} : Frontend.Body n → List Nat
  | .ret e => 0 :: exp e
  | .let_ name e rest => 1 :: (string name ++ exp e ++ body rest)

/-- **A model as a list of numbers**: its parameter names, then its body. -/
private def Encoding.model (md : Frontend.Model) : List Nat :=
  strings md.params ++ body md.body

/-- No encoding of an expression is a prefix of that of another. -/
private theorem Encoding.exp_prefix {n : Nat} (a : Frontend.Exp n) :
    ∀ (b : Frontend.Exp n) (r s : List Nat), exp a ++ r = exp b ++ s → a = b ∧ r = s := by
  induction a with
  | var i h =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, rfl⟩ := e; exact ⟨rfl, rfl⟩
  | lit v =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨h, rfl⟩ := e; exact ⟨by rw [BitVec.toNat_inj.1 h], rfl⟩
  | not a ih =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, rfl⟩ := ih _ _ _ e; exact ⟨rfl, rfl⟩
  | xor a b iha ihb =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := iha _ _ _ e
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ e1
    exact ⟨rfl, rfl⟩
  | and a b iha ihb =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := iha _ _ _ e
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ e1
    exact ⟨rfl, rfl⟩
  | or a b iha ihb =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := iha _ _ _ e
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ e1
    exact ⟨rfl, rfl⟩
  | add a b iha ihb =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := iha _ _ _ e
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ e1
    exact ⟨rfl, rfl⟩
  | sub a b iha ihb =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := iha _ _ _ e
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ e1
    exact ⟨rfl, rfl⟩
  | mul a b iha ihb =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := iha _ _ _ e
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ e1
    exact ⟨rfl, rfl⟩
  | div a b iha ihb =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := iha _ _ _ e
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ e1
    exact ⟨rfl, rfl⟩
  | rem a b iha ihb =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := iha _ _ _ e
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ e1
    exact ⟨rfl, rfl⟩
  | shlBy a b iha ihb =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := iha _ _ _ e
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ e1
    exact ⟨rfl, rfl⟩
  | shrBy a b iha ihb =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := iha _ _ _ e
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ e1
    exact ⟨rfl, rfl⟩
  | shl a k ih =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := ih _ _ _ e
    simp at e1
    obtain ⟨rfl, rfl⟩ := e1
    exact ⟨rfl, rfl⟩
  | shr a k ih =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := ih _ _ _ e
    simp at e1
    obtain ⟨rfl, rfl⟩ := e1
    exact ⟨rfl, rfl⟩
  | rotl a k ih =>
    intro b r s e; cases b <;> simp [Encoding.exp] at e
    obtain ⟨rfl, e1⟩ := ih _ _ _ e
    simp at e1
    obtain ⟨rfl, rfl⟩ := e1
    exact ⟨rfl, rfl⟩

/-- No encoding of a body is a prefix of that of another. -/
private theorem Encoding.body_prefix {n : Nat} (a : Frontend.Body n) :
    ∀ (b : Frontend.Body n) (r s : List Nat), body a ++ r = body b ++ s → a = b ∧ r = s := by
  induction a with
  | ret e =>
    intro b r s h; cases b <;> simp [Encoding.body] at h
    obtain ⟨rfl, rfl⟩ := Encoding.exp_prefix _ _ _ _ h; exact ⟨rfl, rfl⟩
  | let_ name e rest ih =>
    intro b r s h; cases b <;> simp only [Encoding.body, List.cons_append,
      List.cons.injEq, List.append_assoc] at h
    · simp at h
    · obtain ⟨-, h1⟩ := h
      obtain ⟨rfl, h2⟩ := Encoding.string_prefix h1
      obtain ⟨rfl, h3⟩ := Encoding.exp_prefix _ _ _ _ h2
      obtain ⟨rfl, rfl⟩ := ih _ _ _ h3
      exact ⟨rfl, rfl⟩

/-- **The encoding of a model is injective**: two models with one encoding are equal, their
parameter names and their bodies. -/
private theorem Encoding.model_injective : Function.Injective Encoding.model := by
  intro ⟨p, b⟩ ⟨p', b'⟩ h
  have h1 : Encoding.strings p ++ Encoding.body b = Encoding.strings p' ++ Encoding.body b' := h
  obtain ⟨rfl, h2⟩ := Encoding.strings_prefix h1
  have := Encoding.body_prefix b b' [] [] (by simpa using h2)
  rw [this.1]

/-! ## The order of the keys -/

/-- The lexicographic order of lists of numbers. -/
private def natListLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then natListLe as bs else decide (a < b)

private theorem natListLe_trans :
    ∀ (a b c : List Nat), natListLe a b = true → natListLe b c = true → natListLe a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [natListLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [natListLe] at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [natListLe] at h1 h2 ⊢
    by_cases hxy : x = y <;> by_cases hyz : y = z
    · subst hxy hyz; simp only [ite_true] at h1 h2 ⊢; exact natListLe_trans xs ys zs h1 h2
    · subst hxy; simpa [hyz] using h2
    · subst hyz; simpa [hxy] using h1
    · simp only [hxy, hyz, ite_false, decide_eq_true_eq] at h1 h2
      have hxz : x ≠ z := by omega
      simp only [hxz, ite_false, decide_eq_true_eq]; omega

private theorem natListLe_total :
    ∀ (a b : List Nat), natListLe a b = true ∨ natListLe b a = true
  | [], _ => .inl rfl
  | _ :: _, [] => .inr rfl
  | x :: xs, y :: ys => by
    simp only [natListLe]
    by_cases hxy : x = y
    · subst hxy; simpa using natListLe_total xs ys
    · have : y ≠ x := fun h => hxy h.symm
      simp only [hxy, this, ite_false, decide_eq_true_eq]; omega

private theorem natListLe_antisymm :
    ∀ (a b : List Nat), natListLe a b = true → natListLe b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [natListLe] at h
  | _ :: _, [], h, _ => by simp [natListLe] at h
  | x :: xs, y :: ys, h1, h2 => by
    simp only [natListLe] at h1 h2
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true] at h1 h2; rw [natListLe_antisymm xs ys h1 h2]
    · have : y ≠ x := fun h => hxy h.symm
      simp only [hxy, this, ite_false, decide_eq_true_eq] at h1 h2; omega

/-- The lexicographic order of lists of numbers, as an order of keys. -/
private def natListOrder : Selection.KeyOrder (List Nat) where
  le := natListLe
  trans := natListLe_trans
  total := natListLe_total
  antisymm := natListLe_antisymm

/-! ## The identities -/

/-- **The identity of an implementation**, as code: its lowered model, compared structurally.
The model `m`, the interface and the convention are indices of the type of an offer, so inside
one call they are fixed by type. -/
structure ImplId where
  model : Frontend.Model
  deriving DecidableEq

/-- **The identity of a candidate**: the implementation, and the execution site. The site is also
the output language (`Backend.Target`); a separate language is the later step E5/C5. -/
structure CandidateId where
  impl : ImplId
  site : Site
  deriving DecidableEq

/-- The number of a site in the encoding of a key. -/
private def siteCode : Site → Nat
  | .rust => 0
  | .wgsl => 1

private theorem siteCode_injective : Function.Injective siteCode := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- A key as a list of numbers: the site, then the model. -/
def Internal.CandidateId.encode (c : CandidateId) : List Nat :=
  siteCode c.site :: Encoding.model c.impl.model

theorem Internal.CandidateId.encode_injective :
    Function.Injective Internal.CandidateId.encode := by
  intro ⟨⟨a⟩, s⟩ ⟨⟨b⟩, t⟩ h
  simp only [Internal.CandidateId.encode, List.cons.injEq] at h
  rw [siteCode_injective h.1, Encoding.model_injective h.2]

/-- **The order of the keys of candidates**: the lexicographic order of their encodings. It is a
decidable total order (`Selection.KeyOrder`), and reads no label. -/
-- Its value uses internal and file-local helpers of this module; only its type is API.
def CandidateId.order : Selection.KeyOrder CandidateId :=
  .ofInjective Internal.CandidateId.encode Internal.CandidateId.encode_injective natListOrder

/-! ## Entries and offers -/

variable {α : Type} {m : α → Nat} {need : Need Site α}

/-- **One contract of an implementation** at the site `s`: the contract, its fit to the need at
`s`, the proof that it holds of the implementation when there is one, and the id of the claim
that records the evidence for it. The id is free text and a lookup key only, until contracts
are compared by a tag (Q-i3). -/
structure Entry (m : α → Nat) (need : Need Site α) (impl : Implementation need.interface)
    (s : Site) where
  /-- What is stated of the implementation. -/
  contract : Contract m need.interface
  /-- The fit of the contract to the need at the site. -/
  fit : FitDecision need contract s
  /-- The proof that the contract holds of the implementation: environment-independent, and
  about the implementation only. -/
  proof : Option (PLift (contract.Holds impl.impl))
  /-- The id of the claim that records the evidence for this contract. -/
  claim : String

/-- **An offer**: an implementation of the need's interface with its lowering for the convention
`conv`, the execution site at which it is offered, its contracts with their fits and proofs,
kept paired, and a label for reports. -/
structure Offer (m : α → Nat) (need : Need Site α) (conv : Convention need.interface) where
  /-- The implementation. -/
  impl : Implementation need.interface
  /-- Its lowering to the frontend: one for every site. -/
  lowering : Lowering conv impl.impl
  /-- Where it is offered. -/
  site : Site
  /-- Its contracts, each with its fit at `site` and its proof. -/
  entries : List (Entry m need impl site)
  /-- A label for reports. It is not part of any identity. -/
  label : String

variable {conv : Convention need.interface}

/-- An entry of the offer `o`: one of its own entries, and not an entry built apart from it. -/
abbrev Internal.Offer.Member (o : Offer m need conv) : Type :=
  {e : Entry m need o.impl o.site // e ∈ o.entries}

/-- An entry of the offer `o` whose fit is `fits`. -/
abbrev Offer.Fitting (o : Offer m need conv) : Type :=
  {e : Entry m need o.impl o.site // e ∈ o.entries ∧ ∃ h, e.fit = .fits h}

/-- The identity of the offer's implementation: its lowered model. -/
def Offer.implId (o : Offer m need conv) : ImplId := ⟨o.lowering.model⟩

/-- The identity of the offer as a candidate: its implementation and its site. -/
def Offer.candidateId (o : Offer m need conv) : CandidateId := ⟨o.implId, o.site⟩

/-- The label is not part of the identity. -/
theorem Offer.candidateId_label (o : Offer m need conv) (l : String) :
    { o with label := l }.candidateId = o.candidateId := rfl

/-- **The function generated for the offer** under the name `name`, at its site: it reads the
lowering and the site only, and no entry, so it is the same for an offer with tested evidence
only. The candidates of a selection (`Offer.toCandidate`) take their subject from it. **This
function checks no claim and no site.** A function that it returns is not code from a plan
that passed the check: code for output must come from `Plan.check`, `Plan.toRust?` or
`Plan.toWgsl?`. -/
def Internal.Offer.code? (o : Offer m need conv) (name : String) : Except Refusal Code :=
  if Target.validName name then
    match o.lowering.model.toChecked with
    | .ok program =>
      match o.site with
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

/-- Two offers with one `CandidateId` generate the same code under every name, at one site. -/
theorem Internal.Offer.code?_of_candidateId {o o' : Offer m need conv}
    (hid : o.candidateId = o'.candidateId) (name : String) :
    Internal.Offer.code? o name = Internal.Offer.code? o' name ∧ o.site = o'.site := by
  simp only [Offer.candidateId, Offer.implId, CandidateId.mk.injEq, ImplId.mk.injEq] at hid
  refine ⟨?_, hid.2⟩
  simp only [Internal.Offer.code?, hid.1, hid.2]

/-- The plan of an entry of the offer, from its fit and its proof. -/
def Internal.Offer.planOf (o : Offer m need conv) (e : Internal.Offer.Member o)
    (h : Fit need e.1.contract o.site)
    (pf : e.1.contract.Holds o.impl.impl) : Plan m need where
  chosen := ⟨o.impl, e.1.contract, pf⟩
  site := o.site
  claim := e.1.claim
  fit := h

/-- **The plan of an entry of the offer**, when its fit is `fits` and its proof is present. -/
def Internal.Offer.plan? (o : Offer m need conv) (e : Internal.Offer.Member o) :
    Option (Plan m need) :=
  match e.1.fit, e.1.proof with
  | .fits h, some ⟨pf⟩ => some (Internal.Offer.planOf o e h pf)
  | _, _ => none

/-- The claim id of the code link (provisional, Q-i6). -/
def codeLinkClaim : String := "code-link"

/-- **The code link**: a claim, at the ask's level, that the code `code` at the offer's site
corresponds to the lowered model, over the bounds. Its content is provisional (Q-i6). -/
def Offer.linkRequirement (o : Offer m need conv) (req : Request) (b : Bounds need conv)
    (code : Code) : Assurance.Requirement where
  claim := codeLinkClaim
  required := req.evidence.toStatus
  subject := some (subject o.site code.print)
  domain := some (o.lowering.range b.intervals)

/-- The requirement on the claim of an entry of the offer: its claim id, at the ask's level,
about the code at the offer's site, over the bounds. -/
def Internal.Offer.entryRequirement (o : Offer m need conv) (e : Internal.Offer.Member o)
    (req : Request)
    (b : Bounds need conv) (code : Code) : Assurance.Requirement where
  claim := e.1.claim
  required := req.evidence.toStatus
  subject := some (subject o.site code.print)
  domain := some (o.lowering.range b.intervals)

/-- **What is asked of the claims for an entry of the offer**: the code link, then the entry's
claim. It omits the request's further requirements (`Request.further`): a check built on
`asks` alone must add them, as `Plan.requirements` does. -/
def Internal.Offer.asks (o : Offer m need conv) (e : Internal.Offer.Member o) (req : Request)
    (b : Bounds need conv) (code : Code) : List Assurance.Requirement :=
  [o.linkRequirement req b code, Internal.Offer.entryRequirement o e req b code]

/-- The bound of the error that an accuracy states: `0` when exact. -/
def errorBound : Accuracy → Nat
  | .exact => 0
  | .within t => t

/-- The metric of the error bound: lower is better. -/
def errorMetric : Quality.Metric := { name := "maxError", lowerIsBetter := true }

/-- **The values of a fitting entry** of the offer for a quality requirement: the error bound of
its contract. An entry that does not fit has no values. A proof is not required, so an entry
with tested evidence can be selected; whether the values must also come from a proven entry,
when one candidate has several fitting entries, is open (Q-i8). -/
def Internal.Offer.values (o : Offer m need conv) (e : o.Fitting) : List (Quality.Metric × Nat) :=
  [(errorMetric, errorBound e.1.contract.accuracy)]

/-! ## Theorems -/

/-- The plan of an entry that fits and has a proof is that of the entry: the offer's
implementation with the entry's contract, at the offer's site, with the entry's claim id. -/
private theorem Offer.plan?_eq {o : Offer m need conv} {e : Internal.Offer.Member o}
    {h : Fit need e.1.contract o.site} {pf : e.1.contract.Holds o.impl.impl}
    (hf : e.1.fit = .fits h) (hp : e.1.proof = some ⟨pf⟩) :
    Internal.Offer.plan? o e = some (Internal.Offer.planOf o e h pf) := by
  unfold Internal.Offer.plan?
  rw [hf, hp]

/-- **A plan exists for an entry of the offer exactly when** its fit is `fits` and its proof is
present. -/
theorem Offer.plan?_some_iff {o : Offer m need conv} {e : Internal.Offer.Member o} :
    (∃ p, Internal.Offer.plan? o e = some p) ↔
      (∃ h, e.1.fit = .fits h) ∧ e.1.proof.isSome := by
  constructor
  · rintro ⟨p, hq⟩
    unfold Internal.Offer.plan? at hq
    rcases hf : e.1.fit with h | ⟨why, h⟩ | why <;> rcases hpr : e.1.proof with _ | ⟨pf⟩ <;>
      simp only [hf, hpr] at hq <;> first | exact ⟨⟨h, rfl⟩, rfl⟩ | cases hq
  · rintro ⟨⟨h, hf⟩, hs⟩
    obtain ⟨⟨pf⟩, hpr⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨_, Offer.plan?_eq hf hpr⟩

/-- **An entry without a proof has no plan**: tested evidence alone never becomes code. -/
theorem Internal.Offer.plan?_none_of_proof {o : Offer m need conv} {e : Internal.Offer.Member o}
    (hp : e.1.proof = none) : Internal.Offer.plan? o e = none := by
  unfold Internal.Offer.plan?
  rw [hp]
  cases e.1.fit <;> rfl

/-- **The code link is asked on every ask**, about the code at the offer's site, at the ask's
level, over the bounds. -/
theorem Offer.asks_link (o : Offer m need conv) (e : Internal.Offer.Member o) (req : Request)
    (b : Bounds need conv) (code : Code) :
    o.linkRequirement req b code ∈ Internal.Offer.asks o e req b code ∧
      (o.linkRequirement req b code).claim = codeLinkClaim ∧
      (o.linkRequirement req b code).subject = some (subject o.site code.print) ∧
      (o.linkRequirement req b code).required = req.evidence.toStatus ∧
      (o.linkRequirement req b code).domain = some (o.lowering.range b.intervals) :=
  ⟨List.mem_cons_self .., rfl, rfl, rfl, rfl⟩

/-- **The rest of the ask is the plan's requirement on its claim**: for an entry that fits with a
proof, what `asks` asks besides the code link is `Plan.claimRequirement` of its plan. -/
theorem Offer.asks_eq (o : Offer m need conv) (e : Internal.Offer.Member o)
    (h : Fit need e.1.contract o.site) (pf : e.1.contract.Holds o.impl.impl) (req : Request)
    (b : Bounds need conv) (code : Code) :
    Internal.Offer.asks o e req b code =
      [o.linkRequirement req b code,
        (Internal.Offer.planOf o e h pf).claimRequirement req o.lowering b code] :=
  rfl

/-- **The values are read from the fitting entry's contract**: its error bound, which bounds the
distance of every result that the contract's accuracy admits. -/
private theorem Offer.values_entry (o : Offer m need conv) (e : o.Fitting) :
    Internal.Offer.values o e = [(errorMetric, errorBound e.1.contract.accuracy)] ∧
      ∀ x v, e.1.contract.accuracy.Holds x v →
        v ≤ x + errorBound e.1.contract.accuracy ∧
          x ≤ v + errorBound e.1.contract.accuracy := by
  refine ⟨rfl, fun x v hv => ?_⟩
  cases hacc : e.1.contract.accuracy with
  | exact => rw [hacc] at hv; simp only [Accuracy.Holds] at hv; subst hv; simp [errorBound]
  | within t => rw [hacc] at hv; exact hv

/-- The function of a plan of an entry is the offer's function. -/
theorem Internal.Offer.planOf_code? (o : Offer m need conv) (e : Internal.Offer.Member o)
    (h : Fit need e.1.contract o.site)
    (pf : e.1.contract.Holds o.impl.impl) (name : String) :
    (Internal.Offer.planOf o e h pf).code? o.lowering name = Internal.Offer.code? o name := rfl

/-- **Two offers with one `CandidateId` generate the same code under every name**, from any
plans of their entries, at the same site; so the subject `subject site code.print` of their
asks is the same. The converse is not claimed: the printer is not proved injective. -/
private theorem Offer.code?_eq_of_candidateId {o o' : Offer m need conv}
    (hid : o.candidateId = o'.candidateId) (e : Internal.Offer.Member o)
    (h : Fit need e.1.contract o.site) (pf : e.1.contract.Holds o.impl.impl)
    (e' : Internal.Offer.Member o') (h' : Fit need e'.1.contract o'.site)
    (pf' : e'.1.contract.Holds o'.impl.impl) (name : String) :
    (Internal.Offer.planOf o e h pf).code? o.lowering name =
        (Internal.Offer.planOf o' e' h' pf').code? o'.lowering name ∧
      o.site = o'.site := by
  simp only [Offer.candidateId, Offer.implId, CandidateId.mk.injEq, ImplId.mk.injEq] at hid
  refine ⟨?_, hid.2⟩
  simp only [Plan.code?, Internal.Offer.planOf, hid.1, hid.2]

end Evidentc.Realization
