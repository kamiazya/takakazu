import Evidentc.Realization.Evidence.Correspond

/-!
# Evidence, stage 5: claims derived from result files only

`derive input refs envs runs` derives the claims of a generation input from result files. The
caller passes no claim id, no subject, no range and no level: each is computed.

**Which runs are asked** (`keysOf`). For every offer of the input that prints under the input's
name (`Offer.code?`), every one of its own entries, and every execution environment that `envs`
asks at the offer's site, exactly one run (`Run`): **one result file and one claim set per
offer, entry, site and environment**. A run names its offer by `CandidateId`, its entry by
claim id and its environment; the file itself must state the same entry and environment and
the digest of the code (stage 4). `derive` refuses (`DeriveRefusal`) when:

* the request has further requirements (`Request.further`): they are not derived yet;
* the input's range does not constrain every lowered parameter, or is not well-formed;
* no environment is asked at the site of a printed offer;
* two runs asked have one identity (two offers with one `CandidateId`, or two entries of one
  offer with one claim id, or an environment asked twice);
* a run asked has no file, or more than one;
* a file is handed in for a run that is not asked.

**What each run derives** (`outcome`, `claimOf`), one claim for each requirement of
`Offer.asks` (the code link, then the entry's claim), with the requirement's id and subject,
in this order of reading:

1. the file reports a failure (stage 3): every claim `refuted`, over the reported point when it
   is a point of the range, else over the whole range, **whatever else the file holds**
   (`derive_failure`), also when it does not parse or does not correspond;
2. the file does not parse: `unknown`, with the reason; the claim is kept;
3. the file does not correspond (stage 4, every `Mismatch`): `unknown`, with the mismatches;
4. otherwise `tested` when every planned input ran, `unknown` when fewer ran (cut short).

No path gives `proven` (`derive_not_proven`) or `assumed`. An `unknown` claim over the asked
range meets no requirement and keeps any other claim with its id and subject from serving it,
so a broken, stale or misaddressed file blocks generation instead of vanishing.

**The derived claims** are a `Derived input`: indexed by the generation input, holding the
references, the environments and the runs it was derived from, and the proof that `derive`
accepted them. Its constructor is private: outside this module a `Derived` is made by `derive`
only, and the proof field means that even a constructor reached otherwise holds only an
accepted derivation. `Derived.claims` is computed from those fields; `derived_complete` states
that every asked requirement of every run asked has exactly one derived claim, at `tested`,
`refuted` or `unknown`, and that every run asked had exactly one file.

**The audit is two-way** (`audit`, `audit_iff`): claims passed and derived claims are equal as
multisets, so a dropped, an added and a duplicated claim each fail (`audit_drop`, `audit_add`).

**Trusted, not solved** (each a re-run condition):

* that each file is the runner's, and its counts are what ran: a hand-written file with the
  right digests and counts, or counts written small (`planned=1`), derives `tested`; the library
  sets no minimum number of samples;
* that the environments asked are the ones that matter: `envs` is the caller's;
* that the reviewed references `refs` were reviewed: they are the caller's;
* the printer: the subject digest names the printed text, not what a compiler made of it.
-/

namespace Evidentc.Realization.Evidence

open Evidentc Evident.Computation Evident.Verification

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-! ## Runs and their keys -/

/-- **A run as the caller hands it in**: the offer by `CandidateId`, the entry by claim id, the
execution environment, and the text of its result file. -/
structure Run where
  offer : CandidateId
  entry : String
  environment : String
  file : String

/-- The identity of a run. -/
def Run.id (r : Run) : CandidateId × String × String := (r.offer, r.entry, r.environment)

/-- The execution environments asked at each site. -/
abbrev Environments := Site → List String

/-- **Every run asked of the input**: for each offer that prints under the input's name, each
of its own entries and each environment asked at its site. -/
def keysOf (input : GenerationInput m need conv) (envs : Environments) : List (Keys input) :=
  input.offers.attach.flatMap fun ⟨o, ho⟩ =>
    match hc : o.code? input.name with
    | .ok code =>
      o.entries.attach.flatMap fun ⟨e, he⟩ =>
        (envs o.site).map fun env =>
          { offer := o, listed := ho, member := ⟨e, he⟩, code, printed := hc, environment := env }
    | .error _ => []

/-- Whether a result is `ok`. -/
def isOk {ε β : Type} : Except ε β → Bool
  | .ok _ => true
  | .error _ => false

/-! ## What a run derives -/

/-- **What a run says**, read in the order failure, grammar, correspondence. -/
inductive Outcome where
  /-- A failure was reported: at this point of the range, or `none` for the whole range. -/
  | refuted (point : Option Assurance.Domain) (said : String)
  /-- Unreadable, not corresponding, or cut short: why. -/
  | unknown (why : String)
  /-- It corresponds, with what it ran. -/
  | ran (c : Correspond.Checked)

/-- **The level is computed**, never written. -/
def Outcome.status : Outcome → Assurance.Status
  | .refuted .. => .refuted
  | .unknown _ => .unknown
  | .ran c => if c.samples < c.planned then .unknown else .tested

/-- The point of a failure, read from `first` (one integer per parameter, comma-separated), when
it is a point of the range; `none` otherwise. -/
def failurePoint (params : List String) (range : Assurance.Domain) (first : Option String) :
    Option Assurance.Domain :=
  match first with
  | none => none
  | some text =>
    let vs : List (Option Int) := (text.splitOn ",").map fun t => (trimmed t).toInt?
    if vs.length != params.length || vs.any (·.isNone) then none else
    let pt : Assurance.Domain := ⟨params.zip (vs.map fun v => let x := v.getD 0; ⟨x, x⟩)⟩
    if pt.sub range then some pt else none

variable {input : GenerationInput m need conv}

/-- **The outcome of the run `k` from its file**: a failure first, then the grammar, then the
correspondence. -/
def outcome (k : Keys input) (refs : References) (file : String) : Outcome :=
  match Result.read file with
  | .failed first said => .refuted (failurePoint k.params k.range first) said
  | .unreadable why => .unknown s!"unreadable: {why}"
  | .ok r =>
    match Correspond.check k refs r with
    | .error ms => .unknown s!"does not correspond: {", ".intercalate (ms.map Mismatch.text)}"
    | .ok c => .ran c

/-- The scope of an outcome, in the environment `env`: the counts first. -/
def Outcome.scope (env : String) : Outcome → String
  | .refuted none _ =>
    s!"failed in {env}: the text differs from the reference at an input of the range"
  | .refuted (some p) _ => s!"failed in {env}: the text differs from the reference at {rangeText p}"
  | .unknown why => s!"unknown in {env}: {why}"
  | .ran c =>
    let cov := if c.exhaustive then s!"exhaustive: all {c.size} inputs of the range ran"
      else s!"sampled: {c.samples} of {c.size} inputs, not all inputs"
    let cut := if c.samples < c.planned then "cut short; " else ""
    s!"{cut}{cov}; {c.planned} planned; in {env}; the values of the text against the " ++
      s!"reference; not checked: {c.trusted}"

/-- The evidence of an outcome. -/
def Outcome.evidence : Outcome → String
  | .refuted _ said => s!"failure reported: {said}"
  | .unknown why => why
  | .ran c => c.said

/-- The claim of the requirement `r` from the outcome `o` in the environment `env`: its id,
subject and range are `r`'s, except that a failure at a point of the range states that point. -/
def claimOf (o : Outcome) (env : String) (r : Assurance.Requirement) : Assurance.Claim :=
  { id := r.claim, status := o.status, evidence := o.evidence, scope := o.scope env
    premises := [], assumptions := [], subject := r.subject
    domain := match o with
      | .refuted (some p) _ => some p
      | _ => r.domain }

/-- **The claims of the run `k` from its file**: one for each requirement it speaks to. -/
def claimsFor (k : Keys input) (refs : References) (file : String) : List Assurance.Claim :=
  k.asks.map (claimOf (outcome k refs file) k.environment)

/-! ## The derivation -/

/-- **Why a derivation refuses.** -/
inductive DeriveRefusal where
  /-- The request has further requirements, which are not derived. -/
  | further
  /-- The range does not constrain every lowered parameter of the offer (its label). -/
  | rangeNotEveryParameter (offer : String)
  /-- The range on the offer's lowered parameters is not well-formed. -/
  | rangeNotWellFormed (offer : String)
  /-- No environment is asked at the offer's site. -/
  | noEnvironment (offer : String)
  /-- Two runs asked have one identity. -/
  | duplicateRuns
  /-- A run asked (entry, environment) has `count` files, not one. -/
  | runCount (entry environment : String) (count : Nat)
  /-- A file for a run that is not asked (entry, environment). -/
  | unmatchedRun (entry environment : String)
  deriving DecidableEq, Repr

/-- A refusal as text. -/
def DeriveRefusal.text : DeriveRefusal → String
  | .further => "further requirements are not derived"
  | .rangeNotEveryParameter o => s!"{o}: the range does not constrain every parameter"
  | .rangeNotWellFormed o => s!"{o}: the range is not well-formed"
  | .noEnvironment o => s!"{o}: no environment is asked at its site"
  | .duplicateRuns => "two runs asked have one identity"
  | .runCount e env n => s!"the run of {e} in {env} has {n} files, not one"
  | .unmatchedRun e env => s!"a file for a run not asked: {e} in {env}"

/-- The refusals of an offer of the input. -/
def offerRefusals (input : GenerationInput m need conv) (envs : Environments)
    (o : Offer m need conv) : List DeriveRefusal :=
  (if o.lowering.model.params.length == input.range.bounds.intervals.length then []
    else [.rangeNotEveryParameter o.label]) ++
  (if (o.lowering.range input.range.bounds.intervals).wellFormed then []
    else [.rangeNotWellFormed o.label]) ++
  (if (envs o.site).isEmpty then [.noEnvironment o.label] else [])

/-- **Every refusal of a derivation**, in a fixed order. -/
def refusals (input : GenerationInput m need conv) (envs : Environments) (runs : List Run) :
    List DeriveRefusal :=
  let ks := keysOf input envs
  (if input.request.further.isEmpty then [] else [.further]) ++
  (input.offers.filter fun o => isOk (o.code? input.name)).flatMap (offerRefusals input envs) ++
  (if decide (ks.map (·.id)).Nodup then [] else [.duplicateRuns]) ++
  ks.filterMap (fun k =>
    let n := (runs.filter (·.id == k.id)).length
    if n == 1 then none else some (.runCount k.claim k.environment n)) ++
  runs.filterMap fun r =>
    if ks.any (·.id == r.id) then none else some (.unmatchedRun r.entry r.environment)

/-- **The derived claims of a generation input.** Its constructor is private: `derive` makes it.
It holds what it was derived from and the proof that `derive` accepted that. -/
structure Derived (input : GenerationInput m need conv) where
  private mk ::
  references : References
  environments : Environments
  runs : List Run
  accepted : refusals input environments runs = []

/-- The file of the run `k`: the one run with its identity (`""`, which is unreadable, when there
is none; an accepted derivation has exactly one). -/
def fileFor (runs : List Run) (k : Keys input) : String :=
  ((runs.find? (·.id == k.id)).map (·.file)).getD ""

/-- **The claim sets**: for each run asked, its keys and its claims. -/
def Derived.sets (d : Derived input) : List (Keys input × List Assurance.Claim) :=
  (keysOf input d.environments).map fun k => (k, claimsFor k d.references (fileFor d.runs k))

/-- **The derived claims**: every claim set, in the order of the runs asked. -/
def Derived.claims (d : Derived input) : List Assurance.Claim := d.sets.flatMap (·.2)

/-- **Derive the claims** of `input` from the reviewed references `refs`, the environments
`envs` and the runs `runs`, or every reason to refuse. -/
def derive (input : GenerationInput m need conv) (refs : References) (envs : Environments)
    (runs : List Run) : Except (List DeriveRefusal) (Derived input) :=
  if h : refusals input envs runs = [] then .ok ⟨refs, envs, runs, h⟩
  else .error (refusals input envs runs)

/-! ## Theorems -/

/-- The key of a claim and of a requirement: id and subject. -/
def claimKey (c : Assurance.Claim) : String × Option String := (c.id, c.subject)

def reqKey (r : Assurance.Requirement) : String × Option String := (r.claim, r.subject)

/-- A run never gives `proven`, and gives `tested` only when it corresponds and every planned
input ran. -/
theorem Outcome.status_ne_proven (o : Outcome) :
    o.status ≠ .proven ∧ (o.status = .tested → ∃ c, o = .ran c ∧ c.planned ≤ c.samples) := by
  cases o with
  | refuted => exact ⟨by simp [Outcome.status], by simp [Outcome.status]⟩
  | unknown => exact ⟨by simp [Outcome.status], by simp [Outcome.status]⟩
  | ran c =>
    simp only [Outcome.status]
    by_cases h : c.samples < c.planned
    · simp only [h, ite_true]; exact ⟨by decide, fun h' => by cases h'⟩
    · simp only [h, ite_false]; exact ⟨by decide, fun _ => ⟨c, rfl, by omega⟩⟩

/-- The level of an outcome is `tested`, `refuted` or `unknown`. -/
theorem Outcome.status_cases (o : Outcome) :
    o.status = .tested ∨ o.status = .refuted ∨ o.status = .unknown := by
  cases o with
  | refuted => simp [Outcome.status]
  | unknown => simp [Outcome.status]
  | ran c =>
    simp only [Outcome.status]
    by_cases h : c.samples < c.planned <;> simp [h]

variable {k : Keys input} {refs : References} {file : String}

/-- **The keys are the library's**: the claims of a run are, in order, the requirements of
`Offer.asks` of its entry at the printed code, with their ids and subjects. -/
theorem claimsFor_keys : (claimsFor k refs file).map claimKey = k.asks.map reqKey := by
  simp [claimsFor, claimKey, reqKey, claimOf, Function.comp_def]

/-- A run derives two claims, the code link and the entry's. -/
theorem claimsFor_length : (claimsFor k refs file).length = 2 := by
  simp [claimsFor, Keys.asks, Offer.asks]

/-- A claim of a run that is not refuted is over the asked range, `Lowering.range` of the
input's intervals. -/
theorem claimsFor_range {c : Assurance.Claim} (hc : c ∈ claimsFor k refs file)
    (hr : c.status ≠ .refuted) : c.domain = some k.range := by
  obtain ⟨r, hmem, rfl⟩ := List.mem_map.1 hc
  have hdom : r.domain = some k.range := by
    simp only [Keys.asks, Offer.asks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> rfl
  cases ho : outcome k refs file with
  | refuted p s => simp [claimOf, ho, Outcome.status] at hr
  | unknown w => simp [claimOf, hdom]
  | ran c => simp [claimOf, hdom]

/-- **A failure is always a refutation**: when the file reports a failure, both claims of the
run are `refuted`, whatever else the file holds, whichever references are given, and whatever
mismatch its other fields would have. -/
theorem derive_failure (hf : reportsFailure file = true) :
    (claimsFor k refs file).length = 2 ∧ ∀ c ∈ claimsFor k refs file, c.status = .refuted := by
  refine ⟨claimsFor_length, ?_⟩
  intro c hc
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc
  simp [claimOf, outcome, read_failure hf, Outcome.status]

/-- **An unreadable file is a claim, not a rejection**: both claims of the run are `unknown`. -/
theorem derive_unreadable {why : String} (hu : Result.read file = .unreadable why) :
    ∀ c ∈ claimsFor k refs file, c.status = .unknown := by
  intro c hc
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc
  simp [claimOf, outcome, hu, Outcome.status]

/-- **A result that does not correspond is a claim at `unknown`.** -/
theorem derive_mismatch {r : Result} {ms : List Mismatch} (hr : Result.read file = .ok r)
    (hm : Correspond.check k refs r = .error ms) :
    ∀ c ∈ claimsFor k refs file, c.status = .unknown := by
  intro c hc
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hc
  simp [claimOf, outcome, hr, hm, Outcome.status]

/-- **`tested` needs a result that corresponds**, with every planned input run. -/
theorem derive_tested {c : Assurance.Claim} (hc : c ∈ claimsFor k refs file)
    (ht : c.status = .tested) :
    ∃ r ch, Result.read file = .ok r ∧ Correspond.check k refs r = .ok ch ∧
      ch.planned ≤ ch.samples := by
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hc
  obtain ⟨-, h⟩ := Outcome.status_ne_proven (outcome k refs file)
  obtain ⟨ch, ho, hle⟩ := h ht
  unfold outcome at ho
  cases hr : Result.read file with
  | failed f s => simp [hr] at ho
  | unreadable w => simp [hr] at ho
  | ok r =>
    simp only [hr] at ho
    cases hch : Correspond.check k refs r with
    | error ms => simp [hch] at ho
    | ok ch' =>
      simp only [hch, Outcome.ran.injEq] at ho
      cases ho
      exact ⟨r, _, rfl, hch, hle⟩

theorem derive_ok {refs : References} {envs : Environments} {runs : List Run} {d : Derived input}
    (h : derive input refs envs runs = .ok d) :
    d.references = refs ∧ d.environments = envs ∧ d.runs = runs := by
  unfold derive at h
  by_cases hq : refusals input envs runs = []
  · simp only [hq, ↓reduceDIte, Except.ok.injEq] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · simp [hq] at h

/-- `derive` refuses exactly when there is a refusal, and then with all of them. -/
theorem derive_error {refs : References} {envs : Environments} {runs : List Run}
    {rs : List DeriveRefusal} (h : derive input refs envs runs = .error rs) :
    rs = refusals input envs runs ∧ rs ≠ [] := by
  unfold derive at h
  by_cases hq : refusals input envs runs = []
  · simp [hq] at h
  · simp only [hq, ↓reduceDIte, Except.error.injEq] at h; subst h; exact ⟨rfl, hq⟩

/-- **No derived claim is `proven`**, for every `Derived`. -/
theorem derive_not_proven (d : Derived input) : ∀ c ∈ d.claims, c.status ≠ .proven := by
  intro c hc
  simp only [Derived.claims, Derived.sets, List.flatMap_map, List.mem_flatMap] at hc
  obtain ⟨k, -, hc⟩ := hc
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc
  exact (Outcome.status_ne_proven _).1

theorem refusals_nil {envs : Environments} {runs : List Run}
    (h : refusals input envs runs = []) :
    input.request.further = [] ∧
      (∀ o ∈ input.offers, isOk (o.code? input.name) = true → (envs o.site).isEmpty = false) ∧
      ((keysOf input envs).map (·.id)).Nodup ∧
      (∀ k ∈ keysOf input envs, (runs.filter (·.id == k.id)).length = 1) ∧
      (∀ r ∈ runs, ∃ k ∈ keysOf input envs, k.id = r.id) := by
  simp only [refusals, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨hf, ho⟩, hn⟩, hk⟩, hr⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases hfu : input.request.further with
    | nil => rfl
    | cons _ _ => simp [hfu] at hf
  · intro o hmem hok
    have := List.flatMap_eq_nil_iff.1 ho o (List.mem_filter.2 ⟨hmem, hok⟩)
    simp only [offerRefusals, List.append_eq_nil_iff] at this
    cases he : (envs o.site).isEmpty with
    | false => rfl
    | true => simp [he] at this
  · by_cases hd : ((keysOf input envs).map (·.id)).Nodup
    · exact hd
    · simp [hd] at hn
  · intro k hk'
    have := List.filterMap_eq_nil_iff.1 hk k hk'
    by_cases h1 : (runs.filter (·.id == k.id)).length = 1
    · exact h1
    · simp [h1] at this
  · intro r hr'
    have := List.filterMap_eq_nil_iff.1 hr r hr'
    by_cases h1 : (keysOf input envs).any (·.id == r.id) = true
    · obtain ⟨k, hk1, hk2⟩ := List.any_eq_true.1 h1
      exact ⟨k, hk1, by simpa using hk2⟩
    · simp [h1] at this

/-- **Every asked requirement has exactly one derived claim**, for every `Derived`: there is
one claim set for each run asked, in order, with distinct identities, each run asked had
exactly one file and every file was for a run asked; the claims of a set are, one for one, the
requirements of `Offer.asks` of its entry, at `tested`, `refuted` or `unknown`, and those not
refuted are over the asked range; and the request has no further requirement. -/
theorem derived_complete (d : Derived input) :
    d.sets.map (·.1) = keysOf input d.environments ∧
      ((keysOf input d.environments).map (·.id)).Nodup ∧
      (∀ k ∈ keysOf input d.environments, (d.runs.filter (·.id == k.id)).length = 1) ∧
      (∀ r ∈ d.runs, ∃ k ∈ keysOf input d.environments, k.id = r.id) ∧
      (∀ o ∈ input.offers, isOk (o.code? input.name) = true →
        (d.environments o.site).isEmpty = false) ∧
      (∀ s ∈ d.sets, s.2.map claimKey = s.1.asks.map reqKey ∧
        ∀ c ∈ s.2, (c.status = .tested ∨ c.status = .refuted ∨ c.status = .unknown) ∧
          (c.status ≠ .refuted → c.domain = some s.1.range)) ∧
      input.request.further = [] := by
  obtain ⟨hf, he, hn, hk, hr⟩ := refusals_nil d.accepted
  refine ⟨by simp [Derived.sets, Function.comp_def], hn, hk, hr, he, ?_, hf⟩
  intro s hs
  simp only [Derived.sets, List.mem_map] at hs
  obtain ⟨k, -, rfl⟩ := hs
  refine ⟨claimsFor_keys, fun c hc => ⟨?_, claimsFor_range hc⟩⟩
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc
  exact Outcome.status_cases _

/-- **A derivation never stands for further requirements.** -/
theorem derived_further (d : Derived input) : input.request.further = [] :=
  (derived_complete d).2.2.2.2.2.2

/-! ## The audit -/

deriving instance DecidableEq for Assurance.Claim

/-- **The audit, both ways**: the claims passed are the derived claims, as multisets. -/
def audit (used derived : List Assurance.Claim) : Bool := used.isPerm derived

theorem audit_iff {used derived : List Assurance.Claim} :
    audit used derived = true ↔ used.Perm derived := List.isPerm_iff

theorem audit_length {used derived : List Assurance.Claim} (h : audit used derived = true) :
    used.length = derived.length :=
  (audit_iff.1 h).length_eq

/-- An added claim fails the audit, a duplicated one included. -/
theorem audit_add (c : Assurance.Claim) (derived : List Assurance.Claim) :
    audit (c :: derived) derived = false := by
  cases h : audit (c :: derived) derived
  · rfl
  · have := audit_length h; simp at this

/-- A dropped claim fails the audit. -/
theorem audit_drop (c : Assurance.Claim) (used : List Assurance.Claim) :
    audit used (c :: used) = false := by
  cases h : audit used (c :: used)
  · rfl
  · have := audit_length h; simp at this

end Evidentc.Realization.Evidence
