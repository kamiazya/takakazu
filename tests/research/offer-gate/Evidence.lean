import OfferAxiomGate
import CompleteJudging

/-!
# Research: deriving claims from a result file, and generating from them

Research prototype, outside the `Evidentc` library (its globs do not select this directory), so
the library check and its axiom shards do not read it. It imports the two sibling prototypes, so
they are compiled first, as modules rooted at this directory. From the repository root, after
`lake build Evidentc.Realization.GenerateExamples`:

    O=.lake/build/research/offer-gate; mkdir -p $O
    for f in OfferAxiomGate CompleteJudging Evidence; do
      LEAN_PATH=$O lake env lean -R tests/research/offer-gate -o $O/$f.olean \
        tests/research/offer-gate/$f.lean
    done
    LEAN_PATH=$O lake env lean tests/research/offer-gate/EvidenceControls.lean

(`lake env` keeps the directory of a `LEAN_PATH` that is already set.) No `check.sh` and
no CI job runs this directory: the controls are evidence only when run by hand.

**What it does.** A test runner writes a `KEY=VALUE` result file for the printed text of an
offer against a reviewed reference. `derive input refs file` turns it into claims, and
`generateWithEvidence input refs file` generates from `input` only if the claims passed in it
are exactly those claims. `refs` maps a claim id to the digests of the references reviewed for
that claim; the claim looked up is the entry's, taken from the offer, so a reference reviewed
for another contract refuses.

* **Keys from the library, not from the caller** (`Keys`, `derive_keys`). The input must hold one
  offer with one entry. Every derived claim is one requirement of `Offer.asks` for that entry
  (the code link, then the entry's claim), at the code `Offer.code?` prints under the input's
  name, over the input's range: its id, subject and range are the requirement's. The caller
  passes no id, no interval, no subject and no point.
* **The file is checked against what is recomputed here**: the subject digest
  (`Offer.subjectRef` of the printed text), the range text (`Lowering.range` of the input's
  intervals), a reference reviewed for the entry's claim that is not the generated code, a
  broken copy that was found (`control_differ > 0`), and `0 < planned`, `samples ≤ planned ≤`
  the size of the range.
* **A failure is always a refutation** (`derive_failure`), read fail-closed. Lines are split at
  `\n` and at `\r`. Keys and values are `normalized` for this reading: ASCII white space and the
  Unicode spaces and format characters of `ignorable` removed, ASCII case-folded. When any
  `differ` line has a value other than `0` (`3`, `3 of 1000`, `+3`, a full-width digit, `00`,
  an empty value; ` 0 ` reads as `0`), any `first` line is present, even with a blank value, or
  any other key contains `differ` or `first` (`Differ`, `DIFFER`, `differ` with a zero-width
  space, `first_input`; `control_differ` excepted), every derived claim is `refuted`, whatever
  the other fields say. Under `coverage=sampled` a `distinct` that is present must not exceed
  the samples. Its range is the reported point when `first` gives
  one value per parameter inside the range, and otherwise the whole range. Any other file that
  does not read or does not match is an error, which refuses generation: no record is dropped
  silently.
* **The level is computed** (`Verdict.status`): `refuted` on a failure, `unknown` when fewer
  inputs ran than were planned, else `tested`. No path gives `proven` (`derive_not_proven`).
* **The scope says what was run**: `sampled: S of N inputs, not all inputs; …`, or
  `exhaustive: all N inputs of the range ran; …`. The runner must state `coverage=sampled` or
  `coverage=exhaustive`; any other value refuses. Exhaustive also needs `distinct=N`, and is
  accepted only when the samples and the distinct inputs are both `N`; otherwise it refuses.
  `coverage_exhaustive` is a theorem about the function `coverage` alone. That the `N` passed to
  it is the size of the range computed from the lowering (`rangeSize` of `Keys.range`) holds by
  reading `checkedVerdict`, and is not a theorem.
* **The audit is two-way** (`audit_iff`): the claims passed and the derived claims must be equal
  as multisets, so a dropped, an added and a duplicated claim each fail (`audit_add`,
  `audit_drop`).
* **Complete judging** (`generateWithEvidence_ok`): after the audit, generation is
  `generateComplete` of `CompleteJudging.lean` with the inventory counted from the derived
  claims. **With that inventory the complete judging is vacuous**: behind the two-way audit it
  adds nothing (`complete_redundant`: the inventory then equals the one counted from the claims
  passed, and `generateComplete_reissued` applies). It becomes meaningful only with an inventory
  from an independent issuer, which `generateAgainst` takes. Where such an inventory comes from,
  and why it would be trusted, is open. A control shows one catching a refutation that both the
  caller and the derivation omitted. The audit is what refuses a count-preserving replacement,
  which the inventory alone misses (a control pins both). A refuted derived claim missing from
  what is passed refuses (`generateWithEvidence_missing`).
* **The axiom verdict is on the constant generated from** (`#generate_with_evidence`). The
  command takes one name. It refuses (an error) when that constant or `generateWithEvidence`
  depends on an axiom outside `OfferGate.standardAxioms`, using `OfferGate.outsideStandard`
  from `OfferAxiomGate.lean`, and only then evaluates the generation of that same constant.
  It gates only those two constants: not `report`, and not the terms given for the
  references and the file. The link is structural inside the command; a caller who calls
  `generateWithEvidence` directly gets no axiom verdict.

What it does not do, and trusts:

* **The file is trusted to be the runner's.** A file written by hand with the right digests and
  counts passes. Re-running the test is the only remedy.
* **Only the requirements of `Offer.asks`.** The request's further requirements are not derived
  here; with any, the two-way audit fails, since their claims are not derived.
* **One offer, one entry, one file.** Which contract the reference checks is not determined for
  an offer with several entries, so one is refused.
* `@[implemented_by]`, `@[extern]`, `@[csimp]` and the kernel replay (`lean4checker`) are separate
  checks, not done here; every `#guard` and the command's evaluation run compiled code and share
  that gap, as stated in `OfferAxiomGate.lean`.
-/

open Evidentc Evidentc.Realization Evident.Computation Evident.Verification

namespace Evidence

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-! ## The keys -/

/-- The range as the runner is given it, and as it states it back. -/
def rangeText (d : Assurance.Domain) : String :=
  ",".intercalate (d.constraints.map fun (n, i) => s!"{n}={i.lo}..{i.hi}")

/-- The number of inputs of a range: the product of the widths of its intervals. Meant for a
well-formed range that constrains every parameter, which `keys` checks. -/
def rangeSize (d : Assurance.Domain) : Nat :=
  d.constraints.foldl (fun n p => n * (p.2.hi - p.2.lo + 1).toNat) 1

/-- **What every derived claim is keyed by**, built from the input only: its one offer, the one
entry of that offer, and the code the offer prints under the input's name. -/
structure Keys (input : GenerationInput m need conv) where
  offer : Offer m need conv
  member : offer.Member
  code : Code
  single : input.offers = [offer]
  printed : offer.code? input.name = .ok code

/-- The range asked of every derived claim: the input's intervals on the lowered parameters. -/
def Keys.range {input : GenerationInput m need conv} (k : Keys input) : Assurance.Domain :=
  k.offer.lowering.range input.range.bounds.intervals

/-- The requirements a run speaks to: `Offer.asks` of the entry, the code link then the entry's
claim. -/
def Keys.asks {input : GenerationInput m need conv} (k : Keys input) : List Assurance.Requirement :=
  k.offer.asks k.member input.request input.range.bounds k.code

/-- The parameter names of the lowered model, in order. -/
def Keys.params {input : GenerationInput m need conv} (k : Keys input) : List String :=
  k.offer.lowering.model.params

/-- **Build the keys** from the input, or say why there are none. -/
def keys (input : GenerationInput m need conv) : Except String (Keys input) :=
  match hs : input.offers with
  | [o] =>
    match he : o.entries with
    | [e] =>
      match hc : o.code? input.name with
      | .ok code =>
        let k : Keys input :=
          { offer := o, member := ⟨e, by rw [he]; exact List.mem_singleton_self e⟩, code
            single := hs, printed := hc }
        if k.params.length != input.range.intervals.length then
          .error "the range does not constrain every parameter"
        else if !k.range.wellFormed then .error "the range is not well-formed"
        else .ok k
      | .error _ => .error "the offer is not printed"
    | _ => .error "the offer must have exactly one entry"
  | _ => .error "the input must hold exactly one offer"

/-! ## Reading the file -/

/-- The lines of a file, split at `\n` and at `\r` (so LF, CRLF and CR line endings read
alike), blank lines skipped. -/
def lines (file : String) : List String :=
  ((file.splitOn "\n").flatMap (·.splitOn "\r")).filter (!·.isEmpty)

/-- A text without white space at either end. -/
def trimmed (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- A `KEY=VALUE` line, split at the first `=`, the key without surrounding blanks. -/
def field (line : String) : Option (String × String) :=
  match line.splitOn "=" with
  | key :: v :: vs => some (trimmed key, "=".intercalate (v :: vs))
  | _ => none

/-- The fields of the file. -/
def read (file : String) : List (String × String) := (lines file).filterMap field

/-- A character that reading a failure ignores: ASCII white space, and the Unicode spaces and
format characters NBSP U+00A0, U+1680, U+180E, U+2000–U+200F, U+2028–U+202F, U+205F–U+2064,
U+3000 and U+FEFF. -/
def ignorable (c : Char) : Bool :=
  c.isWhitespace || [0xA0, 0x1680, 0x180E, 0x205F, 0x3000, 0xFEFF].contains c.val ||
    (0x2000 ≤ c.val && c.val ≤ 0x200F) || (0x2028 ≤ c.val && c.val ≤ 0x202F) ||
    (0x2060 ≤ c.val && c.val ≤ 0x2064)

/-- A key or value as a failure is read: ignorable characters removed, ASCII case-folded. -/
def normalized (s : String) : String :=
  String.ofList ((s.toList.filter (!ignorable ·)).map Char.toLower)

/-- **Whether the file reports a failure**, read fail-closed over every line, with keys and
values `normalized`: a `differ` whose value is anything but `0`, a `first`, whatever its value,
a blank one included, and any other key that contains `differ` or `first` (a spelling of one of
them) except the known key `control_differ`. -/
def reportsFailure (file : String) : Bool :=
  (read file).any fun (key, v) =>
    let k := normalized key
    (k == "differ" && normalized v != "0") || k == "first" ||
      (k != "differ" && k != "control_differ" &&
        ((k.splitOn "differ").length > 1 || (k.splitOn "first").length > 1))

/-- The fields that are kept as notes in the evidence. -/
def noteKeys : List String :=
  ["inputs", "seed", "against", "program_sha256", "tool", "device_type", "trusted", "control"]

/-- Every key a result file may hold. -/
def knownKeys : List String :=
  ["subject", "range", "reference_sha256", "control_differ", "planned", "samples", "differ",
    "first", "coverage", "distinct"] ++ noteKeys

/-- The reviewed references: for a claim id, the digests of the references reviewed for that
claim. -/
abbrev References := List (String × List String)

/-- The digests reviewed for the claim `id`, from every entry listed for it. -/
def reviewedFor (refs : References) (id : String) : List String :=
  (refs.filter (·.1 == id)).flatMap (·.2)

/-- How much of the range ran. -/
inductive Coverage where
  | exhaustive (size : Nat)
  | sampled (samples size : Nat)
  deriving DecidableEq, Repr

/-- The coverage the runner states, checked: `sampled` as stated, or `exhaustive` only when the
runner says so and both the samples and the distinct inputs are the size of the range; `none`
(a refusal) when the runner says exhaustive and the counts do not show it. -/
def coverage (saidExhaustive : Bool) (samples distinct size : Nat) : Option Coverage :=
  if saidExhaustive then
    if samples = size ∧ distinct = size then some (.exhaustive size) else none
  else some (.sampled samples size)

/-- The first words of the scope. -/
def Coverage.text : Coverage → String
  | .exhaustive n => s!"exhaustive: all {n} inputs of the range ran"
  | .sampled s n => s!"sampled: {s} of {n} inputs, not all inputs"

/-- **No exhaustiveness without every input**, about `coverage` alone: it says `exhaustive`
only when the runner said so and the samples and the distinct inputs are both the size `n` it
is given. -/
theorem coverage_exhaustive {b : Bool} {s d n k : Nat} (h : coverage b s d n = some (.exhaustive k)) :
    b = true ∧ s = n ∧ d = n ∧ k = n := by
  unfold coverage at h
  cases b with
  | false => simp at h
  | true =>
    simp only [ite_true] at h
    split at h
    · next hc => cases h; exact ⟨rfl, hc.1, hc.2, rfl⟩
    · cases h

/-- What a run says. -/
inductive Verdict where
  /-- A failure was reported: at this point of the range, or `none` for the whole range. -/
  | failed (point : Option Assurance.Domain) (said : String)
  /-- No failure was reported, after every field matched. -/
  | ran (planned samples : Nat) (cov : Coverage) (said trusted : String)

/-- **The level is computed**, never written. -/
def Verdict.status : Verdict → Assurance.Status
  | .failed .. => .refuted
  | .ran planned samples _ _ _ => if samples < planned then .unknown else .tested

/-- A run never gives `proven`, and gives `tested` only when every planned input ran with no
failure reported. -/
theorem Verdict.status_ne_proven (v : Verdict) :
    v.status ≠ .proven ∧
      (v.status = .tested → ∃ p s n a t, v = .ran p s n a t ∧ p ≤ s) := by
  cases v with
  | failed => exact ⟨by simp [Verdict.status], by simp [Verdict.status]⟩
  | ran p s n a t =>
    simp only [Verdict.status]
    by_cases h : s < p
    · simp only [h, ite_true]; exact ⟨by decide, fun h' => by cases h'⟩
    · simp only [h, ite_false]; exact ⟨by decide, fun _ => ⟨p, s, n, a, t, rfl, by omega⟩⟩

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

/-- The verdict of a file that reports a failure: no other field is read. -/
def failedVerdict {input : GenerationInput m need conv} (k : Keys input) (file : String) :
    Verdict :=
  let fields := read file
  let said := "; ".intercalate (fields.filter (["differ", "first"].contains ·.1) |>.map
    fun (key, v) => s!"{key}: {v}")
  .failed (failurePoint k.params k.range (fields.lookup "first")) said

/-- The verdict of a file that reports no failure: every field is checked. -/
def checkedVerdict {input : GenerationInput m need conv} (k : Keys input)
    (references : References) (file : String) : Except String Verdict := do
  let fields := read file
  for line in lines file do
    let some (key, _) := field line | throw s!"a line is not KEY=VALUE: {line}"
    unless knownKeys.contains key do throw s!"unknown key {key}"
    unless (fields.filter (·.1 == key)).length == 1 do throw s!"{key} is given twice"
  let get (key : String) : Except String String :=
    match fields.lookup key with
    | some v => if v.isEmpty then .error s!"{key} is empty" else .ok v
    | none => .error s!"{key} is missing"
  let nat (key : String) : Except String Nat := do
    let some n := (← get key).toNat? | .error s!"{key} is not a number"
    return n
  let text := k.code.print
  unless (← get "subject") == Offer.subjectRef (subject k.offer.site text) do
    throw "the run was of another text or site"
  unless (← get "range") == rangeText k.range do throw "the run was for another range"
  let reference ← get "reference_sha256"
  unless (reviewedFor references k.member.1.claim).contains reference do
    throw s!"the reference is not one reviewed for the claim {k.member.1.claim}"
  if Offer.textRef text == "sha256:" ++ reference then throw "the reference is the generated code"
  let control ← nat "control_differ"
  if control == 0 then throw "the broken copy was not found"
  let (planned, samples) := (← nat "planned", ← nat "samples")
  unless normalized (← get "differ") == "0" do throw "differ is not 0"
  if planned == 0 then throw "no inputs"
  let size := rangeSize k.range
  unless samples ≤ planned && planned ≤ size do throw "the counts exceed the plan or the range"
  let saidExhaustive ← match ← get "coverage" with
    | "exhaustive" => pure true
    | "sampled" => pure false
    | other => throw s!"coverage is neither exhaustive nor sampled: {other}"
  let distinct ← if saidExhaustive then nat "distinct" else pure 0
  if !saidExhaustive && (fields.lookup "distinct").isSome then
    unless (← nat "distinct") ≤ samples do throw "distinct exceeds the samples"
  let some cov := coverage saidExhaustive samples distinct size
    | throw "coverage says exhaustive, but the samples or the distinct inputs are not the range"
  let notes ← noteKeys.mapM fun key => return (key, ← get key)
  let said := "; ".intercalate ((notes.filter (!["trusted", "inputs"].contains ·.1) ++
      [("reference_sha256", reference), ("control_differ", toString control)]).map
    fun (key, v) => s!"{key}: {v}")
  return .ran planned samples cov s!"{(notes.lookup "inputs").getD ""}; {said}"
    ((notes.lookup "trusted").getD "")

/-- **Read the file** for the keys `k`: a reported failure first, whatever else it says, and
only otherwise every check. -/
def verdict {input : GenerationInput m need conv} (k : Keys input) (references : References)
    (file : String) : Except String Verdict :=
  if reportsFailure file then .ok (failedVerdict k file) else checkedVerdict k references file

/-! ## Deriving -/

/-- The scope of a verdict: the counts first. -/
def Verdict.scope : Verdict → String
  | .failed none _ => "failed: the text differs from the reference at an input of the range"
  | .failed (some p) _ => s!"failed: the text differs from the reference at {rangeText p}"
  | .ran planned _ cov _ trusted =>
    s!"{cov.text}; {planned} planned; the values of the text against the " ++
      s!"reference; not checked: {trusted}"

/-- The evidence of a verdict. -/
def Verdict.evidence : Verdict → String
  | .failed _ said => s!"failure reported: {said}"
  | .ran _ _ _ said _ => said

/-- The claim of the requirement `r` from the verdict `v`: its id, subject and range are `r`'s,
except that a failure at a point of the range states that point. -/
def claimOf (v : Verdict) (r : Assurance.Requirement) : Assurance.Claim :=
  { id := r.claim, status := v.status, evidence := v.evidence, scope := v.scope, premises := []
    assumptions := [], subject := r.subject
    domain := match v with
      | .failed (some p) _ => some p
      | _ => r.domain }

/-- **Derive the claims** of the input's one offer from the result file. -/
def derive (input : GenerationInput m need conv) (references : References) (file : String) :
    Except String (List Assurance.Claim) :=
  match keys input with
  | .error e => .error e
  | .ok k => (verdict k references file).map fun v => k.asks.map (claimOf v)

/-- The key of a claim and of a requirement: id and subject. -/
def claimKey (c : Assurance.Claim) : String × Option String := (c.id, c.subject)

def reqKey (r : Assurance.Requirement) : String × Option String := (r.claim, r.subject)

variable {input : GenerationInput m need conv} {refs : References} {file : String}
  {cs : List Assurance.Claim}

theorem derive_eq {k : Keys input} (hk : keys input = .ok k) :
    derive input refs file = (verdict k refs file).map fun v => k.asks.map (claimOf v) := by
  unfold derive
  rw [hk]

theorem derive_ok {cs : List Assurance.Claim} (h : derive input refs file = .ok cs) :
    ∃ k v, keys input = .ok k ∧ verdict k refs file = .ok v ∧ cs = k.asks.map (claimOf v) := by
  cases hk : keys input with
  | error e => unfold derive at h; rw [hk] at h; cases h
  | ok k =>
    rw [derive_eq hk] at h
    cases hv : verdict k refs file with
    | error e => rw [hv] at h; cases h
    | ok v =>
      rw [hv] at h
      cases h
      exact ⟨k, v, rfl, hv, rfl⟩

/-- **The keys are the library's**: the derived claims are, in order, the requirements of
`Offer.asks` of the input's one offer and its one entry, at the code it prints under the
input's name, with their ids and subjects; a claim that is not refuted is over the requirement's
range. -/
theorem derive_keys (h : derive input refs file = .ok cs) :
    ∃ k : Keys input, keys input = .ok k ∧
      k.asks = k.offer.asks k.member input.request input.range.bounds k.code ∧
      cs.map claimKey = k.asks.map reqKey ∧
      ∀ c ∈ cs, c.status ≠ .refuted → c.domain = some k.range := by
  obtain ⟨k, v, hk, -, rfl⟩ := derive_ok h
  refine ⟨k, hk, rfl, by simp [claimKey, reqKey, claimOf, Function.comp_def], ?_⟩
  intro c hc hnr
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
  have hdom : r.domain = some k.range := by
    simp only [Keys.asks, Offer.asks, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  cases v with
  | failed p s => exact absurd rfl hnr
  | ran => exact hdom

/-- There are two derived claims, the code link and the entry's. -/
theorem keys_asks_length (k : Keys input) : k.asks.length = 2 := rfl

/-- **No derived claim is `proven`.** -/
theorem derive_not_proven (h : derive input refs file = .ok cs) :
    ∀ c ∈ cs, c.status ≠ .proven := by
  obtain ⟨k, v, -, -, rfl⟩ := derive_ok h
  intro c hc
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc
  exact (Verdict.status_ne_proven v).1

/-- **A failure is always a refutation**: when the file reports a failure and the keys exist,
the derivation succeeds, whatever the other fields say, with two claims, every one `refuted`. -/
theorem derive_failure {k : Keys input} (hk : keys input = .ok k)
    (hf : reportsFailure file = true) :
    ∃ cs, derive input refs file = .ok cs ∧ cs.length = 2 ∧ ∀ c ∈ cs, c.status = .refuted := by
  rw [derive_eq hk]
  unfold verdict
  simp only [hf, ↓reduceIte]
  refine ⟨_, rfl, by simp [keys_asks_length], ?_⟩
  intro c hc
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc
  rfl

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

/-! ## Generation -/

open OfferGate.Complete in
/-- Why generation from a result file refuses. -/
inductive EvidenceRefusal where
  /-- The file gave no claims: the reason. -/
  | evidence (why : String)
  /-- The claims passed are not the derived claims: their numbers. -/
  | audit (passed derived : Nat)
  /-- The generation, or its complete judging against the derived inventory, refused. -/
  | generation (incomplete : Bool)

/-- A refusal as text. -/
def EvidenceRefusal.text : EvidenceRefusal → String
  | .evidence why => s!"no claims from the file: {why}"
  | .audit p d => s!"the claims passed ({p}) are not the derived claims ({d})"
  | .generation true => "generation refused: the claims are not complete against the inventory"
  | .generation false => "generation refused"

open OfferGate.Complete in
/-- Derive, audit both ways, then `generateComplete` against the inventory `issuer` gives for the
derived claims: one counted from the derivation (`generateWithEvidence`), or one an independent
issuer states, ignoring its argument. -/
def generateAgainst (issuer : List Assurance.Claim → Assurance.ClaimInventory)
    (input : GenerationInput m need conv) (references : References) (file : String) :
    Except EvidenceRefusal (Offer.Generated m need conv) :=
  match derive input references file with
  | .error why => .error (.evidence why)
  | .ok derived =>
    if audit input.claims derived then
      match generateComplete (issuer derived) input with
      | .ok g => .ok g
      | .error (.incomplete _) => .error (.generation true)
      | .error (.generation _) => .error (.generation false)
    else .error (.audit input.claims.length derived.length)

open OfferGate.Complete in
/-- **Generate from a result file**: derive, audit both ways, then `generateComplete` with the
inventory counted from the derived claims (vacuous behind the audit, `complete_redundant`). -/
def generateWithEvidence (input : GenerationInput m need conv) (references : References)
    (file : String) : Except EvidenceRefusal (Offer.Generated m need conv) :=
  generateAgainst inventoryOf input references file

open OfferGate.Complete in
/-- **What generation from a result file accepts**: the derived claims, equal as multisets to
the claims passed, and a generation of the input that its complete judging against the derived
inventory accepts. -/
theorem generateWithEvidence_ok {g : Offer.Generated m need conv}
    (h : generateWithEvidence input refs file = .ok g) :
    ∃ derived, derive input refs file = .ok derived ∧ input.claims.Perm derived ∧
      generateComplete (inventoryOf derived) input = .ok g ∧ Offer.generate input = .ok g := by
  unfold generateWithEvidence generateAgainst at h
  split at h
  · cases h
  · next derived hd =>
    split at h
    · next ha =>
      split at h
      · next g' hg =>
        cases h
        exact ⟨derived, hd, audit_iff.1 ha, hg, (generateComplete_ok_iff.1 hg).1⟩
      · cases h
      · cases h
    · cases h

open OfferGate.Complete in
theorem inventoryOf_perm {cs cs' : List Assurance.Claim} (h : cs.Perm cs') :
    inventoryOf cs = inventoryOf cs' := by
  funext k s
  exact h.countP_eq _

open OfferGate.Complete in
/-- **Behind the two-way audit the inventory adds nothing**: when the claims passed are the
derived claims as multisets, complete judging against the derived inventory accepts exactly
what `Offer.generate` accepts. -/
theorem complete_redundant {derived : List Assurance.Claim} (h : input.claims.Perm derived) :
    (∃ g, generateComplete (inventoryOf derived) input = .ok g) ↔
      ∃ g, Offer.generate input = .ok g := by
  rw [← inventoryOf_perm h]
  exact generateComplete_reissued

/-- **A refuted derived claim missing from what is passed refuses.** -/
theorem generateWithEvidence_missing {derived : List Assurance.Claim} {c : Assurance.Claim}
    (hd : derive input refs file = .ok derived) (hc : c ∈ derived) (hcs : c ∉ input.claims) :
    ∀ g, generateWithEvidence input refs file ≠ .ok g := by
  intro g h
  obtain ⟨d, hd', hp, -⟩ := generateWithEvidence_ok h
  rw [hd] at hd'
  cases hd'
  exact hcs (hp.mem_iff.2 hc)

/-- **Generation from a result file never rests on a `proven` claim**: every claim passed is a
derived one. -/
theorem generateWithEvidence_not_proven {g : Offer.Generated m need conv}
    (h : generateWithEvidence input refs file = .ok g) :
    ∀ c ∈ input.claims, c.status ≠ .proven := by
  obtain ⟨d, hd, hp, -⟩ := generateWithEvidence_ok h
  exact fun c hc => derive_not_proven hd c (hp.mem_iff.1 hc)

/-- The result as text, for the command: the label and the digest of the code, or the refusal. -/
def report (input : GenerationInput m need conv) (references : References) (file : String) :
    Except String String :=
  match generateWithEvidence input references file with
  | .ok g => .ok s!"generated {g.chosen.offer.label}: {Offer.textRef g.code.print}"
  | .error r => .error r.text

/-! ## The command: the axiom verdict on the constant generated from -/

open Lean Elab Command Term Meta

/-- `#generate_with_evidence c refs text`: refuse (an error) when the constant `c` or
`generateWithEvidence` depends on an axiom outside the standard ones
(`OfferGate.outsideStandard`); otherwise evaluate `report c refs text`, the generation of that
same constant from the result file `text` and the reviewed reference digests `refs`, and log
the result, an error when it refuses. -/
syntax (name := generateWithEvidenceCmd)
  "#generate_with_evidence " ident ppSpace term:max ppSpace term:max : command

@[command_elab generateWithEvidenceCmd]
unsafe def elabGenerateWithEvidence : CommandElab
  | `(#generate_with_evidence $id $refs $file) => do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    for c in [name, ``generateWithEvidence] do
      let axs ← collectAxioms c
      match OfferGate.outsideStandard axs with
      | [] => pure ()
      | out =>
        logErrorAt id m!"refuse {c}: depends on {out}"
        return
    let stx ← `(Evidence.report $(mkCIdentFrom id name) $refs $file)
    let ty := mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String)
      (mkConst ``String)
    let r ← liftTermElabM do
      let e ← elabTermEnsuringType stx ty
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar then throwError "the generation term has metavariables"
      evalExpr (Except String String) ty e
    match r with
    | .ok msg => logInfo m!"accept {name}: {msg}"
    | .error why => logErrorAt id m!"refuse {name}: {why}"
  | _ => throwUnsupportedSyntax

end Evidence
