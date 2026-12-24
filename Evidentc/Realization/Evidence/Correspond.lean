import Evidentc.Realization.Evidence.Result

/-!
# Evidence, stage 4: does a result correspond to this code, this site, this range?

A `Result` that parsed (stage 3) is compared with what is **recomputed here from the
generation input**, never taken from the caller. `Keys input` names one run: an offer of the
input, one of its own entries, the code that offer prints under the input's name (`Offer.code?`),
and one execution environment. From it are computed:

* the subject: the site and the SHA-256 of exactly the printed text (`Keys.subjectRef`, through
  `Offer.subjectRef`), so another text, another site or another language does not match;
* the entry's claim id (`Keys.claim`) and the environment;
* the range: `Lowering.range` of the input's intervals on the lowered parameters (`Keys.range`),
  written as text by `rangeText`; a narrower, wider, empty or unnamed range does not match;
* the reference: one reviewed for the entry's claim (`reviewedFor`), and not the generated code;
* the negative control: the broken copy was found (`control_differ > 0`), at no more inputs
  than ran (`control_differ ≤ samples`; more is a count mismatch);
* the counts: `0 < planned`, `samples ≤ planned ≤ rangeSize`, where `rangeSize` is the product
  of the widths of the lowered range; `exhaustive` only when the samples and the distinct
  inputs are both `rangeSize`; under `sampled`, a stated `distinct` at most the samples.

`Correspond.check` reports **every** `Mismatch`, not only the first. Proved:

* `check_ok`: what an accepted result satisfies, field by field, and `check_ok_iff`: that
  those conditions are the whole check, so a result that satisfies them is accepted;
* `check_counts`: the counts of an accepted result;
* `check_digest`: its subject is the digest of the printed text at the offer's site;
* `check_exhaustive_size`: an accepted `exhaustive` result ran `rangeSize` of the range
  computed from the lowering, with that many distinct inputs, as a theorem about `check`;
* `check_stale`: one result corresponds to two runs only if they agree on the subject digest,
  the entry, the environment, the range and the reviewed reference. A result therefore goes
  stale when the code, the offer's site or lowering, the environment, or the reviewed
  references change.

These are the module's public guarantees, each stated over public names only. `Mismatch.text`
is rendering only, stated by no theorem.

**The environment is the execution environment.** The `environment` of a result names the
execution environment the result was observed in. The environments the text was generated,
built and verified in are neither recorded nor compared, and the library never infers what an
execution environment can do from the environment the library itself runs in. Matching is
exact, as text: two environments that differ (a CPU and a GPU, software Vulkan and a physical
GPU, two drivers) stay apart only if their strings differ, and the runner, not this library,
must make them differ.

**Not decided here, and not checked.** A minimum number of samples: `planned = 1, samples = 1`
is accepted (the library sets no minimum; the evaluation of a requirement compares the count
with its re-run). That the counts were counted: a runner that writes them small is not caught.
`rangeSize` is a product of widths, not proved to be the number of points of the range.
-/

namespace Evidentc.Realization.Evidence

open Evidentc Evident.Computation Evident.Verification

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-! ## The range -/

/-- The range as the runner is given it, and as it states it back: `name=lo..hi`, joined by
commas. -/
def rangeText (d : Assurance.Domain) : String :=
  ",".intercalate (d.constraints.map fun (n, i) => s!"{n}={i.lo}..{i.hi}")

/-- The number of inputs of a range: the product of the widths of its intervals. Meant for a
well-formed range that constrains every parameter, which the derivation checks. -/
def rangeSize (d : Assurance.Domain) : Nat :=
  d.constraints.foldl (fun n p => n * (p.2.hi - p.2.lo + 1).toNat) 1

/-! ## The references -/

/-- The reviewed references: for a claim id, the digests of the references reviewed for that
claim. -/
abbrev References := List (String × List String)

/-- The digests reviewed for the claim `id`, from every entry listed for it. -/
def reviewedFor (refs : References) (id : String) : List String :=
  (refs.filter (·.1 == id)).flatMap (·.2)

/-! ## The keys of a run -/

/-- **What one run is about**, built from the input: an offer of the input, one of its own
entries, the code the offer prints under the input's name, and an execution environment. -/
structure Keys (input : GenerationInput m need conv) where
  offer : Offer m need conv
  listed : offer ∈ input.offers
  member : offer.Member
  code : Code
  printed : offer.code? input.name = .ok code
  environment : String

variable {input : GenerationInput m need conv}

/-- The range asked: the input's intervals on the lowered parameters. -/
def Keys.range (k : Keys input) : Assurance.Domain :=
  k.offer.lowering.range input.range.bounds.intervals

/-- The requirements a run speaks to: `Offer.asks` of the entry, the code link then the entry's
claim. -/
def Keys.asks (k : Keys input) : List Assurance.Requirement :=
  k.offer.asks k.member input.request input.range.bounds k.code

/-- The claim id of the entry. -/
def Keys.claim (k : Keys input) : String := k.member.1.claim

/-- The subject by reference: the site and the digest of exactly the printed text. -/
def Keys.subjectRef (k : Keys input) : String :=
  Offer.subjectRef (subject k.offer.site k.code.print)

/-- The identity of a run: the offer's `CandidateId`, the entry's claim id, the environment. -/
def Keys.id (k : Keys input) : CandidateId × String × String :=
  (k.offer.candidateId, k.claim, k.environment)

/-! ## The check -/

/-- **Why a result does not correspond.** -/
inductive Mismatch where
  /-- Another text, site or language: the subject digest differs. -/
  | otherSubject
  /-- Another entry: the claim id differs. -/
  | otherEntry
  /-- Another execution environment. -/
  | otherEnvironment
  /-- Another range: narrower, wider, or not naming the parameters. -/
  | otherRange
  /-- The reference is not one reviewed for the entry's claim. -/
  | referenceNotReviewed
  /-- The reference is the generated code itself. -/
  | referenceIsCode
  /-- The broken copy was not found. -/
  | controlNotFound
  /-- The broken copy differed at more inputs than ran. -/
  | controlAboveSamples
  /-- No inputs were planned. -/
  | noInputs
  /-- More samples than planned. -/
  | samplesAbovePlanned
  /-- More planned than the range has. -/
  | plannedAboveRange
  /-- `exhaustive`, but the samples or the distinct inputs are not the size of the range. -/
  | exhaustiveNotAll
  /-- `sampled`, with more distinct inputs than samples. -/
  | distinctAboveSamples
  deriving DecidableEq, Repr

/-- A mismatch as text. -/
def Mismatch.text : Mismatch → String
  | .otherSubject => "another text or site"
  | .otherEntry => "another entry"
  | .otherEnvironment => "another environment"
  | .otherRange => "another range"
  | .referenceNotReviewed => "a reference not reviewed for the claim"
  | .referenceIsCode => "the reference is the generated code"
  | .controlNotFound => "the broken copy was not found"
  | .controlAboveSamples => "the broken copy differed at more inputs than ran"
  | .noInputs => "no inputs"
  | .samplesAbovePlanned => "more samples than planned"
  | .plannedAboveRange => "more planned than the range has"
  | .exhaustiveNotAll => "exhaustive, but not every input of the range"
  | .distinctAboveSamples => "more distinct inputs than samples"

namespace Correspond

/-- `[]` when `b` holds, else the mismatch `x`. -/
private def want (b : Bool) (x : Mismatch) : List Mismatch := if b then [] else [x]

private theorem want_eq_nil {b : Bool} {x : Mismatch} : want b x = [] ↔ b = true := by
  cases b <;> simp [want]

/-- Whether the coverage stated agrees with the counts and the size of the range. -/
def coverageOk (c : Result.Coverage) (samples size : Nat) : Bool :=
  match c with
  | .exhaustive d => samples == size && d == size
  | .sampled (some d) => d ≤ samples
  | .sampled none => true

/-- The mismatch of a coverage that does not agree. -/
private def coverageMismatch : Result.Coverage → Mismatch
  | .exhaustive _ => .exhaustiveNotAll
  | .sampled _ => .distinctAboveSamples

/-- **Every mismatch of the result `r` against the run `k`**, in a fixed order. -/
private def mismatches (k : Keys input) (refs : References) (r : Result) : List Mismatch :=
  want (r.subject == k.subjectRef) .otherSubject ++
  want (r.entry == k.claim) .otherEntry ++
  want (r.environment == k.environment) .otherEnvironment ++
  want (r.range == rangeText k.range) .otherRange ++
  want ((reviewedFor refs k.claim).contains r.reference) .referenceNotReviewed ++
  want (Offer.textRef k.code.print != "sha256:" ++ r.reference) .referenceIsCode ++
  want (0 < r.controlDiffer) .controlNotFound ++
  want (r.controlDiffer ≤ r.samples) .controlAboveSamples ++
  want (0 < r.planned) .noInputs ++
  want (r.samples ≤ r.planned) .samplesAbovePlanned ++
  want (r.planned ≤ rangeSize k.range) .plannedAboveRange ++
  want (coverageOk r.coverage r.samples (rangeSize k.range)) (coverageMismatch r.coverage)

/-- **A result that corresponds**: the result, and the size of the range it was checked
against. -/
structure Checked where
  result : Result
  size : Nat
  deriving DecidableEq, Repr

/-- **Check that the result `r` corresponds to the run `k`**: every mismatch, or what it ran. -/
def check (k : Keys input) (refs : References) (r : Result) : Except (List Mismatch) Checked :=
  if (mismatches k refs r).isEmpty then .ok { result := r, size := rangeSize k.range }
  else .error (mismatches k refs r)

variable {k : Keys input} {refs : References} {r : Result} {c : Checked}

private theorem mismatches_nil (h : check k refs r = .ok c) : mismatches k refs r = [] := by
  unfold check at h
  cases hm : (mismatches k refs r).isEmpty with
  | true => exact List.isEmpty_iff.1 hm
  | false => simp [hm] at h

/-- **What an accepted result satisfies**, field by field. -/
theorem check_ok (h : check k refs r = .ok c) :
    r.subject = k.subjectRef ∧ r.entry = k.claim ∧ r.environment = k.environment ∧
      r.range = rangeText k.range ∧ r.reference ∈ reviewedFor refs k.claim ∧
      Offer.textRef k.code.print ≠ "sha256:" ++ r.reference ∧ 0 < r.controlDiffer ∧
      r.controlDiffer ≤ r.samples ∧
      0 < r.planned ∧ r.samples ≤ r.planned ∧ r.planned ≤ rangeSize k.range ∧
      coverageOk r.coverage r.samples (rangeSize k.range) = true ∧
      c.result = r ∧ c.size = rangeSize k.range := by
  have hm := mismatches_nil h
  unfold check at h
  simp only [hm, List.isEmpty_nil, ite_true] at h
  cases h
  simp only [mismatches, List.append_eq_nil_iff, want_eq_nil, beq_iff_eq, bne_iff_ne, ne_eq,
    List.contains_iff_mem, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h7'⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hm
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h7', h8, h9, h10, h11, rfl, rfl⟩

/-- **Exactly what an accepted result satisfies**: `check_ok` and its converse, so the
conditions of `check_ok` are the whole of the check. -/
theorem check_ok_iff :
    check k refs r = .ok c ↔
      r.subject = k.subjectRef ∧ r.entry = k.claim ∧ r.environment = k.environment ∧
      r.range = rangeText k.range ∧ r.reference ∈ reviewedFor refs k.claim ∧
      Offer.textRef k.code.print ≠ "sha256:" ++ r.reference ∧ 0 < r.controlDiffer ∧
      r.controlDiffer ≤ r.samples ∧
      0 < r.planned ∧ r.samples ≤ r.planned ∧ r.planned ≤ rangeSize k.range ∧
      coverageOk r.coverage r.samples (rangeSize k.range) = true ∧
      c.result = r ∧ c.size = rangeSize k.range := by
  refine ⟨check_ok, fun ⟨h1, h2, h3, h4, h5, h6, h7, h7', h8, h9, h10, h11, hres, hsize⟩ => ?_⟩
  have hm : mismatches k refs r = [] := by
    simp only [mismatches, List.append_eq_nil_iff, want_eq_nil, beq_iff_eq, bne_iff_ne, ne_eq,
      List.contains_iff_mem, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h7'⟩, h8⟩, h9⟩, h10⟩, h11⟩
  cases c
  simp only at hres hsize
  subst hres hsize
  simp [check, hm]

/-- **The digest is the printed text's**: an accepted result is about exactly the text the
offer prints at its site. -/
theorem check_digest (h : check k refs r = .ok c) :
    r.subject = Offer.subjectRef (subject k.offer.site k.code.print) :=
  (check_ok h).1

/-- **An exhaustive result ran the whole range computed from the lowering**: its samples, its
distinct inputs and its planned inputs are each `rangeSize` of `Lowering.range` of the input's
intervals, and so is the size it reports, of a result that holds that coverage. -/
theorem check_exhaustive_size {d : Nat} (h : check k refs r = .ok c)
    (he : r.coverage = .exhaustive d) :
    r.samples = rangeSize (k.offer.lowering.range input.range.bounds.intervals) ∧
      d = rangeSize (k.offer.lowering.range input.range.bounds.intervals) ∧
      r.planned = rangeSize (k.offer.lowering.range input.range.bounds.intervals) ∧
      c.size = rangeSize (k.offer.lowering.range input.range.bounds.intervals) ∧
      c.result.coverage = .exhaustive d := by
  have e : k.range = k.offer.lowering.range input.range.bounds.intervals := rfl
  rw [← e]
  obtain ⟨-, -, -, -, -, -, -, -, -, hsp, hps, hcov, hres, hsize⟩ := check_ok h
  rw [he] at hcov
  simp only [coverageOk, Bool.and_eq_true, beq_iff_eq] at hcov
  exact ⟨hcov.1, hcov.2, by omega, hsize, hres ▸ he⟩

/-- **The counts of an accepted result**: something planned, no more samples than planned, no
more planned than the range has, and the broken copy found at no more inputs than ran. -/
theorem check_counts (h : check k refs r = .ok c) :
    0 < r.planned ∧ r.samples ≤ r.planned ∧ r.planned ≤ rangeSize k.range ∧
      0 < r.controlDiffer ∧ r.controlDiffer ≤ r.samples := by
  obtain ⟨-, -, -, -, -, -, h7, h7', h8, h9, h10, -⟩ := check_ok h
  exact ⟨h8, h9, h10, h7, h7'⟩

/-- **A result goes stale**: one result accepted for two runs, under two sets of reviewed
references, has one subject digest, one entry, one environment and one range text for both, and
its reference is reviewed in both. So a change of the printed code, of the site, of the entry,
of the environment, of the lowered range, or a reference no longer reviewed, refuses it. -/
theorem check_stale {input' : GenerationInput m need conv} {k' : Keys input'}
    {refs' : References} {c' : Checked} (h : check k refs r = .ok c)
    (h' : check k' refs' r = .ok c') :
    k.subjectRef = k'.subjectRef ∧ k.claim = k'.claim ∧ k.environment = k'.environment ∧
      rangeText k.range = rangeText k'.range ∧ r.reference ∈ reviewedFor refs' k'.claim := by
  obtain ⟨a1, a2, a3, a4, -⟩ := check_ok h
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := check_ok h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2, a3.symm.trans b3, a4.symm.trans b4, b5⟩

end Correspond

end Evidentc.Realization.Evidence
