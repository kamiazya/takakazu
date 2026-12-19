-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evidentc.Realization.Select
import Evidentc.Realization.Plan

/-!
# The research adapter: evidence kept apart from the realization method

A realization method is the generated function `f : Rust.U32FnDef` of one candidate. Its
evidence is a value of `Basis f`, a separate type indexed by `f`:

* `proof lo hi h`: a kernel proof `h : Spec m f lo hi` about the function's syntax tree;
* `proofAssuming lo hi as h`: a proof of the same statement from the propositions of the
  registered assumptions `as` (`Assumed`, an enumeration that pairs each name with one
  proposition);
* `exhaustive r`: a measurement record over every input of a range, its count checked against
  the size of the range when the record is built;
* `sampled r`: a measurement record of some points, its count checked against its points, and
  strictly below the size of the range, when the record is built.

**The level is derived, never stated.** No constructor takes a status. `Basis.status` gives
`proven` to the two kinds of proof and `tested` to the two kinds of measurement
(`claims_status`, `measured_tested`). The assumptions that a claim carries are the names of the
registered assumptions of a `proofAssuming`, and nothing else (`Basis.assumptions`).

**Binding to the code.** Every claim built from a basis of `f` is about the subject computed
from the printed text of `f`, `subject .rust f.print`, as `Plan.claimRequirement` computes it
(`claims_subject`), and over a range on the parameter names of `f`. A proof is bound to `f` by
its type. A measurement record is plain data from a run and states the subject of the code
that was run; it gives a claim for `f` only when that subject is the one computed from `f`
(`exhaustive_foreign`, `sampled_foreign`).

**A sample is not a claim over an interval.** A sampled record gives one claim for each point,
over the one-point range of that point; only an exhaustive record gives a claim over its range.

This file declares nothing in `Evident.Computation` or `Evidentc.Realization`; it reads
`selectWith`, `Selection.Candidate`, `subject` and the assurance model as they are.
-/

namespace EvidenceBasis

open Evidentc Evidentc.Realization Evident.Computation Evident.Verification

/-! ## Registered assumptions -/

/-- The registered assumptions: an enumeration. Each one has one name and one proposition. -/
inductive Assumed where
  /-- Meant as "every input passed to the function is below `65536`", but `Holds` below states
  that every 32-bit word is below `65536`, which is false: a proof under it is vacuous. Kept as
  recorded; see the README's limits. -/
  | inputsBelow65536
  /-- `wrapping_mul` on `u32` is multiplication modulo `2 ^ 32`. -/
  | wrappingMulIsMod
  deriving DecidableEq, Repr

/-- The name under which a registered assumption is carried by a claim. -/
def Assumed.name : Assumed → String
  | .inputsBelow65536 => "inputs_below_65536"
  | .wrappingMulIsMod => "rust_wrapping_mul_is_mod_2_32"

/-- The proposition of a registered assumption. -/
def Assumed.Holds : Assumed → Prop
  | .inputsBelow65536 => ∀ x : BitVec 32, x.toNat < 65536
  | .wrappingMulIsMod => ∀ a b : BitVec 32, (a * b).toNat = a.toNat * b.toNat % 2 ^ 32

/-- **The registry names each proposition once**: two registered assumptions with one name
are the same assumption. -/
theorem Assumed.name_injective : ∀ a b : Assumed, a.name = b.name → a = b := by
  intro a b
  cases a <;> cases b <;> decide

/-- The assumption `inputs_below_65536` is false: a word can be larger. -/
theorem Assumed.not_inputsBelow65536 : ¬ Assumed.inputsBelow65536.Holds :=
  fun h => absurd (h 65536#32) (by decide)

/-! ## What a proof is about -/

/-- The statement of a proof about the generated function `f`: on every word from `lo` to
`hi`, `f` returns a word whose number is the model's value. It is about the function's syntax
tree (`Rust.U32FnDef.eval`), not about what `rustc` makes of its text. -/
def Spec (m : Nat → Nat) (f : Rust.U32FnDef) (lo hi : Nat) : Prop :=
  ∀ x : BitVec 32, lo ≤ x.toNat → x.toNat ≤ hi → ∃ w, f.eval [x] = some w ∧ w.toNat = m x.toNat

/-! ## Measurement records -/

/-- A record of a run on every input from `lo` to `hi`. The count is checked when the record is
built: it is the number of inputs of the range. -/
structure Exhaustive where
  /-- The subject of the code that was run, as the run states it. -/
  subject : String
  lo : Nat
  hi : Nat
  count : Nat
  ordered : lo ≤ hi := by decide
  count_eq : count = hi + 1 - lo := by decide

/-- A record of a run on some points of the range from `lo` to `hi`. The count is checked when
the record is built: it is the number of points, the points are in the range, and the count is
below the number of inputs of the range, so a sample never stands for the whole range. -/
structure Sampled where
  /-- The subject of the code that was run, as the run states it. -/
  subject : String
  lo : Nat
  hi : Nat
  points : List Nat
  count : Nat
  count_eq : count = points.length := by decide
  inside : points.all (fun p => decide (lo ≤ p) && decide (p ≤ hi)) = true := by decide
  proper : count < hi + 1 - lo := by decide

/-! ## Bases -/

/-- The evidence for the generated function `f`. -/
inductive Basis (m : Nat → Nat) (f : Rust.U32FnDef) where
  | proof (lo hi : Nat) (h : Spec m f lo hi)
  | proofAssuming (lo hi : Nat) (as : List Assumed) (h : (∀ a ∈ as, a.Holds) → Spec m f lo hi)
  | exhaustive (r : Exhaustive)
  | sampled (r : Sampled)

variable {m : Nat → Nat} {f : Rust.U32FnDef}

/-- The subject of a claim about `f`: its site and its printed text, as `Plan.claimRequirement`
computes it. -/
def own (f : Rust.U32FnDef) : String := subject .rust f.print

/-- The range from `lo` to `hi` on the parameter names of `f`. -/
def range (f : Rust.U32FnDef) (lo hi : Nat) : Assurance.Domain :=
  ⟨f.params.zip [⟨lo, hi⟩]⟩

/-- **The level, derived from the kind.** -/
def Basis.status : Basis m f → Assurance.Status
  | .proof .. => .proven
  | .proofAssuming .. => .proven
  | .exhaustive _ => .tested
  | .sampled _ => .tested

/-- The basis is a measurement. -/
def Basis.measured : Basis m f → Bool
  | .exhaustive _ => true
  | .sampled _ => true
  | _ => false

/-- The names of the registered assumptions that the basis rests on. -/
def Basis.assumptions : Basis m f → List String
  | .proofAssuming _ _ as _ => as.map Assumed.name
  | _ => []

/-- How the evidence was obtained, for the record. -/
def Basis.describe : Basis m f → String
  | .proof .. => "kernel proof"
  | .proofAssuming .. => "kernel proof under registered assumptions"
  | .exhaustive r => s!"exhaustive run, {r.count} inputs"
  | .sampled r => s!"sampled run, {r.count} points"

/-- The ranges that the basis gives a claim over: that of a proof; that of an exhaustive
record, and each point of a sampled one, when the record's subject is that of `f`. -/
def Basis.ranges : Basis m f → List (Nat × Nat)
  | .proof lo hi _ => [(lo, hi)]
  | .proofAssuming lo hi _ _ => [(lo, hi)]
  | .exhaustive r => if r.subject = own f then [(r.lo, r.hi)] else []
  | .sampled r => if r.subject = own f then r.points.map fun p => (p, p) else []

/-- The claims with the id `id` that the basis gives for `f`: one for each of its ranges, with
the derived level, the registered assumptions and the subject computed from `f`. -/
def Basis.claims (id : String) (b : Basis m f) : List Assurance.Claim :=
  b.ranges.map fun lr =>
    { id, status := b.status, evidence := b.describe, scope := "", premises := [],
      assumptions := b.assumptions, subject := some (own f), domain := some (range f lr.1 lr.2) }

/-! ## Methods and candidates -/

/-- A realization method: the name of the candidate, its generated function and its values. It
holds no evidence. -/
structure Method where
  name : String
  code : Rust.U32FnDef
  values : List (Quality.Metric × Nat)

/-- The candidate of `selectWith` for the method `me` with the bases `bs` for its own code: its
subject is computed from the code, and its claims are those of the bases. -/
def Method.candidate (me : Method) (id : String) (bs : List (Basis m me.code)) :
    Selection.Candidate :=
  { name := me.name, subject := own me.code, values := me.values,
    claims := bs.flatMap (·.claims id) }

/-! ## Theorems -/

theorem mem_claims {id : String} {b : Basis m f} {c : Assurance.Claim} (h : c ∈ b.claims id) :
    c.id = id ∧ c.status = b.status ∧ c.assumptions = b.assumptions ∧ c.subject = some (own f) := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every claim of a basis has the level derived from its kind. -/
theorem claims_status {id : String} {b : Basis m f} {c : Assurance.Claim}
    (h : c ∈ b.claims id) : c.status = b.status :=
  (mem_claims h).2.1

/-- **A measurement never becomes a proof**: every claim of a measurement record is `tested`. -/
theorem measured_tested {id : String} {b : Basis m f} (hb : b.measured = true)
    {c : Assurance.Claim} (h : c ∈ b.claims id) : c.status = .tested := by
  rw [claims_status h]
  cases b <;> first | rfl | cases hb

/-- A claim of a proof is `proven`. -/
theorem proof_proven {id : String} {b : Basis m f} (hb : b.measured = false)
    {c : Assurance.Claim} (h : c ∈ b.claims id) : c.status = .proven := by
  rw [claims_status h]
  cases b <;> first | rfl | cases hb

/-- Every claim built for `f` is about the subject computed from the text of `f`. -/
theorem claims_subject {id : String} {b : Basis m f} {c : Assurance.Claim}
    (h : c ∈ b.claims id) : c.subject = some (own f) :=
  (mem_claims h).2.2.2

/-- An exhaustive record about another subject gives no claim for `f`. -/
theorem exhaustive_foreign {id : String} {r : Exhaustive} (h : r.subject ≠ own f) :
    (Basis.exhaustive (m := m) (f := f) r).claims id = [] := by
  simp [Basis.claims, Basis.ranges, h]

/-- A sampled record about another subject gives no claim for `f`. -/
theorem sampled_foreign {id : String} {r : Sampled} (h : r.subject ≠ own f) :
    (Basis.sampled (m := m) (f := f) r).claims id = [] := by
  simp [Basis.claims, Basis.ranges, h]

/-- The claims of a proof under registered assumptions carry their names, so they are not
claims that carry nothing. -/
theorem proofAssuming_carried {id : String} {lo hi : Nat} {as : List Assumed}
    {h : (∀ a ∈ as, a.Holds) → Spec m f lo hi} (hne : as ≠ [])
    {c : Assurance.Claim} (hc : c ∈ (Basis.proofAssuming lo hi as h).claims id) :
    c.carried ≠ [] := by
  obtain ⟨_, _, ha, _⟩ := mem_claims hc
  intro hnil
  have := (Assurance.Claim.carried_eq_nil_iff.1 hnil).2
  rw [ha] at this
  cases as with
  | nil => exact hne rfl
  | cons _ _ => simp [Basis.assumptions] at this

/-- A proof under no assumption is a proof. -/
theorem Basis.proofAssuming_nil {lo hi : Nat} (h : (∀ a ∈ ([] : List Assumed), a.Holds) →
    Spec m f lo hi) : Spec m f lo hi :=
  h (fun _ h => nomatch h)

/-- Every claim of a candidate is about the candidate's own subject. -/
theorem candidate_claims_subject {me : Method} {id : String} {bs : List (Basis m me.code)}
    {c : Assurance.Claim} (h : c ∈ (me.candidate id bs).claims) :
    c.subject = some (me.candidate id bs).subject := by
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.1 h
  exact claims_subject hb

/-- The status of a claim of a candidate is that of the basis it came from. -/
theorem candidate_claims_status {me : Method} {id : String} {bs : List (Basis m me.code)}
    {c : Assurance.Claim} (h : c ∈ (me.candidate id bs).claims) :
    ∃ b ∈ bs, c.status = b.status ∧ c.assumptions = b.assumptions := by
  obtain ⟨b, hbs, hb⟩ := List.mem_flatMap.1 h
  exact ⟨b, hbs, claims_status hb, (mem_claims hb).2.2.1⟩

/-! ### Against the assurance model and `selectWith` -/

/-- A requirement for `proven` is not satisfied by claims that are all `tested`. -/
theorem not_satisfied_of_tested {cs : List Assurance.Claim} {r : Assurance.Requirement}
    (hr : r.required = .proven) (hcs : ∀ c ∈ cs, c.status = .tested) : ¬ r.Satisfied cs := by
  intro ⟨⟨c, hc, _, hgood, _⟩, _⟩
  have := hgood.1
  rw [hr, hcs c hc] at this
  exact absurd this (by decide)

/-- No requirement is satisfied by claims that all carry something: the plain check allows no
assumption. -/
theorem not_satisfied_of_carried {cs : List Assurance.Claim} {r : Assurance.Requirement}
    (hcs : ∀ c ∈ cs, c.carried ≠ []) : ¬ r.Satisfied cs :=
  fun ⟨⟨c, hc, _, hgood, _⟩, _⟩ => hcs c hc hgood.2

/-- A candidate whose claims do not satisfy some requirement of the profile, as it is asked of
the candidate, is never chosen nor the name a tie rule chose. -/
theorem not_chosen_of_unsatisfied {p : Assurance.Profile} {q : Quality.Requirement}
    {ks : List Selection.Candidate} {k : Selection.Candidate} (hk : k ∈ ks)
    {r : Assurance.Requirement} (hr : r ∈ p)
    (hns : ¬ (Selection.retarget k.subject r).Satisfied k.claims) :
    (∀ d, (selectWith p q ks).decision ≠ .chosen k.name d) ∧
      ∀ names, (selectWith p q ks).decision ≠ .tieBroken k.name names := by
  refine selectWith_excluded_not_chosen hk (Candidate.excluded_of_unmet fun hmet => ?_)
  exact hns (Assurance.check_met_iff.1 hmet _ (List.mem_map.2 ⟨r, hr, rfl⟩))

/-- **Property 1, for the selection.** A candidate whose bases are all measurements is never
chosen under a profile with a requirement for `proven`, whatever the other candidates. -/
theorem measured_not_chosen {p : Assurance.Profile} {q : Quality.Requirement}
    {ks : List Selection.Candidate} {me : Method} {id : String} {bs : List (Basis m me.code)}
    (hk : me.candidate id bs ∈ ks) (hbs : ∀ b ∈ bs, b.measured = true)
    {r : Assurance.Requirement} (hr : r ∈ p) (hp : r.required = .proven) :
    (∀ d, (selectWith p q ks).decision ≠ .chosen me.name d) ∧
      ∀ names, (selectWith p q ks).decision ≠ .tieBroken me.name names := by
  refine not_chosen_of_unsatisfied hk hr (not_satisfied_of_tested ?_ fun c hc => ?_)
  · rw [(Selection.retarget_same _ r).2.1]
    exact hp
  · obtain ⟨b, hbs', hb⟩ := List.mem_flatMap.1 hc
    exact measured_tested (hbs b hbs') hb

/-- **Properties 2 and 3, for the selection.** A candidate whose bases are all proofs under
registered assumptions, each resting on at least one, is never chosen under a profile that has
a requirement, whatever it asks and whatever the other candidates. -/
theorem assuming_not_chosen {p : Assurance.Profile} {q : Quality.Requirement}
    {ks : List Selection.Candidate} {me : Method} {id : String} {bs : List (Basis m me.code)}
    (hk : me.candidate id bs ∈ ks)
    (hbs : ∀ b ∈ bs, ∃ lo hi as h, as ≠ [] ∧ b = .proofAssuming lo hi as h)
    {r : Assurance.Requirement} (hr : r ∈ p) :
    (∀ d, (selectWith p q ks).decision ≠ .chosen me.name d) ∧
      ∀ names, (selectWith p q ks).decision ≠ .tieBroken me.name names := by
  refine not_chosen_of_unsatisfied hk hr (not_satisfied_of_carried fun c hc => ?_)
  obtain ⟨b, hbs', hb⟩ := List.mem_flatMap.1 hc
  obtain ⟨lo, hi, as, h, hne, rfl⟩ := hbs b hbs'
  exact proofAssuming_carried hne hb

/-! ### Allowed assumptions, by the registry -/

/-- A requirement with the registered assumptions `as` allowed, by their registered names. -/
def allowing (as : List Assumed) (r : Assurance.Requirement) : Assurance.AllowingRequirement :=
  { r with allowed := as.map Assumed.name }

/-- A name allowed through the registry is the name of exactly one registered assumption. -/
theorem allowing_names {as : List Assumed} {r : Assurance.Requirement} {s : String}
    (h : s ∈ (allowing as r).allowed) :
    ∃ a ∈ as, a.name = s ∧ ∀ b : Assumed, b.name = s → b = a := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  exact ⟨a, ha, rfl, fun b hb => Assumed.name_injective b a hb⟩

end EvidenceBasis
