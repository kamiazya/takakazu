import EvidenceContracts.Core
import RealizationEvidence.Properties

/-!
# The claim identification schemes

* **A**: the ask names a free id; the evidence keeps the ids it was issued with; adoption is the
  product's `adopts` and nothing else.
* **B**: every id is derived from the contract's key by a function `idf`; adoption is `adopts`.
  Four functions: `cidPrev` (`contractId` of `research/realization-evidence/`), `cidFull`
  (every key field, length-prefixed), `cidFullP` (subject, error definition, accuracy, names)
  and `cidNaive` (every key field joined by `/`).
* **C**: `Admit` (`Core.lean`), with free ids.
* **D**: `Admit` over evidence whose ids are `cidR` of the key (subject, error definition,
  names): the product's reading key. `hit` is the fast path, and `AdmitD` equals admission
  through it (`admitD_hit_iff`).
-/

namespace EvidenceContracts

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence

variable {α : Type} {m : α → Nat} {I : Interface α}

/-! ## Serialisations -/

/-- A length-prefixed field. -/
def enc (s : String) : String := toString s.length ++ ":" ++ s

def encList (l : List String) : String := enc (String.join (l.map enc))

def refTag : Reference → String
  | .trueValue => "t"
  | .roundedReference => "r"
  | .otherImplementation s => "o" ++ enc s

def ulpTag : UlpUnit → String
  | .ofTrueValue => "t"
  | .ofResult => "r"
  | .ofSpecification n => "s" ++ enc n

def distTag : DistanceKind → String
  | .absolute => "a"
  | .steps => "s"
  | .ulp u => "u" ++ enc (ulpTag u)
  | .bitwise => "b"
  | .bitwiseUpToNaN => "n"

def specTag : Specials → String
  | .finiteOnly => "f"
  | .keyLine => "k"

def encTag : Encoding → String
  | .unsignedBits => "u"
  | .orderKey => "k"

def edTag (d : ErrorDef) : String :=
  enc (refTag d.reference) ++ enc (distTag d.distance) ++ enc (specTag d.specials) ++
    enc (encTag d.inputEncoding)

def ivTag (i : Assurance.Interval) : String := enc (toString i.lo) ++ enc (toString i.hi)

/-- D's id: the fields the product does not compare itself, without the accuracy. -/
def cidR (k : Key) : String := "R" ++ enc k.subject ++ enc (edTag k.errorDef) ++ encList k.params

/-- B-full′'s id: D's with the accuracy. -/
def cidFullP (k : Key) : String :=
  "P" ++ enc k.subject ++ enc (edTag k.errorDef) ++ enc (accuracyTag k.accuracy) ++
    encList k.params

/-- B-full's id: every key field. -/
def cidFull (k : Key) : String :=
  "F" ++ enc k.subject ++ enc k.convName ++ enc (edTag k.errorDef) ++
    enc (accuracyTag k.accuracy) ++ encList k.params ++
    enc (String.join (k.range.map ivTag)) ++ encList k.env

/-- B-full with fields joined by `/`, unprefixed. -/
def cidNaive (k : Key) : String :=
  "/".intercalate [k.subject, k.convName, edTag k.errorDef, accuracyTag k.accuracy,
    "/".intercalate k.params, String.join (k.range.map ivTag), ",".intercalate k.env]

/-- B-prev: `contractId` of `research/realization-evidence/`. -/
def cidPrev (k : Key) : String := contractId "scale" k.accuracy "word"

/-! ## A and B -/

def askA (id : String) (r : EContract m I) (lv : Level) : Ask :=
  { claim := id, subject := r.handle.subject, range := rangeOf r.params r.range, level := lv,
    allowed := r.env }

/-- Scheme A. -/
def admitA (id : String) (evs : List (Evid m I)) (r : EContract m I) (lv : Level) : Bool :=
  adopts (claimsOf evs) [askA id r lv]

/-- Scheme B for the id function `idf`. -/
def admitB (idf : Key → String) (evs : List (Evid m I)) (r : EContract m I) (lv : Level) :
    Bool :=
  adopts (evs.map fun e => { e.claim with id := idf e.contract.key }) [askA (idf r.key) r lv]

/-! ## D -/

/-- Evidence whose id is `cidR` of its key. -/
structure EvidD (m : α → Nat) (I : Interface α) extends Evid m I where
  id_eq : claim.id = cidR contract.key

def Evid.toD (e : Evid m I) : EvidD m I := ⟨e.withId (cidR e.contract.key), rfl⟩

/-- The fast path: the evidence filed under the requirement's id. -/
def hit (evs : List (EvidD m I)) (r : EContract m I) : List (EvidD m I) :=
  evs.filter fun d => d.claim.id == cidR r.key

/-- Scheme D. -/
def AdmitD (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) : Prop :=
  Admit (evs.map (·.toEvid)) r lv

theorem hit_sub (evs : List (EvidD m I)) (r : EContract m I) : ∀ d ∈ hit evs r, d ∈ evs :=
  fun _ h => (List.mem_filter.1 h).1

/-- Serving contracts share D's id. -/
theorem cidR_of_serves {e r : EContract m I} (h : Serves e r) : cidR e.key = cidR r.key := by
  obtain ⟨hd, -, hp, -, -⟩ := servesKey_iff.1 h.key
  have hs : e.key.subject = r.key.subject := congrArg Handle.subject h.handle
  unfold cidR
  rw [hs, hd, hp]

/-- Claims the ask does not read can be added. -/
theorem admit_of_unread {evs evs' : List (Evid m I)} {r : EContract m I} {lv : Level}
    {e : Evid m I} (he : e ∈ evs') (hs : Serves e.contract r)
    (hE : eServesB evs r lv e = true) (hP : productB evs r lv e = true)
    (hread : ∀ c ∈ claimsOf evs', (qOf e r lv).Reads c → c ∈ claimsOf evs) :
    Admit evs' r lv := by
  unfold eServesB at hE
  unfold productB at hP
  have hE' : (qOf e r lv).serves (goodFor (qOf e r lv) r.env) (claimsOf evs') e.claim = true := by
    simp only [Assurance.Requirement.serves, Bool.and_eq_true, List.all_eq_true] at hE ⊢
    refine ⟨hE.1, hE.2.1, fun d hd => ?_⟩
    by_cases hr : (qOf e r lv).Reads d
    · exact hE.2.2 d (hread d hd hr)
    · have : (qOf e r lv).reads d = false := by
        cases h : (qOf e r lv).reads d
        · rfl
        · exact absurd ((Assurance.Requirement.reads_iff _ _).1 h) hr
      simp [this]
  refine ⟨e, he, hs, fun _ => hE', fun _ => ?_⟩
  have hmem : e.claim ∈ claimsOf evs' := List.mem_map.2 ⟨e, he, rfl⟩
  have hsat := adopts_one.1 hP
  unfold productB
  apply adopts_one.2
  obtain ⟨-, href, hwr⟩ := hsat
  exact ⟨⟨e.claim, hmem, (Assurance.Requirement.serves_iff (goodFor_iff _ _) _ _ _).1 hE'⟩,
    fun c hc hrc => href c (hread c hc hrc.1) hrc,
    ⟨hwr.1, fun c hc hrc => hwr.2 c (hread c hc hrc) hrc⟩⟩

/-- **D-hit.** Admission through the fast path is admission. -/
theorem admitD_hit_iff {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} :
    AdmitD (hit evs r) r lv ↔ AdmitD evs r lv := by
  constructor
  · rintro ⟨e, he, hs, hE, hP⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    have hdid : d.claim.id = cidR r.key := by
      have := (List.mem_filter.1 hd).2
      simpa using this
    refine admit_of_unread (List.mem_map.2 ⟨d, hit_sub evs r d hd, rfl⟩) hs (hE rfl) (hP rfl) ?_
    intro c hc hrc
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hc
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 he'
    have hid : d'.claim.id = cidR r.key := by
      have h1 : d'.claim.id = (qOf d.toEvid r lv).claim := hrc.1
      rw [h1]
      exact hdid
    refine List.mem_map.2 ⟨d'.toEvid, List.mem_map.2 ⟨d', ?_, rfl⟩, rfl⟩
    exact List.mem_filter.2 ⟨hd', by simpa using hid⟩
  · rintro ⟨e, he, hs, hE, hP⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    have hdh : d ∈ hit evs r := by
      refine List.mem_filter.2 ⟨hd, ?_⟩
      have : d.claim.id = cidR r.key := d.id_eq.trans (cidR_of_serves hs)
      simpa using this
    refine admit_antimono (List.mem_map.2 ⟨d, hdh, rfl⟩) ?_ hs (hE rfl) (hP rfl)
    intro c hc
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hc
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 he'
    exact List.mem_map.2 ⟨d'.toEvid, List.mem_map.2 ⟨d', hit_sub evs r d' hd', rfl⟩, rfl⟩

/-! ## An external cache: evidence filed by `cidR`, never a verdict -/

def Cache (m : α → Nat) (I : Interface α) := List (EvidD m I)

/-- The evidence a cache returns for a requirement. -/
def Cache.lookup (c : Cache m I) (r : EContract m I) : List (EvidD m I) := hit c r

/-- Admission over a lookup is admission over the whole cache. -/
theorem Cache.lookup_admit_iff {c : Cache m I} {r : EContract m I} {lv : Level} :
    AdmitD (c.lookup r) r lv ↔ AdmitD c r lv :=
  admitD_hit_iff

end EvidenceContracts
