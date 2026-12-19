import Evidentc.Claim
import Evidentc.Report
import Evidentc.Backend.Split

/-!
# What a claim is about: subjects, links between them, and requirements on a subject

A claim of a manifest says that a proposition holds. This module adds what the proposition is
about, its `Subject`:

* `exact`: the exact model (real numbers, or exact integers and words);
* `finite a`: the IR program under a binary32 interface, where `a` says which interfaces:
  `rne` (round-to-nearest-even only), `keeps-representable` (every rounding that keeps
  representable values) or `any` (every binary32 interface);
* `ast t`: the target AST of target `t` under Evidentc's semantics of that target, over every
  binary32 interface;
* `text t`: the printed text of target `t`, and what its compiler or validator accepts;
* `env t`: what the compiled code of target `t` computes in a conforming implementation.

A requirement names the subject it needs (`id@subject=status`). It is met by a claim with that
id at that subject, or by a claim with that id at another subject carried along a chain of
links of a fixed table (`links`). Each link names the bridge claims it rests on, and a carried
claim is `Evident.Verification.Assurance.derive` of the source claim and one claim for each
bridge: its status is the meet of theirs (`combineStatus`), and its assumptions are the union
of what they carry.

Theorems:

* `carry_status_le`: a carried claim is never stronger than its source;
* `carry_none_of_missing_bridge`: a link whose bridge claim is missing carries nothing;
* `derivations_eq_leaves_of_no_link`: with no link into a subject, only the claims at that
  subject are read;
* `derivations_source` and `not_satisfied_of_other_subject`: a requirement on subject `S` is met
  only through a claim with its id at a subject from which a chain of links reaches `S`, and
  with a status at least the required one;
* `not_satisfied_of_fewer_claims`, `not_satisfied_of_fewer_links`: removing claims or links
  never turns an unmet requirement into a met one.
-/

namespace ClaimLevels

open Evident.Verification.Assurance (Status choices derive combineStatus_le mem_choices_of_mem)

/-- A claim of the assurance model of evident. -/
abbrev StdClaim := Evident.Verification.Assurance.Claim

/-- Which binary32 interfaces a claim about the IR program covers. -/
inductive Arith where
  /-- `Binary32.rne` only. -/
  | rne
  /-- Every rounding that keeps representable values. -/
  | keepsRepresentable
  /-- Every binary32 interface. -/
  | any
  deriving DecidableEq, Repr

def Arith.text : Arith → String
  | .rne => "rne"
  | .keepsRepresentable => "keeps-representable"
  | .any => "any"

def Arith.all : List Arith := [.rne, .keepsRepresentable, .any]

/-- The targets of Evidentc's backends. -/
abbrev Target := Evidentc.Backend.Target

def targetText : Target → String
  | .rust => "rust"
  | .wgsl => "wgsl"

def targets : List Target := [.rust, .wgsl]

/-- What the proposition of a claim is about. There is no default: every claim has one. -/
inductive Subject where
  | exact
  | finite (a : Arith)
  | ast (t : Target)
  | text (t : Target)
  | env (t : Target)
  deriving DecidableEq, Repr

def Subject.print : Subject → String
  | .exact => "exact"
  | .finite a => "finite:" ++ a.text
  | .ast t => "ast:" ++ targetText t
  | .text t => "text:" ++ targetText t
  | .env t => "env:" ++ targetText t

def Subject.all : List Subject :=
  [.exact] ++ Arith.all.map .finite ++ targets.map .ast ++ targets.map .text ++
    targets.map .env

def Subject.parse (s : String) : Option Subject := Subject.all.find? (·.print == s)

/-- Printing then parsing gives the subject back. -/
theorem Subject.parse_print (σ : Subject) : Subject.parse σ.print = some σ := by
  cases σ with
  | exact => decide
  | finite a => cases a <;> decide
  | ast t => cases t <;> decide
  | text t => cases t <;> decide
  | env t => cases t <;> decide

/-- Parsing then printing gives the text back. -/
theorem Subject.print_parse {s : String} {σ : Subject} (h : Subject.parse s = some σ) :
    σ.print = s := by
  have := List.find?_some h
  simpa using this

/-- A claim of a manifest with its subject. -/
structure SubjectClaim extends Evidentc.Claim where
  subject : Subject

def SubjectClaim.toStd (c : SubjectClaim) : StdClaim := c.toClaim.toStd

/-! ## Links -/

/-- A link: a claim at `src` holds at `dst` too, given the bridge claims named by
`premises` (none for an instantiation). -/
structure Link where
  src : Subject
  dst : Subject
  premises : List String
  deriving DecidableEq, Repr

def loweringClaim : Target → String
  | .rust => "rust_lowering_exact"
  | .wgsl => "wgsl_lowering_exact"

def printerClaim : Target → String
  | .rust => "rust_printer_faithful"
  | .wgsl => "wgsl_printer_faithful"

def semanticsClaim : Target → String
  | .rust => "rust_semantics_faithful"
  | .wgsl => "wgsl_semantics_faithful"

/-- The fixed table of links. A property of every binary32 interface holds of every rounding
that keeps representable values, and one of those holds under `rne` (instantiation, no
bridge). A property over every interface holds of a target's AST through that target's
lowering theorem; the AST's property holds of the printed text through the printer claim, and
of the compiled code through the semantics claim. No link leaves `exact`: there is no generic
bridge from the exact model to binary32. -/
def links : List Link :=
  [⟨.finite .any, .finite .keepsRepresentable, []⟩,
   ⟨.finite .keepsRepresentable, .finite .rne, []⟩] ++
  targets.flatMap fun t =>
    [⟨.finite .any, .ast t, [loweringClaim t]⟩,
     ⟨.ast t, .text t, [printerClaim t]⟩,
     ⟨.text t, .env t, [semanticsClaim t]⟩]

/-! ## Carrying a claim -/

/-- The claims of `cs` with the id `i`, at any subject. -/
def named (cs : List SubjectClaim) (i : String) : List StdClaim :=
  (cs.filter (·.id == i)).map SubjectClaim.toStd

/-- The claims of `cs` with the id `i` at the subject `σ`. -/
def leaves (cs : List SubjectClaim) (i : String) (σ : Subject) : List StdClaim :=
  (cs.filter fun c => c.id == i && decide (c.subject = σ)).map SubjectClaim.toStd

/-- The claim `c` carried over the link `l`, once for each choice of one claim of `cs` for each
bridge that `l` names: `derive` of `c` and those claims. -/
def carry (cs : List SubjectClaim) (l : Link) (c : StdClaim) : List StdClaim :=
  (choices (l.premises.map (named cs))).map fun ps =>
    derive c.id s!"{c.evidence}; carried from {l.src.print} to {l.dst.print}" c.scope (c :: ps)

/-- The claims with id `i` at `σ`: those at `σ`, and those carried to `σ` over a chain of at
most `n` links of `ls`. -/
def derivations (ls : List Link) (cs : List SubjectClaim) (i : String) :
    Nat → Subject → List StdClaim
  | 0, σ => leaves cs i σ
  | n + 1, σ => leaves cs i σ ++ ls.flatMap fun l =>
      if l.dst = σ then (derivations ls cs i n l.src).flatMap (carry cs l) else []

/-- The derivations over chains of at most as many links as `ls` has. -/
def derivationsAt (ls : List Link) (cs : List SubjectClaim) (i : String) (σ : Subject) :
    List StdClaim :=
  derivations ls cs i ls.length σ

/-! ## Requirements -/

/-- A requirement: the claim `claim`, at the subject `subject`, has at least the status
`required`. -/
structure Requirement where
  claim : String
  subject : Subject
  required : Status
  deriving DecidableEq, Repr

def Requirement.print (r : Requirement) : String :=
  s!"{r.claim}@{r.subject.print}={Evidentc.Status.text r.required}"

/-- One requirement written `id@subject=status`. A requirement without a subject is refused. -/
def Requirement.parse (item : String) : Except String Requirement :=
  match item.splitOn "=" with
  | [lhs, st] =>
    match lhs.splitOn "@", Evidentc.Report.parseStatus st with
    | [i, subj], some s =>
      match Subject.parse subj with
      | some σ => pure { claim := i, subject := σ, required := s }
      | none => throw s!"unknown subject {subj}"
    | [_], _ => throw s!"no subject in {item}"
    | _, none => throw s!"unknown status {st}"
    | _, _ => throw s!"bad requirement {item}"
  | _ => throw s!"bad requirement {item}"

/-- The requirements written `item,item`, in their order. -/
def parseProfile (spec : String) : Except String (List Requirement) :=
  (spec.splitOn ",").mapM Requirement.parse

/-- `r` is met by the claims `cs` and the links `ls`: some claim with its id at its subject, or
carried there, has at least the required status. -/
def Requirement.Satisfied (ls : List Link) (cs : List SubjectClaim) (r : Requirement) : Prop :=
  ∃ d ∈ derivationsAt ls cs r.claim r.subject, r.required ≤ d.status

def Requirement.holds (ls : List Link) (cs : List SubjectClaim) (r : Requirement) : Bool :=
  (derivationsAt ls cs r.claim r.subject).any fun d => r.required.ble d.status

theorem Requirement.holds_iff (ls : List Link) (cs : List SubjectClaim) (r : Requirement) :
    r.holds ls cs = true ↔ r.Satisfied ls cs := by
  simp only [holds, Satisfied, List.any_eq_true]
  rfl

instance (ls : List Link) (cs : List SubjectClaim) (r : Requirement) :
    Decidable (r.Satisfied ls cs) :=
  decidable_of_iff _ (Requirement.holds_iff ls cs r)

/-! ## Theorems -/

/-- A carried claim is never stronger than its source. -/
theorem carry_status_le {cs : List SubjectClaim} {l : Link} {c d : StdClaim}
    (h : d ∈ carry cs l c) : d.status ≤ c.status := by
  simp only [carry, List.mem_map] at h
  obtain ⟨ps, _, rfl⟩ := h
  exact combineStatus_le (List.mem_cons_self ..)

/-- A link whose bridge claim `p` is missing from `cs` carries nothing. -/
theorem carry_none_of_missing_bridge {cs : List SubjectClaim} {l : Link} {c : StdClaim}
    {p : String} (hp : p ∈ l.premises) (hmiss : ∀ b ∈ cs, b.id ≠ p) : carry cs l c = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro d hd
  simp only [carry, List.mem_map] at hd
  obtain ⟨ps, hps, _⟩ := hd
  obtain ⟨a, ha, _⟩ := mem_choices_of_mem hps (List.mem_map.2 ⟨p, hp, rfl⟩)
  simp only [named, List.mem_map, List.mem_filter, beq_iff_eq] at ha
  obtain ⟨b, ⟨hb, hid⟩, _⟩ := ha
  exact hmiss b hb hid

theorem mem_leaves {cs : List SubjectClaim} {i : String} {σ : Subject} {d : StdClaim} :
    d ∈ leaves cs i σ ↔ ∃ c ∈ cs, c.id = i ∧ c.subject = σ ∧ c.toStd = d := by
  simp only [leaves, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc, hi, hs⟩, rfl⟩; exact ⟨c, hc, hi, hs, rfl⟩
  · rintro ⟨c, hc, hi, hs, rfl⟩; exact ⟨c, ⟨hc, hi, hs⟩, rfl⟩

/-- With no link of `ls` into `σ`, the derivations at `σ` are the claims at `σ`. -/
theorem derivations_eq_leaves_of_no_link {ls : List Link} {cs : List SubjectClaim} {i : String}
    {σ : Subject} (h : ∀ l ∈ ls, l.dst ≠ σ) (n : Nat) :
    derivations ls cs i n σ = leaves cs i σ := by
  cases n with
  | zero => rfl
  | succ n =>
    have : (ls.flatMap fun l =>
        if l.dst = σ then (derivations ls cs i n l.src).flatMap (carry cs l) else []) = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro d hd
      simp only [List.mem_flatMap] at hd
      obtain ⟨l, hl, hd⟩ := hd
      simp [h l hl] at hd
    simp only [derivations, this, List.append_nil]

/-- A chain of links of `ls` from one subject to another. -/
inductive Reaches (ls : List Link) : Subject → Subject → Prop
  | refl (σ : Subject) : Reaches ls σ σ
  | tail {a : Subject} (l : Link) : Reaches ls a l.src → l ∈ ls → Reaches ls a l.dst

/-- Every derivation of `i` at `σ` comes from a claim of `cs` with id `i`, at a subject from
which a chain of links of `ls` reaches `σ`, and is not stronger than that claim. -/
theorem derivations_source {ls : List Link} {cs : List SubjectClaim} {i : String} {n : Nat}
    {σ : Subject} {d : StdClaim} (h : d ∈ derivations ls cs i n σ) :
    ∃ c ∈ cs, c.id = i ∧ Reaches ls c.subject σ ∧ d.status ≤ c.status := by
  induction n generalizing σ d with
  | zero =>
    obtain ⟨c, hc, hi, hs, rfl⟩ := mem_leaves.1 h
    exact ⟨c, hc, hi, hs ▸ Reaches.refl _, Evident.Verification.Assurance.Status.le_refl _⟩
  | succ n ih =>
    simp only [derivations, List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨l, hl, h⟩
    · obtain ⟨c, hc, hi, hs, rfl⟩ := mem_leaves.1 h
      exact ⟨c, hc, hi, hs ▸ Reaches.refl _, Evident.Verification.Assurance.Status.le_refl _⟩
    · by_cases hσ : l.dst = σ
      · simp only [hσ, ite_true, List.mem_flatMap] at h
        obtain ⟨c', hc', hd⟩ := h
        obtain ⟨c, hc, hi, hr, hle⟩ := ih hc'
        exact ⟨c, hc, hi, hσ ▸ Reaches.tail l hr hl,
          Evident.Verification.Assurance.Status.le_trans (carry_status_le hd) hle⟩
      · simp [hσ] at h

/-- A met requirement has a claim with its id, at a subject that reaches the required one,
with at least the required status. -/
theorem satisfied_source {ls : List Link} {cs : List SubjectClaim} {r : Requirement}
    (h : r.Satisfied ls cs) :
    ∃ c ∈ cs, c.id = r.claim ∧ Reaches ls c.subject r.subject ∧ r.required ≤ c.status := by
  obtain ⟨d, hd, hle⟩ := h
  obtain ⟨c, hc, hi, hr, hdc⟩ := derivations_source hd
  exact ⟨c, hc, hi, hr, Evident.Verification.Assurance.Status.le_trans hle hdc⟩

/-- A requirement on a subject is not met when every claim with its id is about a subject from
which no chain of links reaches it. -/
theorem not_satisfied_of_other_subject {ls : List Link} {cs : List SubjectClaim}
    {r : Requirement} (h : ∀ c ∈ cs, c.id = r.claim → ¬ Reaches ls c.subject r.subject) :
    ¬ r.Satisfied ls cs := fun hs =>
  let ⟨c, hc, hi, hr, _⟩ := satisfied_source hs
  h c hc hi hr

/-! ## Monotonicity -/

theorem named_mono {cs cs' : List SubjectClaim} (h : cs ⊆ cs') (p : String) :
    named cs p ⊆ named cs' p := by
  intro x hx
  simp only [named, List.mem_map, List.mem_filter] at hx ⊢
  obtain ⟨b, ⟨hb, hid⟩, rfl⟩ := hx
  exact ⟨b, ⟨h hb, hid⟩, rfl⟩

theorem leaves_mono {cs cs' : List SubjectClaim} (h : cs ⊆ cs') (i : String) (σ : Subject) :
    leaves cs i σ ⊆ leaves cs' i σ := by
  intro x hx
  obtain ⟨c, hc, hi, hs, rfl⟩ := mem_leaves.1 hx
  exact mem_leaves.2 ⟨c, h hc, hi, hs, rfl⟩

theorem choices_mono {f g : String → List StdClaim} (h : ∀ p, f p ⊆ g p) (ps : List String) :
    choices (ps.map f) ⊆ choices (ps.map g) := by
  induction ps with
  | nil => exact List.Subset.refl _
  | cons p ps ih =>
    intro x hx
    simp only [List.map_cons, choices, List.mem_flatMap, List.mem_map] at hx ⊢
    obtain ⟨a, ha, c, hc, rfl⟩ := hx
    exact ⟨a, h p ha, c, ih hc, rfl⟩

theorem carry_mono {cs cs' : List SubjectClaim} (h : cs ⊆ cs') (l : Link) (c : StdClaim) :
    carry cs l c ⊆ carry cs' l c := by
  intro x hx
  simp only [carry, List.mem_map] at hx ⊢
  obtain ⟨ps, hps, rfl⟩ := hx
  exact ⟨ps, choices_mono (named_mono h) l.premises hps, rfl⟩

/-- More claims and more links give more derivations. -/
theorem derivations_mono {ls ls' : List Link} {cs cs' : List SubjectClaim} (hl : ls ⊆ ls')
    (hc : cs ⊆ cs') (i : String) (n : Nat) (σ : Subject) :
    derivations ls cs i n σ ⊆ derivations ls' cs' i n σ := by
  induction n generalizing σ with
  | zero => exact leaves_mono hc i σ
  | succ n ih =>
    intro d hd
    simp only [derivations, List.mem_append, List.mem_flatMap] at hd ⊢
    rcases hd with hd | ⟨l, hl', hd⟩
    · exact .inl (leaves_mono hc i σ hd)
    · refine .inr ⟨l, hl hl', ?_⟩
      by_cases hσ : l.dst = σ
      · simp only [hσ, ite_true, List.mem_flatMap] at hd ⊢
        obtain ⟨c, hc', hd⟩ := hd
        exact ⟨c, ih l.src hc', carry_mono hc l c hd⟩
      · simp [hσ] at hd

/-- A longer chain allowed gives more derivations. -/
theorem derivations_succ (ls : List Link) (cs : List SubjectClaim) (i : String) (n : Nat)
    (σ : Subject) : derivations ls cs i n σ ⊆ derivations ls cs i (n + 1) σ := by
  induction n generalizing σ with
  | zero => exact List.subset_append_left _ _
  | succ n ih =>
    intro d hd
    simp only [derivations, List.mem_append, List.mem_flatMap] at hd ⊢
    rcases hd with hd | ⟨l, hl, hd⟩
    · exact .inl hd
    · refine .inr ⟨l, hl, ?_⟩
      by_cases hσ : l.dst = σ
      · simp only [hσ, ite_true, List.mem_flatMap] at hd ⊢
        obtain ⟨c, hc, hd⟩ := hd
        exact ⟨c, ih l.src hc, hd⟩
      · simp [hσ] at hd

theorem derivations_le {ls : List Link} {cs : List SubjectClaim} {i : String} {n m : Nat}
    (h : n ≤ m) (σ : Subject) : derivations ls cs i n σ ⊆ derivations ls cs i m σ := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact fun _ hd => derivations_succ ls cs i _ σ (ih hd)

/-- Removing claims never turns an unmet requirement into a met one. -/
theorem not_satisfied_of_fewer_claims {ls : List Link} {cs cs' : List SubjectClaim}
    {r : Requirement} (h : cs ⊆ cs') (hu : ¬ r.Satisfied ls cs') : ¬ r.Satisfied ls cs :=
  fun ⟨d, hd, hle⟩ => hu ⟨d, derivations_mono (List.Subset.refl _) h _ _ _ hd, hle⟩

/-- Removing links never turns an unmet requirement into a met one. -/
theorem not_satisfied_of_fewer_links {ls ls' : List Link} {cs : List SubjectClaim}
    {r : Requirement} (h : ls.Sublist ls') (hu : ¬ r.Satisfied ls' cs) :
    ¬ r.Satisfied ls cs :=
  fun ⟨d, hd, hle⟩ => hu ⟨d,
    derivations_le h.length_le r.subject
      (derivations_mono h.subset (List.Subset.refl _) _ _ _ hd), hle⟩

end ClaimLevels
