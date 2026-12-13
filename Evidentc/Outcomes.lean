import Evidentc.StringEq

/-!
# Declared outcomes: success and failure as a specification

A declaration (`Decl α β ε`) says what a function from `α` means: on which inputs it is
declared (`space`), which failures it may report, in which order of precedence (`failures`,
the first case whose predicate holds is the outcome: first-error semantics), what payload each
failure carries, and which values are a success (`success`, a relation between input and
value). Each failure case also carries an input that witnesses it (`FailureCase.witness`), and
the declaration a witness of success (`successWitness`), so that non-vacuity is checked, not
assumed.

A requirement (`Requirement α`) is stated apart from the declaration: the input space it
demands, the failures (name and kind) it allows, and whether success must be reachable. A
declaration whose input space is smaller than the requirement's, or which declares a failure
the requirement does not allow, does not meet it: an unsupported input is not turned into a
failure, nor dropped from the domain, without the requirement saying so.

An implementation is a function `α → Outcome β ε`. `Satisfies req d impl` collects the
properties; `Decl.Justified d` (a failure is declared only where no success value exists)
quantifies over the success values and is kept apart: it is decided by `justifiedAll` when the
value type is enumerated, and proven otherwise.

The check is Boolean: static obligations (`staticObligations`), which do not quantify over the
inputs, and one pointwise obligation per input (`checkAt`). `satisfies_of_check` proves that
the check implies every property of `Satisfies`; `checkAt_of_satisfies` that the pointwise
obligation is also necessary. On a finite input type, `checkAll` with a complete enumeration
decides the whole check (`satisfies_of_checkAll`).
-/

namespace Evidentc.Outcomes

/-- The kind of a declared failure. The kind is part of a failure's identity in a requirement;
this model does not check that a failure of kind `realization` has a mathematical solution. -/
inductive FailureKind where
  /-- The mathematical problem has no solution (a domain violation). -/
  | mathematical
  /-- A solution exists mathematically but not in the representation (overflow). -/
  | realization
  /-- A modeled, handled resource limit (a bounded iteration or allocation budget). -/
  | resource
  deriving DecidableEq, Repr

/-- A declared failure: its identity (`name`), kind, when it applies, the payload it reports,
and an input of the declared space at which it is the outcome. -/
structure FailureCase (α ε : Type) where
  name : String
  kind : FailureKind
  applies : α → Bool
  payload : α → ε
  witness : α

/-- What an implementation returns: a value, or a failure identified by its name with a
payload. -/
inductive Outcome (β ε : Type) where
  | ok (value : β)
  | err (name : String) (payload : ε)
  deriving DecidableEq, Repr

/-- A declaration of outcomes. `failures` is in order of precedence. -/
structure Decl (α β ε : Type) where
  space : α → Bool
  failures : List (FailureCase α ε)
  success : α → β → Bool
  successWitness : Option (α × β)

/-- What is required of a declaration, stated apart from it. -/
structure Requirement (α : Type) where
  space : α → Bool
  failures : List (String × FailureKind)
  successRequired : Bool

variable {α β ε : Type}

/-- The position of the first failure case that applies at `x`. -/
def firstIdx : List (FailureCase α ε) → α → Option Nat
  | [], _ => none
  | c :: cs, x => if c.applies x then some 0 else (firstIdx cs x).map (· + 1)

/-- The first failure case that applies at `x`. -/
def firstCase : List (FailureCase α ε) → α → Option (FailureCase α ε)
  | [], _ => none
  | c :: cs, x => if c.applies x then some c else firstCase cs x

theorem firstCase_eq_none_iff (cs : List (FailureCase α ε)) (x : α) :
    firstCase cs x = none ↔ firstIdx cs x = none := by
  induction cs with
  | nil => simp [firstCase, firstIdx]
  | cons c cs ih => by_cases h : c.applies x <;> simp [firstCase, firstIdx, h, ih]

/-- The case at the position `firstIdx` is the case `firstCase`. -/
theorem firstCase_of_firstIdx (cs : List (FailureCase α ε)) (x : α) (i : Nat)
    (h : firstIdx cs x = some i) : cs[i]? = firstCase cs x := by
  induction cs generalizing i with
  | nil => simp [firstIdx] at h
  | cons c cs ih =>
    by_cases hc : c.applies x
    · simp [firstIdx, hc] at h; subst h; simp [firstCase, hc]
    · simp only [firstIdx, hc] at h
      cases hj : firstIdx cs x with
      | none => simp [hj] at h
      | some j =>
        simp [hj] at h; subst h
        simp [firstCase, hc, ih j hj]

/-- The declared failure at `x`: the name and payload of the first case that applies, or
`none` when no case applies. -/
def Decl.expected (d : Decl α β ε) (x : α) : Option (String × ε) :=
  (firstCase d.failures x).map fun c => (c.name, c.payload x)

/-- The outcome relation of a declaration: the outcomes it admits at `x`. -/
def Decl.Admits (d : Decl α β ε) (x : α) : Outcome β ε → Prop
  | .ok v => d.expected x = none ∧ d.success x v = true
  | .err n e => d.expected x = some (n, e)

/-! ## Properties -/

/-- Every input of the declared space has an admitted outcome. -/
def Decl.Total (d : Decl α β ε) : Prop :=
  ∀ x, d.space x = true → ∃ o, d.Admits x o

/-- A failure is declared only where no value is a success. -/
def Decl.Justified (d : Decl α β ε) : Prop :=
  ∀ x, d.space x = true → d.expected x ≠ none → ∀ v, d.success x v = false

/-- Every declared failure case is the outcome at some input of the declared space (it is
neither unsatisfiable there nor shadowed by a case of higher precedence). -/
def Decl.NonVacuous (d : Decl α β ε) : Prop :=
  ∀ i, i < d.failures.length → ∃ x, d.space x = true ∧ firstIdx d.failures x = some i

/-- Success is admitted at some input of the declared space. -/
def Decl.SuccessReachable (d : Decl α β ε) : Prop :=
  ∃ x v, d.space x = true ∧ d.Admits x (.ok v)

/-- The names of the failure cases, their identities, are distinct. -/
def Decl.DistinctNames (d : Decl α β ε) : Prop :=
  (d.failures.map (·.name)).Pairwise (· ≠ ·)

/-- The declared space contains the required one: the domain is not narrowed. -/
def Decl.Covers (d : Decl α β ε) (req : Requirement α) : Prop :=
  ∀ x, req.space x = true → d.space x = true

/-- The declared failures, as names and kinds. -/
def Decl.signature (d : Decl α β ε) : List (String × FailureKind) :=
  d.failures.map fun c => (c.name, c.kind)

/-- The declared failures are exactly the allowed ones. -/
def Decl.Allowed (d : Decl α β ε) (req : Requirement α) : Prop :=
  ∀ p, p ∈ d.signature ↔ p ∈ req.failures

/-- The properties that the check establishes. -/
structure Satisfies (req : Requirement α) (d : Decl α β ε) (impl : α → Outcome β ε) :
    Prop where
  covers : d.Covers req
  allowed : d.Allowed req
  distinct : d.DistinctNames
  nonVacuous : d.NonVacuous
  successReachable : req.successRequired = true → d.SuccessReachable
  total : d.Total
  failureSound : ∀ x, d.space x = true → ∀ n e, impl x = .err n e → d.expected x = some (n, e)
  failureComplete : ∀ x, d.space x = true → ∀ n e, d.expected x = some (n, e) → impl x = .err n e
  successSound : ∀ x, d.space x = true → ∀ v, impl x = .ok v →
    d.expected x = none ∧ d.success x v = true
  successComplete : ∀ x, d.space x = true → d.expected x = none → ∃ v, impl x = .ok v

/-- `Satisfies` and the justification of every failure. -/
def Certified (req : Requirement α) (d : Decl α β ε) (impl : α → Outcome β ε) : Prop :=
  Satisfies req d impl ∧ d.Justified

/-! ## The check -/

/-- No name occurs twice. -/
def distinctNames : List String → Bool
  | [] => true
  | n :: ns => !(ns.contains n) && distinctNames ns

/-- The case at position `i + j` of `d.failures` (the `j`-th of `cs`) is selected at its
witness, which is in the declared space. -/
def witnessesSelect (d : Decl α β ε) : Nat → List (FailureCase α ε) → Bool
  | _, [] => true
  | i, c :: cs => (d.space c.witness && firstIdx d.failures c.witness == some i) &&
      witnessesSelect d (i + 1) cs

/-- The success witness is in the declared space, no failure applies there, and its value is a
success. -/
def Decl.successWitnessOk (d : Decl α β ε) : Bool :=
  match d.successWitness with
  | some (x, v) => d.space x && (d.expected x).isNone && d.success x v
  | none => false

/-- The obligations that do not quantify over the inputs, each with a name, so that unmet ones
can be reported (`unmet`). -/
def staticObligations (req : Requirement α) (d : Decl α β ε) : List (String × Bool) :=
  [("failure names are distinct", distinctNames (d.failures.map (·.name))),
   ("every declared failure is allowed", d.signature.all (req.failures.contains ·)),
   ("every allowed failure is declared", req.failures.all (d.signature.contains ·)),
   ("every failure case is selected at its witness", witnessesSelect d 0 d.failures),
   ("success is witnessed where required", !req.successRequired || d.successWitnessOk)]

def staticCheck (req : Requirement α) (d : Decl α β ε) : Bool :=
  (staticObligations req d).all (·.2)

/-- The names of the unmet static obligations. -/
def unmet (req : Requirement α) (d : Decl α β ε) : List String :=
  ((staticObligations req d).filter (!·.2)).map (·.1)

/-- The obligation at one input: a required input is declared, and at a declared input the
implementation returns exactly the declared failure, or a success value where no failure is
declared. -/
def checkAt [DecidableEq ε] (req : Requirement α) (d : Decl α β ε) (impl : α → Outcome β ε)
    (x : α) : Bool :=
  (!req.space x || d.space x) &&
    (!d.space x ||
      match d.expected x, impl x with
      | some (n, e), .err n' e' => decide (n = n' ∧ e = e')
      | none, .ok v => d.success x v
      | _, _ => false)

/-- The whole check over a list of inputs. -/
def checkAll [DecidableEq ε] (req : Requirement α) (d : Decl α β ε) (impl : α → Outcome β ε)
    (xs : List α) : Bool :=
  staticCheck req d && xs.all (checkAt req d impl)

/-- The first input of `xs` at which the pointwise obligation fails: a counterexample. -/
def counterexample [DecidableEq ε] (req : Requirement α) (d : Decl α β ε)
    (impl : α → Outcome β ε) (xs : List α) : Option α :=
  xs.find? (checkAt req d impl · = false)

/-- Justification at `x` with the success values enumerated by `vs`. -/
def justifiedAt (d : Decl α β ε) (vs : List β) (x : α) : Bool :=
  !d.space x || (d.expected x).isNone || vs.all (d.success x · = false)

def justifiedAll (d : Decl α β ε) (vs : List β) (xs : List α) : Bool :=
  xs.all (justifiedAt d vs)

/-! ## Soundness of the check -/

theorem distinctNames_pairwise (ns : List String) (h : distinctNames ns = true) :
    ns.Pairwise (· ≠ ·) := by
  induction ns with
  | nil => exact List.Pairwise.nil
  | cons n ns ih =>
    simp only [distinctNames, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.pairwise_cons.2 ⟨fun a ha hn => ?_, ih h.2⟩
    subst hn
    have : ns.contains n = true := List.contains_iff_mem.2 ha
    rw [this] at h
    cases h.1

theorem witnessesSelect_spec (d : Decl α β ε) (i : Nat) (cs : List (FailureCase α ε))
    (h : witnessesSelect d i cs = true) :
    ∀ j, j < cs.length → ∃ x, d.space x = true ∧ firstIdx d.failures x = some (i + j) := by
  induction cs generalizing i with
  | nil => intro j hj; simp at hj
  | cons c cs ih =>
    simp only [witnessesSelect, Bool.and_eq_true, beq_iff_eq] at h
    intro j hj
    cases j with
    | zero => exact ⟨c.witness, h.1.1, h.1.2⟩
    | succ j =>
      obtain ⟨x, hx, hi⟩ := ih (i + 1) h.2 j (by simpa using hj)
      exact ⟨x, hx, by rw [hi]; congr 1; omega⟩

theorem staticCheck_parts {req : Requirement α} {d : Decl α β ε}
    (h : staticCheck req d = true) :
    distinctNames (d.failures.map (·.name)) = true ∧
    d.signature.all (req.failures.contains ·) = true ∧
    req.failures.all (d.signature.contains ·) = true ∧
    witnessesSelect d 0 d.failures = true ∧
    (!req.successRequired || d.successWitnessOk) = true := by
  simpa [staticCheck, staticObligations, List.all_cons, Bool.and_eq_true] using h

/-- The static check passes exactly when no static obligation is unmet. -/
theorem staticCheck_eq_true_iff_unmet_eq_nil (req : Requirement α) (d : Decl α β ε) :
    staticCheck req d = true ↔ unmet req d = [] := by
  simp only [staticCheck, unmet, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.all_eq_true,
    Bool.not_eq_true', Bool.not_eq_false]

/-- An unmet static obligation makes the static check fail. -/
theorem staticCheck_eq_false_of_unmet {req : Requirement α} {d : Decl α β ε}
    (h : unmet req d ≠ []) : staticCheck req d = false := by
  cases hs : staticCheck req d
  · rfl
  · exact absurd ((staticCheck_eq_true_iff_unmet_eq_nil req d).1 hs) h

/-- An unmet static obligation makes the whole check fail, for every implementation and every
list of inputs. -/
theorem checkAll_eq_false_of_unmet [DecidableEq ε] {req : Requirement α} {d : Decl α β ε}
    (impl : α → Outcome β ε) (xs : List α) (h : unmet req d ≠ []) :
    checkAll req d impl xs = false := by
  simp [checkAll, staticCheck_eq_false_of_unmet h]

/-- The pointwise obligation at a declared input, without the first conjunct. -/
theorem checkAt_parts [DecidableEq ε] {req : Requirement α} {d : Decl α β ε}
    {impl : α → Outcome β ε} {x : α} (h : checkAt req d impl x = true) :
    (req.space x = true → d.space x = true) ∧
    (d.space x = true → d.Admits x (impl x)) := by
  simp only [checkAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun hr => ?_, fun hd => ?_⟩
  · rcases h.1 with h1 | h1
    · simp [hr] at h1
    · exact h1
  · rcases h.2 with h2 | h2
    · simp [hd] at h2
    · revert h2
      cases he : d.expected x with
      | none =>
        cases hi : impl x with
        | ok v => intro h2; exact ⟨he, h2⟩
        | err n e => intro h2; simp at h2
      | some p =>
        obtain ⟨n, e⟩ := p
        cases hi : impl x with
        | ok v => intro h2; simp at h2
        | err n' e' =>
          intro h2
          simp only [decide_eq_true_eq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact he

/-- The check implies every property of `Satisfies`. -/
theorem satisfies_of_check [DecidableEq ε] (req : Requirement α) (d : Decl α β ε)
    (impl : α → Outcome β ε) (hs : staticCheck req d = true)
    (hp : ∀ x, checkAt req d impl x = true) : Satisfies req d impl := by
  obtain ⟨hdist, hall, hreq, hwit, hsucc⟩ := staticCheck_parts hs
  have adm : ∀ x, d.space x = true → d.Admits x (impl x) := fun x => (checkAt_parts (hp x)).2
  refine
    { covers := fun x => (checkAt_parts (hp x)).1
      allowed := ?_
      distinct := distinctNames_pairwise _ hdist
      nonVacuous := fun i hi => by simpa using witnessesSelect_spec d 0 d.failures hwit i hi
      successReachable := ?_
      total := fun x hx => ⟨impl x, adm x hx⟩
      failureSound := ?_
      failureComplete := ?_
      successSound := ?_
      successComplete := ?_ }
  · intro p
    constructor
    · intro hp'
      exact List.contains_iff_mem.1 (List.all_eq_true.1 hall p hp')
    · intro hp'
      exact List.contains_iff_mem.1 (List.all_eq_true.1 hreq p hp')
  · intro hr
    simp only [hr, Bool.not_true, Bool.false_or, Decl.successWitnessOk] at hsucc
    revert hsucc
    cases hw : d.successWitness with
    | none => simp
    | some p =>
      obtain ⟨x, v⟩ := p
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
      intro h
      exact ⟨x, v, h.1.1, h.1.2, h.2⟩
  · intro x hx n e he
    have := adm x hx
    rw [he] at this
    exact this
  · intro x hx n e he
    have := adm x hx
    revert this
    cases impl x with
    | ok v => intro h; simp [Decl.Admits, he] at h
    | err n' e' => intro h; simp only [Decl.Admits, he, Option.some.injEq, Prod.mk.injEq] at h
                   rw [h.1, h.2]
  · intro x hx v hv
    have := adm x hx
    rw [hv] at this
    exact this
  · intro x hx he
    have := adm x hx
    revert this
    cases impl x with
    | ok v => intro _; exact ⟨v, rfl⟩
    | err n e => intro h; simp [Decl.Admits, he] at h

/-- The pointwise obligation is necessary: an implementation that satisfies the properties
passes it at every input. -/
theorem checkAt_of_satisfies [DecidableEq ε] {req : Requirement α} {d : Decl α β ε}
    {impl : α → Outcome β ε} (h : Satisfies req d impl) (x : α) :
    checkAt req d impl x = true := by
  simp only [checkAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨?_, ?_⟩
  · cases hr : req.space x
    · exact Or.inl rfl
    · exact Or.inr (h.covers x hr)
  · cases hd : d.space x
    · exact Or.inl rfl
    · refine Or.inr ?_
      cases he : d.expected x with
      | none =>
        obtain ⟨v, hv⟩ := h.successComplete x hd he
        rw [hv]
        exact (h.successSound x hd v hv).2
      | some p =>
        obtain ⟨n, e⟩ := p
        rw [h.failureComplete x hd n e he]
        simp

/-- On a list of inputs that contains every input of the required or the declared space, the
whole check implies every property of `Satisfies`. -/
theorem satisfies_of_checkAll [DecidableEq ε] (req : Requirement α) (d : Decl α β ε)
    (impl : α → Outcome β ε) (xs : List α)
    (hxs : ∀ x, (req.space x || d.space x) = true → x ∈ xs)
    (h : checkAll req d impl xs = true) : Satisfies req d impl := by
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true] at h
  refine satisfies_of_check req d impl h.1 fun x => ?_
  cases hx : (req.space x || d.space x)
  · simp only [Bool.or_eq_false_iff] at hx
    simp [checkAt, hx.1, hx.2]
  · exact h.2 x (hxs x hx)

/-- With the success values enumerated, `justifiedAll` decides justification. -/
theorem justified_of_justifiedAll (d : Decl α β ε) (vs : List β) (xs : List α)
    (hvs : ∀ v, v ∈ vs) (hxs : ∀ x, d.space x = true → x ∈ xs)
    (h : justifiedAll d vs xs = true) : d.Justified := by
  intro x hx he v
  have := List.all_eq_true.1 h x (hxs x hx)
  simp only [justifiedAt, hx, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Option.isNone_iff_eq_none, he, false_or, List.all_eq_true, decide_eq_true_eq] at this
  exact this v (hvs v)

/-- A success value at a declared input where a failure is declared refutes justification. -/
theorem not_justified_of {d : Decl α β ε} (x : α) (v : β) (hx : d.space x = true)
    (he : d.expected x ≠ none) (hv : d.success x v = true) : ¬ d.Justified := by
  intro h
  have := h x hx he v
  rw [hv] at this
  cases this

end Evidentc.Outcomes
