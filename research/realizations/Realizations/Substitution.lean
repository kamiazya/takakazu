import Evidentc.Transform.Refusal
import Evidentc.Outcomes
import Evident.Verification.Assurance

/-!
# PROVISIONAL: realizations of one declaration, and declared, guarded substitution

Research prototype only. Nothing here is a proposal for Evidentc or evident; the structures
below are the smallest ones needed to test the hypotheses of `PREREG.md`.

**Reused, unchanged.**
* `Evidentc.Outcomes.Decl` (input space, failure cases with a `FailureKind`, success relation),
  `Outcome`, `firstCase`, `Decl.Covers`, `Requirement` (required space, allowed failures).
* `Evident.Verification.Assurance.Claim` and `Status` (the claim and its status).
* `Evidentc.Transform.Refusal.Kind` (the kind of every refusal).

**New, provisional.**
* `Realization`: a name, a claim, an outcome declaration and an implementation.
* `Need`: what the consumer requires: an `Outcomes.Requirement` (space and allowed failures),
  acceptable values (accuracy), and a status.
* `Compatible need b`: on the need's space, `b` covers the input, every failure `b` declares
  there is allowed, every success value `b` declares where no failure applies is acceptable,
  and `b`'s status is at least the required one.
* `Subst`: a declared substitution `src → dst` for one named need, carrying the proofs that
  `dst` is sound for its declaration and compatible with the need. `select` returns only
  entries of the table (`select_ok_mem`); anything else is refused (`select_undeclared`).
* `diagnose`: a check over a finite sample of inputs, whose every diagnostic has a
  `Refusal.Kind` and implies `¬ Compatible` (`diagnose_sound`).

The guard of a substitution is its need: a substitution is declared for one named need, and is
not selected for a need with a different name. Matching is by name only; two needs with the same
name and different contents are not told apart. `Subst.src` and `Subst.relation` are unchecked
strings. There is no run-time dispatch here.
-/

namespace Realizations

open Evidentc.Outcomes
open Evident.Verification.Assurance (Claim Status)

/-- The kind of a refusal: the existing type, reused. -/
abbrev RefusalKind := Evidentc.Transform.Refusal.Kind

variable {α β ε : Type}

/-- PROVISIONAL. One realization of a declaration. -/
structure Realization (α β ε : Type) where
  name : String
  claim : Claim
  decl : Decl α β ε
  impl : α → Outcome β ε

/-- PROVISIONAL. What the consumer of a declaration requires. -/
structure Need (α β : Type) where
  name : String
  /-- The required input space and the allowed failures (`successRequired` is not used). -/
  req : Requirement α
  /-- The values acceptable at an input (accuracy). -/
  accept : α → β → Bool
  status : Status

/-- The implementation meets its declaration on the declared space: the failure half and the
success half of `Outcomes.Satisfies` (`failureSound`, `successSound`). -/
def Realization.Sound (b : Realization α β ε) : Prop :=
  (∀ x, b.decl.space x = true → ∀ n e, b.impl x = .err n e → b.decl.expected x = some (n, e)) ∧
  (∀ x, b.decl.space x = true → ∀ v, b.impl x = .ok v →
    b.decl.expected x = none ∧ b.decl.success x v = true)

/-- `Outcomes.Satisfies` for any requirement gives `Sound`. -/
theorem Realization.sound_of_satisfies {b : Realization α β ε} {r : Requirement α}
    (h : Satisfies r b.decl b.impl) : b.Sound :=
  ⟨h.failureSound, h.successSound⟩

/-- PROVISIONAL. `b` may stand where `need` is required. -/
structure Compatible (need : Need α β) (b : Realization α β ε) : Prop where
  covers : b.decl.Covers need.req
  failures : ∀ x, need.req.space x = true → ∀ c, firstCase b.decl.failures x = some c →
    (c.name, c.kind) ∈ need.req.failures
  accuracy : ∀ x, need.req.space x = true → firstCase b.decl.failures x = none →
    ∀ v, b.decl.success x v = true → need.accept x v = true
  status : need.status ≤ b.claim.status

/-- An implementation meets a need: on the need's space, a value is acceptable, and a failure
is one the need allows. -/
def MeetsNeed (need : Need α β) (impl : α → Outcome β ε) : Prop :=
  ∀ x, need.req.space x = true →
    (∀ v, impl x = .ok v → need.accept x v = true) ∧
    (∀ n e, impl x = .err n e → ∃ k, (n, k) ∈ need.req.failures)

private theorem expected_some {d : Decl α β ε} {x : α} {n : String} {e : ε}
    (h : d.expected x = some (n, e)) : ∃ c, firstCase d.failures x = some c ∧ c.name = n := by
  unfold Decl.expected at h
  cases hc : firstCase d.failures x with
  | none => simp [hc] at h
  | some c =>
    simp [hc] at h
    exact ⟨c, rfl, h.1⟩

private theorem expected_none {d : Decl α β ε} {x : α} (h : d.expected x = none) :
    firstCase d.failures x = none := by
  unfold Decl.expected at h
  cases hc : firstCase d.failures x with
  | none => rfl
  | some c => simp [hc] at h

/-- **Soundness of a compatible realization.** A realization that is sound for its declaration
and compatible with a need meets the need. -/
theorem meetsNeed_of_compatible {need : Need α β} {b : Realization α β ε} (hs : b.Sound)
    (hc : Compatible need b) : MeetsNeed need b.impl := by
  intro x hx
  have hb := hc.covers x hx
  refine ⟨fun v hv => ?_, fun n e he => ?_⟩
  · obtain ⟨hnone, hsucc⟩ := hs.2 x hb v hv
    exact hc.accuracy x hx (expected_none hnone) v hsucc
  · obtain ⟨c, hcase, hname⟩ := expected_some (hs.1 x hb n e he)
    exact ⟨c.kind, hname ▸ hc.failures x hx c hcase⟩

/-! ## Declared substitutions and selection -/

/-- PROVISIONAL. A declared substitution: `dst` may stand for the realization named `src` where
`need` is required. It carries its proofs, so an invalid one cannot be declared. `relation`
names the theorem that relates `dst` to the model. -/
structure Subst (α β ε : Type) where
  src : String
  need : Need α β
  dst : Realization α β ε
  relation : String
  sound : dst.Sound
  compatible : Compatible need dst

/-- A diagnostic, with the realization it is about. -/
inductive Diag (α β : Type) where
  /-- No declared substitution from `src` to `dst` for the named need. -/
  | undeclared (src dst need : String)
  /-- An input of the need's space is outside the realization's declared space. -/
  | outsideSpace (dst : String) (x : α)
  /-- A failure the realization declares at an input of the need's space is not allowed. -/
  | failureNotAllowed (dst : String) (failure : String) (kind : FailureKind) (x : α)
  /-- A success value the realization declares is not acceptable to the need. -/
  | weakerAccuracy (dst : String) (x : α) (v : β)
  /-- The realization's status is below the need's. -/
  | statusTooLow (dst : String) (required available : Status)
  /-- The table of substitutions is inconsistent (the same entry declared twice). -/
  | duplicateEntry (src dst need : String)
  deriving Repr

/-- The kind of each diagnostic, as fixed in `PREREG.md`. -/
def Diag.kind : Diag α β → RefusalKind
  | .undeclared .. | .failureNotAllowed .. | .weakerAccuracy .. => .capability
  | .outsideSpace .. => .precondition
  | .statusTooLow .. => .evidence
  | .duplicateEntry .. => .internal

/-- The entry `src → dst` for the need named `need`, or the refusal `undeclared`. Never another
entry, never a default. -/
def select (table : List (Subst α β ε)) (src dst need : String) :
    Except (List (Diag α β)) (Subst α β ε) :=
  match table.find? (fun s => s.src == src && s.dst.name == dst && s.need.name == need) with
  | some s => .ok s
  | none => .error [.undeclared src dst need]

/-- No implicit fallback: what `select` returns is an entry of the table with the requested
names. -/
theorem select_ok_mem {table : List (Subst α β ε)} {src dst need : String} {s : Subst α β ε}
    (h : select table src dst need = .ok s) :
    s ∈ table ∧ s.src = src ∧ s.dst.name = dst ∧ s.need.name = need := by
  unfold select at h
  cases hf : table.find? (fun s => s.src == src && s.dst.name == dst && s.need.name == need) with
  | none => simp [hf] at h
  | some t =>
    simp only [hf, Except.ok.injEq] at h
    subst h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hm, hp.1.1, hp.1.2, hp.2⟩

/-- A substitution that is not in the table is refused as `undeclared`. -/
theorem select_undeclared {table : List (Subst α β ε)} {src dst need : String}
    (h : ∀ s ∈ table, ¬ (s.src = src ∧ s.dst.name = dst ∧ s.need.name = need)) :
    select table src dst need = .error [.undeclared src dst need] := by
  unfold select
  have : table.find? (fun s => s.src == src && s.dst.name == dst && s.need.name == need) =
      none := by
    rw [List.find?_eq_none]
    intro s hs
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro h1 h2
    exact h s hs ⟨h1.1, h1.2, h2⟩
  rw [this]

/-- What a selected substitution guarantees: its implementation meets its need. -/
theorem select_meets {table : List (Subst α β ε)} {src dst need : String} {s : Subst α β ε}
    (h : select table src dst need = .ok s) : MeetsNeed s.need s.dst.impl ∧ s.need.name = need :=
  ⟨meetsNeed_of_compatible s.sound s.compatible, (select_ok_mem h).2.2.2⟩

/-- Duplicate entries of a table (`internal`). -/
def tableDiagnostics (table : List (Subst α β ε)) : List (Diag α β) :=
  let keys := table.map fun s => (s.src, s.dst.name, s.need.name)
  (keys.zipIdx.filter fun (k, i) => (keys.take i).contains k).map
    fun ((a, b, c), _) => .duplicateEntry a b c

/-! ## Diagnosis on a finite sample -/

/-- The diagnostics at one input. Values to test are given by `vs`. -/
def diagAt [DecidableEq ε] (need : Need α β) (b : Realization α β ε) (vs : α → List β) (x : α) :
    List (Diag α β) :=
  if need.req.space x then
    if b.decl.space x then
      match firstCase b.decl.failures x with
      | some c =>
        if need.req.failures.contains (c.name, c.kind) then []
        else [.failureNotAllowed b.name c.name c.kind x]
      | none =>
        (vs x).filterMap fun v =>
          if b.decl.success x v && !need.accept x v then some (.weakerAccuracy b.name x v) else none
    else [.outsideSpace b.name x]
  else []

/-- The status diagnostic, then the diagnostics at each input of `xs`. -/
def diagnose [DecidableEq ε] (need : Need α β) (b : Realization α β ε) (xs : List α)
    (vs : α → List β) : List (Diag α β) :=
  (if need.status.ble b.claim.status then [] else [.statusTooLow b.name need.status b.claim.status])
    ++ xs.flatMap (diagAt need b vs)

/-- The values to test at `x`: the one the implementation returns. -/
def Realization.values (b : Realization α β ε) (x : α) : List β :=
  match b.impl x with
  | .ok v => [v]
  | .err .. => []

/-- **Refusals are sound.** Any diagnostic, on any sample, shows that the realization is not
compatible with the need. -/
theorem diagnose_sound [DecidableEq ε] {need : Need α β} {b : Realization α β ε} {xs : List α}
    {vs : α → List β} {d : Diag α β} (hd : d ∈ diagnose need b xs vs) : ¬ Compatible need b := by
  intro hc
  unfold diagnose at hd
  rcases List.mem_append.1 hd with hst | hat
  · have : need.status.ble b.claim.status = true := hc.status
    simp [this] at hst
  · obtain ⟨x, _, hx⟩ := List.mem_flatMap.1 hat
    unfold diagAt at hx
    by_cases hsp : need.req.space x = true
    · have hb := hc.covers x hsp
      simp only [hsp, hb, ite_true] at hx
      cases hf : firstCase b.decl.failures x with
      | some c =>
        simp only [hf] at hx
        have hmem := hc.failures x hsp c hf
        simp at hx <;> exact hx.1 hmem
      | none =>
        simp only [hf] at hx
        obtain ⟨v, _, hv⟩ := List.mem_filterMap.1 hx
        by_cases hs : b.decl.success x v = true
        · have := hc.accuracy x hsp hf v hs
          simp [hs, this] at hv
        · simp [hs] at hv
    · simp [hsp] at hx

end Realizations
