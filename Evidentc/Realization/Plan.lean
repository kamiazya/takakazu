import Evident.Computation.Realization
import Evidentc.Backend.Split
import Evidentc.Frontend.Translate
import Evidentc.Transform.Refusal

/-!
# Checking a plan and generating code from it

A need, a realization and the fit of one to the other are stated with Evident alone
(`Evident.Computation.Realization`), for any type of compute sites. This module is the
compiler's side: the plan, its check and the code generated from it.

* `Site`, the compute sites of the compiler: its targets (`Backend.Target`);
* `Plan m need`, a plan: for a model and a need at the compiler's sites, the realization that
  was chosen, named explicitly as a term, and the proof that it fits;
* `Plan.meets` and `Plan.serves`, that a plan gives the need's accuracy on the need's inputs
  (`Fit.meets` and `Fit.serves` of the chosen realization);
* `Refusal`, why a plan is not carried out, with its kind (`Transform.Refusal.Kind`);
* `Plan.check claims available p`: the chosen site is among the available ones, the claim of
  the chosen realization (`Realization.claim`) has the status the need requires of the
  evidence, and the claims meet the need's assurance profile. The claim that is read is the
  chosen realization's own: a claim of another realization does not stand for it. The
  requirements are `Plan.requirements`, and the verdict on them is that of
  `Evident.Verification.Assurance.check`, which is called and not redefined;
* `Convention I`, the calling convention of generated code for the interface `I` of a use:
  the arguments for a representation of an input, and the result's representation from the
  word a generated function returns. Like the interface, it is the use's: whoever asks for
  code supplies it, and a lowering does not choose it;
* `wordInterface` and `wordConvention`, the plain case: one word in and one word out, each
  read as its number, passed and returned as it is;
* `Lowering conv r`, a path from the realization `r` to the code generators through the `u32`
  frontend (`Frontend.Model`), for the convention `conv`. It is a separate structure and not
  a field of a realization: a realization need not have one. It holds the frontend model and
  the proof (`agrees`) that this model, called by the convention, computes the realization's
  implementation. Its type is indexed by the convention and by the realization, so a lowering
  of one realization is not accepted for another, and a lowering has no reading of its own in
  which to compute;
* `Plan.toRust?` and `Plan.toWgsl?`: the function generated for the chosen realization. Each
  runs `Plan.check` first and returns its refusals, so no code is generated from a plan that
  does not pass. Each then refuses a plan whose site is the other target, and passes on a
  refusal of the checked translation or of the checked lowering;
* `Plan.toRust?_meets` and `Plan.toWgsl?_meets`: on the arguments of every representation of
  an input the use supplies, the generated function returns a word, and the value read from
  it relates to the model's value as the need requires. `Plan.toRust?_checked` and
  `Plan.toWgsl?_checked`: a plan from which code was generated passed the check.

**What the theorems claim.** They are relative to the interface of the need and to the
convention the caller supplied: the arguments are `conv.args x`, and the value is
`need.interface.readOut (conv.read w)`. For the plain interface and convention that is the
returned word as a number, for the argument word as a number. An interface whose `readOut`
computes the model, or a convention whose `read` computes, would make the same theorem say
little about the generated function. Such a reading is the use's own statement, written in
the need or passed by the caller of the generator: a realization or a lowering cannot
introduce it.

Whether the fit holds is not checked here: a plan cannot be written without its proof. A
plan for a need that supplies no input fits vacuously, and the theorems then say nothing
about its function. What the generated function does on arguments that are not those of an
input the use supplies is not stated.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification

/-- A compute site: a target of the compiler. -/
abbrev Site := Evidentc.Backend.Target

/-- Why a plan is not carried out. -/
inductive Refusal where
  /-- The chosen site is not among the available ones. -/
  | siteUnavailable (s : Site)
  /-- The claims do not meet a requirement: that on the chosen realization's claim, or one of
  the need's profile. -/
  | unmetAssurance (r : Assurance.Requirement)
  /-- The frontend model of the lowering is refused, with the diagnostic. -/
  | notLowerable (msg : String)
  /-- Code was requested for a target that is not the plan's site. -/
  | siteMismatch (planned requested : Site)
  deriving DecidableEq, Repr

/-- The kind of a refusal. -/
def Refusal.kind : Refusal → Transform.Refusal.Kind
  | .siteUnavailable _ => .capability
  | .unmetAssurance _ => .evidence
  | .notLowerable _ => .precondition
  | .siteMismatch _ _ => .capability

/-- **A plan.** For the model `m` and the need `need` at the compiler's sites, the realization
that was chosen, named explicitly as a term, and the proof that it serves the need. The
realization is one for the need's interface. -/
structure Plan {α : Type} (m : α → Nat) (need : Need Site α) where
  chosen : Realization Site m need.interface
  fit : Fit need chosen

variable {α : Type} {m : α → Nat} {need : Need Site α}

/-- A plan gives the need's accuracy: on every representation of an input the use supplies,
the result of the chosen implementation, read as the need reads it, relates to the model's
value as the need requires. -/
theorem Plan.meets (p : Plan m need) (x : need.interface.ρ)
    (h : need.space (need.interface.readIn x)) :
    need.accuracy.Holds (m (need.interface.readIn x))
      (need.interface.readOut (p.chosen.impl x)) :=
  p.fit.meets x h

/-- A plan serves every input the use supplies: the input has a representation, and the result
on it relates to the model's value as the need requires. -/
theorem Plan.serves (p : Plan m need) (a : α) (h : need.space a) :
    ∃ x, need.interface.readIn x = a ∧
      need.accuracy.Holds (m a) (need.interface.readOut (p.chosen.impl x)) :=
  p.fit.serves a h

/-- What a plan requires of the claims: the chosen realization's own claim at the status the
need requires of the evidence, then the need's profile. The requirement on the chosen
realization's claim states no subject and no input range, so the assurance model reads for it
only the claims that state none: a claim with that id about a subject, or over a range, does
not stand for it. The requirements of the need's profile are passed as they are written, each
with its own subject and range. -/
def Plan.requirements (p : Plan m need) : Assurance.Profile :=
  { claim := p.chosen.claim, required := need.evidence } :: need.profile

/-- Check a plan against the claims and the available sites. Every refusal is reported: the
site first, then the unmet requirements, that on the chosen realization's claim before those
of the profile. -/
def Plan.check (claims : List Assurance.Claim) (available : List Site) (p : Plan m need) :
    Except (List Refusal) Unit :=
  let site := if available.contains p.chosen.site then [] else [.siteUnavailable p.chosen.site]
  let assurance :=
    match Assurance.check claims (Plan.requirements p) with
    | .met => []
    | .unmet failing => failing.map .unmetAssurance
  match site ++ assurance with
  | [] => .ok ()
  | refusals => .error refusals

/-- A plan passes the check exactly when its site is available and the claims meet its
requirements. -/
theorem Plan.check_ok_iff {claims : List Assurance.Claim} {available : List Site}
    {p : Plan m need} :
    Plan.check claims available p = .ok () ↔
      p.chosen.site ∈ available ∧ Assurance.check claims (Plan.requirements p) = .met := by
  unfold Plan.check
  by_cases hs : p.chosen.site ∈ available
  · cases hc : Assurance.check claims (Plan.requirements p) with
    | met => simp [hs]
    | unmet f =>
      have hne := (Assurance.check_unmet_iff.1 hc).2
      cases f with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [hs]
  · simp [hs]

/-- The calling convention of generated code for the interface `I` of a use. -/
structure Convention {α : Type} (I : Interface α) where
  /-- The arguments of the generated function for a representation of an input. -/
  args : I.ρ → List (BitVec 32)
  /-- The result's representation, from the word the generated function returns. -/
  read : BitVec 32 → I.σ

/-- The plain interface: a word in and a word out, each read as its number. -/
def wordInterface : Interface Nat where
  ρ := BitVec 32
  σ := BitVec 32
  readIn := BitVec.toNat
  readOut := BitVec.toNat

/-- The plain convention: the word is the one argument, and the returned word the result. -/
def wordConvention : Convention wordInterface where
  args := fun x => [x]
  read := fun w => w

/-- A path from the realization `r` to the code generators through the `u32` frontend, for
the convention `conv`. -/
structure Lowering {α : Type} {m : α → Nat} {I : Interface α} (conv : Convention I)
    (r : Realization Site m I) where
  /-- The frontend model, as `model_frontend` reads it from the implementation. -/
  model : Frontend.Model
  arity : ∀ x, (conv.args x).length = model.params.length
  /-- The frontend model, called by the convention, computes the realization's
  implementation. -/
  agrees : ∀ x, conv.read (model.denote (conv.args x)) = r.impl x

/-- The Rust function of the plan's chosen realization, for a plan that passes the check. -/
def Plan.toRust? (claims : List Assurance.Claim) (available : List Site) (p : Plan m need)
    {conv : Convention need.interface} (l : Lowering conv p.chosen) (name : String) :
    Except (List Refusal) Rust.U32FnDef :=
  match Plan.check claims available p with
  | .error refusals => .error refusals
  | .ok () =>
    match p.chosen.site with
    | .rust =>
      match l.model.toChecked with
      | .ok program =>
        match program.toRust? name with
        | .ok f => .ok f
        | .error msg => .error [.notLowerable msg]
      | .error msg => .error [.notLowerable msg]
    | .wgsl => .error [.siteMismatch .wgsl .rust]

/-- The WGSL function of the plan's chosen realization, for a plan that passes the check. -/
def Plan.toWgsl? (claims : List Assurance.Claim) (available : List Site) (p : Plan m need)
    {conv : Convention need.interface} (l : Lowering conv p.chosen) (name : String) :
    Except (List Refusal) Wgsl.U32FnDef :=
  match Plan.check claims available p with
  | .error refusals => .error refusals
  | .ok () =>
    match p.chosen.site with
    | .wgsl =>
      match l.model.toChecked with
      | .ok program =>
        match program.toWgsl? name with
        | .ok f => .ok f
        | .error msg => .error [.notLowerable msg]
      | .error msg => .error [.notLowerable msg]
    | .rust => .error [.siteMismatch .rust .wgsl]

variable {conv : Convention need.interface}

/-- The value read from the frontend model's result relates to the model's value as the need
requires. -/
theorem Lowering.meets (p : Plan m need) (l : Lowering conv p.chosen) (x : need.interface.ρ)
    (hx : need.space (need.interface.readIn x)) :
    need.accuracy.Holds (m (need.interface.readIn x))
      (need.interface.readOut (conv.read (l.model.denote (conv.args x)))) := by
  rw [l.agrees x]
  exact p.meets x hx

/-- No code without the check: a plan from which a Rust function was generated passed it. -/
theorem Plan.toRust?_checked {claims : List Assurance.Claim} {available : List Site}
    {p : Plan m need} {l : Lowering conv p.chosen} {name : String} {f : Rust.U32FnDef}
    (h : Plan.toRust? claims available p l name = .ok f) :
    Plan.check claims available p = .ok () := by
  unfold Plan.toRust? at h
  split at h
  · cases h
  · assumption

/-- No code without the check: a plan from which a WGSL function was generated passed it. -/
theorem Plan.toWgsl?_checked {claims : List Assurance.Claim} {available : List Site}
    {p : Plan m need} {l : Lowering conv p.chosen} {name : String} {f : Wgsl.U32FnDef}
    (h : Plan.toWgsl? claims available p l name = .ok f) :
    Plan.check claims available p = .ok () := by
  unfold Plan.toWgsl? at h
  split at h
  · cases h
  · assumption

/-- **The generated Rust function meets the need.** On the arguments, by the caller's
convention, of every representation of an input the use supplies, it returns a word, and the
value read from that word, by the convention and then by the need's interface, relates to
the model's value as the need requires. -/
theorem Plan.toRust?_meets {claims : List Assurance.Claim} {available : List Site}
    (p : Plan m need) (l : Lowering conv p.chosen) (name : String) {f : Rust.U32FnDef}
    (h : Plan.toRust? claims available p l name = .ok f) (x : need.interface.ρ)
    (hx : need.space (need.interface.readIn x)) :
    ∃ w, f.eval (conv.args x) = some w ∧
      need.accuracy.Holds (m (need.interface.readIn x))
        (need.interface.readOut (conv.read w)) := by
  unfold Plan.toRust? at h
  split at h
  · cases h
  · split at h
    · split at h
      · next program hc =>
        split at h
        · next g hg =>
          cases h
          exact ⟨_, Frontend.Model.toRust_eval name hc hg (conv.args x) (l.arity x),
            l.meets p x hx⟩
        · cases h
      · cases h
    · cases h

/-- **The generated WGSL function meets the need.** As `Plan.toRust?_meets`. -/
theorem Plan.toWgsl?_meets {claims : List Assurance.Claim} {available : List Site}
    (p : Plan m need) (l : Lowering conv p.chosen) (name : String) {f : Wgsl.U32FnDef}
    (h : Plan.toWgsl? claims available p l name = .ok f) (x : need.interface.ρ)
    (hx : need.space (need.interface.readIn x)) :
    ∃ w, f.eval (conv.args x) = some w ∧
      need.accuracy.Holds (m (need.interface.readIn x))
        (need.interface.readOut (conv.read w)) := by
  unfold Plan.toWgsl? at h
  split at h
  · cases h
  · split at h
    · split at h
      · next program hc =>
        split at h
        · next g hg =>
          cases h
          exact ⟨_, Frontend.Model.toWgsl_eval name hc hg (conv.args x) (l.arity x),
            l.meets p x hx⟩
        · cases h
      · cases h
    · cases h

/-- Code for a target that is not the plan's site is refused, whatever the lowering, for a
plan that passes the check. -/
theorem Plan.toRust?_wgsl {claims : List Assurance.Claim} {available : List Site}
    (p : Plan m need) (l : Lowering conv p.chosen) (name : String)
    (hc : Plan.check claims available p = .ok ()) (h : p.chosen.site = .wgsl) :
    Plan.toRust? claims available p l name = .error [.siteMismatch .wgsl .rust] := by
  unfold Plan.toRust?
  rw [hc]
  dsimp only
  split
  · next hs => rw [h] at hs; cases hs
  · rfl

/-- Code for a target that is not the plan's site is refused, whatever the lowering, for a
plan that passes the check. -/
theorem Plan.toWgsl?_rust {claims : List Assurance.Claim} {available : List Site}
    (p : Plan m need) (l : Lowering conv p.chosen) (name : String)
    (hc : Plan.check claims available p = .ok ()) (h : p.chosen.site = .rust) :
    Plan.toWgsl? claims available p l name = .error [.siteMismatch .rust .wgsl] := by
  unfold Plan.toWgsl?
  rw [hc]
  dsimp only
  split
  · next hs => rw [h] at hs; cases hs
  · rfl

end Evidentc.Realization
