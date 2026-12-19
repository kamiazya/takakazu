import Evident.Computation.Realization
import Evidentc.Backend.Split
import Evidentc.Frontend.Translate
import Evidentc.Transform.Refusal

/-!
# Checking a plan and generating code from it

A plan (`Evident.Computation.Plan`) names the realization chosen for a model and a need, and
holds the proof that it fits. This module is the compiler's side of a plan:

* `Site`, the compute sites of the compiler: its targets (`Backend.Target`);
* `Refusal`, why a plan is not carried out, with its kind (`Transform.Refusal.Kind`);
* `Plan.check claims available p`: the chosen site is among the available ones, the claim of
  the chosen realization (`Realization.claim`) has the status the need requires of the
  evidence, and the claims meet the need's assurance profile. The claim that is read is the
  chosen realization's own: a claim of another realization does not stand for it. The
  requirements are `Plan.requirements`, and the verdict on them is that of
  `Evident.Verification.Assurance.check`, which is called and not redefined;
* `Lowering r`, a path from the realization `r` to the code generators through the `u32`
  frontend (`Frontend.Model`). It is a separate structure and not a field of a realization:
  a realization need not have one. Its type is indexed by the realization, and it holds the
  proof (`agrees`) that the frontend model computes the realization's implementation, so a
  lowering of one realization is not accepted for another;
* `Plan.toRust?` and `Plan.toWgsl?`: the function generated for the chosen realization. Each
  refuses a plan whose site is the other target, and passes on a refusal of the checked
  translation or of the checked lowering;
* `Plan.toRust?_meets` and `Plan.toWgsl?_meets`: on the arguments of every representation of
  an input the use supplies, the generated function returns a word, and the value read from
  it relates to the model's value as the need requires.

`Plan.check`, `Plan.toRust?` and `Plan.toWgsl?` are declared in this module's namespace
(`Evidentc.Realization.Plan.check`), not in that of the structure, so they are written with
the plan as an explicit argument.

Whether the fit holds is not checked here: a plan cannot be written without its proof. What
the generated function does on arguments that are not those of an input the use supplies is
not stated.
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

variable {α : Type} {m : α → Nat} {need : Need Site α}

/-- What a plan requires of the claims: the chosen realization's own claim at the status the
need requires of the evidence, then the need's profile. -/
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

/-- A path from a realization to the code generators through the `u32` frontend. -/
structure Lowering {α : Type} {m : α → Nat} (r : Realization Site m) where
  /-- The frontend model, as `model_frontend` reads it from the implementation. -/
  model : Frontend.Model
  /-- The arguments of the generated function for a representation of an input. -/
  args : r.ρ → List (BitVec 32)
  /-- The result's representation, from the word the generated function returns. -/
  read : BitVec 32 → r.σ
  arity : ∀ x, (args x).length = model.params.length
  /-- The frontend model computes the realization's implementation. -/
  agrees : ∀ x, read (model.denote (args x)) = r.impl x

/-- The Rust function of the plan's chosen realization. -/
def Plan.toRust? (p : Plan m need) (l : Lowering p.chosen) (name : String) :
    Except (List Refusal) Rust.U32FnDef :=
  match p.chosen.site with
  | .rust =>
    match l.model.toChecked with
    | .ok program =>
      match program.toRust? name with
      | .ok f => .ok f
      | .error msg => .error [.notLowerable msg]
    | .error msg => .error [.notLowerable msg]
  | .wgsl => .error [.siteMismatch .wgsl .rust]

/-- The WGSL function of the plan's chosen realization. -/
def Plan.toWgsl? (p : Plan m need) (l : Lowering p.chosen) (name : String) :
    Except (List Refusal) Wgsl.U32FnDef :=
  match p.chosen.site with
  | .wgsl =>
    match l.model.toChecked with
    | .ok program =>
      match program.toWgsl? name with
      | .ok f => .ok f
      | .error msg => .error [.notLowerable msg]
    | .error msg => .error [.notLowerable msg]
  | .rust => .error [.siteMismatch .rust .wgsl]

/-- The value read from the frontend model's result relates to the model's value as the need
requires. -/
theorem Lowering.meets (p : Plan m need) (l : Lowering p.chosen) (x : p.chosen.ρ)
    (hx : need.space (p.chosen.readIn x)) :
    need.guarantee.Holds (m (p.chosen.readIn x))
      (p.chosen.readOut (l.read (l.model.denote (l.args x)))) := by
  rw [l.agrees x]
  exact p.meets x hx

/-- **The generated Rust function meets the need.** On the arguments of every representation
of an input the use supplies, it returns a word, and the value read from that word relates to
the model's value as the need requires. -/
theorem Plan.toRust?_meets (p : Plan m need) (l : Lowering p.chosen) (name : String)
    {f : Rust.U32FnDef} (h : Plan.toRust? p l name = .ok f) (x : p.chosen.ρ)
    (hx : need.space (p.chosen.readIn x)) :
    ∃ w, f.eval (l.args x) = some w ∧
      need.guarantee.Holds (m (p.chosen.readIn x)) (p.chosen.readOut (l.read w)) := by
  unfold Plan.toRust? at h
  split at h
  · split at h
    · next program hc =>
      split at h
      · next g hg =>
        cases h
        exact ⟨_, Frontend.Model.toRust_eval name hc hg (l.args x) (l.arity x), l.meets p x hx⟩
      · cases h
    · cases h
  · cases h

/-- **The generated WGSL function meets the need.** As `Plan.toRust?_meets`. -/
theorem Plan.toWgsl?_meets (p : Plan m need) (l : Lowering p.chosen) (name : String)
    {f : Wgsl.U32FnDef} (h : Plan.toWgsl? p l name = .ok f) (x : p.chosen.ρ)
    (hx : need.space (p.chosen.readIn x)) :
    ∃ w, f.eval (l.args x) = some w ∧
      need.guarantee.Holds (m (p.chosen.readIn x)) (p.chosen.readOut (l.read w)) := by
  unfold Plan.toWgsl? at h
  split at h
  · split at h
    · next program hc =>
      split at h
      · next g hg =>
        cases h
        exact ⟨_, Frontend.Model.toWgsl_eval name hc hg (l.args x) (l.arity x), l.meets p x hx⟩
      · cases h
    · cases h
  · cases h

/-- Code for a target that is not the plan's site is refused, whatever the lowering. -/
theorem Plan.toRust?_wgsl (p : Plan m need) (l : Lowering p.chosen) (name : String)
    (h : p.chosen.site = .wgsl) : Plan.toRust? p l name = .error [.siteMismatch .wgsl .rust] := by
  unfold Plan.toRust?
  split
  · next hs => rw [h] at hs; cases hs
  · rfl

/-- Code for a target that is not the plan's site is refused, whatever the lowering. -/
theorem Plan.toWgsl?_rust (p : Plan m need) (l : Lowering p.chosen) (name : String)
    (h : p.chosen.site = .rust) : Plan.toWgsl? p l name = .error [.siteMismatch .rust .wgsl] := by
  unfold Plan.toWgsl?
  split
  · next hs => rw [h] at hs; cases hs
  · rfl

end Evidentc.Realization
