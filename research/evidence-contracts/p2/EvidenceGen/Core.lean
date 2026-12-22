import EvidenceContracts

/-!
# The generation step without a `Realization` index

The product's generation (`Plan.code?`) and lowering (`Lowering conv r`) are indexed by a
`Realization`, so a candidate without a proof cannot call them. This module holds the least that
removes that index, each piece pinned to its source:

* `genCode`, the body of `Plan.code?` over a site and a frontend model
  (`genCode_eq_product`, for every plan, lowering and name);
* `genCode_checked`, the proof of `Plan.code?_checked` over `genCode` (the product statement is
  re-derived from it, `product_code?_checked`);
* `ImplLowering conv run`, `Lowering conv r` indexed by the implementation's function (round trips
  with the product's `Lowering` and with S1's `CLowering`, both `rfl`);
* `codeRust?` and `codeWgsl?`, the selection of `Plan.toRust?`/`Plan.toWgsl?`, with `ok_iff`.

G3 is the product's `Frontend.Model.toRust_eval` and `Model.toWgsl_eval`, called, not copied.
G2∘G3 is one proposition, `Computes`, and one lemma, `genCode_computes`.

`emit` is the one emission step of every route here: site, generation, then the subject and the
parameter names bound to the generated code. It takes no level, no evidence and no accuracy.
-/

namespace EvidenceGen

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open RealizationEvidence EvidenceContracts

variable {α : Type} {I : Interface α}

/-! ## The generation step (copy of `Plan.code?`) -/

/-- The body of `Plan.code?`, over the site and the frontend model. -/
def genCode (site : Site) (model : Frontend.Model) (name : String) : Except Refusal Code :=
  if Target.validName name then
    match model.toChecked with
    | .ok program =>
      match site with
      | .rust =>
        match program.toRust? name with
        | .ok f => .ok (.rust f)
        | .error msg => .error (.notLowerable msg)
      | .wgsl =>
        match program.toWgsl? name with
        | .ok f => .ok (.wgsl f)
        | .error msg => .error (.notLowerable msg)
    | .error msg => .error (.notLowerable msg)
  else .error (.invalidName name)

/-- **Fidelity of the copy.** The product's generation is `genCode` of the plan's site and the
lowering's model, for every plan, lowering and name. -/
theorem genCode_eq_product {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    (p : Plan m need) (l : Lowering conv p.chosen) (name : String) :
    p.code? l name = genCode p.chosen.site l.model name := rfl

/-- The proof of `Plan.code?_checked`, over `genCode`. -/
theorem genCode_checked {site : Site} {model : Frontend.Model} {name : String} {code : Code}
    (h : genCode site model name = .ok code) :
    ∃ program, model.toChecked = .ok program ∧
      match code with
      | .rust f => program.toRust? name = .ok f
      | .wgsl f => program.toWgsl? name = .ok f := by
  unfold genCode at h
  split at h
  · split at h
    · next program hc =>
      refine ⟨program, hc, ?_⟩
      split at h
      · split at h
        · next f hf => cases h; exact hf
        · cases h
      · split at h
        · next f hf => cases h; exact hf
        · cases h
    · cases h
  · cases h

/-- **Fidelity of the copied proof.** The product's `Plan.code?_checked` statement, re-derived. -/
theorem product_code?_checked {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    {p : Plan m need} {l : Lowering conv p.chosen} {name : String} {code : Code}
    (h : p.code? l name = .ok code) :
    ∃ program, l.model.toChecked = .ok program ∧
      match code with
      | .rust f => program.toRust? name = .ok f
      | .wgsl f => program.toWgsl? name = .ok f := by
  obtain ⟨program, hc, hf⟩ := genCode_checked (site := p.chosen.site) (model := l.model) h
  exact ⟨program, hc, by cases code <;> exact hf⟩

/-! ## The lowering of an implementation (copy of `Lowering`, another index) -/

/-- `Lowering conv r`, indexed by the implementation's function rather than by a realization. -/
structure ImplLowering (conv : Convention I) (run : I.ρ → I.σ) where
  model : Frontend.Model
  arity : ∀ x, (conv.args x).length = model.params.length
  agrees : ∀ x, conv.read (model.denote (conv.args x)) = run x

def ImplLowering.ofProduct {m : α → Nat} {conv : Convention I} {r : Realization Site m I}
    (l : Lowering conv r) : ImplLowering conv r.impl :=
  ⟨l.model, l.arity, l.agrees⟩

def ImplLowering.toProduct {m : α → Nat} {conv : Convention I} {r : Realization Site m I}
    (l : ImplLowering conv r.impl) : Lowering conv r :=
  ⟨l.model, l.arity, l.agrees⟩

theorem ImplLowering.of_to {m : α → Nat} {conv : Convention I} {r : Realization Site m I}
    (l : ImplLowering conv r.impl) : ImplLowering.ofProduct (ImplLowering.toProduct l) = l := rfl

theorem ImplLowering.to_of {m : α → Nat} {conv : Convention I} {r : Realization Site m I}
    (l : Lowering conv r) : ImplLowering.toProduct (ImplLowering.ofProduct l) = l := rfl

def ImplLowering.ofS1 {m : α → Nat} {conv : Convention I} {c : CandidateRealization Site m I}
    (l : CLowering conv c) : ImplLowering conv c.impl :=
  ⟨l.model, l.arity, l.agrees⟩

def ImplLowering.toS1 {m : α → Nat} {conv : Convention I} {c : CandidateRealization Site m I}
    (l : ImplLowering conv c.impl) : CLowering conv c :=
  ⟨l.model, l.arity, l.agrees⟩

theorem ImplLowering.ofS1_toS1 {m : α → Nat} {conv : Convention I}
    {c : CandidateRealization Site m I} (l : ImplLowering conv c.impl) :
    ImplLowering.ofS1 (ImplLowering.toS1 l) = l := rfl

theorem ImplLowering.toS1_ofS1 {m : α → Nat} {conv : Convention I}
    {c : CandidateRealization Site m I} (l : CLowering conv c) :
    ImplLowering.toS1 (ImplLowering.ofS1 l) = l := rfl

/-- S1's generation is `genCode` too. -/
theorem genCode_eq_S1 {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    (p : CPlan m need) (l : CLowering conv p.chosen) (name : String) :
    p.code? l name = genCode p.chosen.site l.model name := rfl

/-- No lowering of `run` has a model that computes, at one input, something else. -/
theorem no_lowering_of {conv : Convention I} {run g : I.ρ → I.σ} {md : Frontend.Model}
    (hg : ∀ y, conv.read (md.denote (conv.args y)) = g y) (x : I.ρ) (hne : g x ≠ run x) :
    ¬ ∃ l : ImplLowering conv run, l.model = md := by
  rintro ⟨⟨model, _, ag⟩, rfl⟩
  exact hne ((hg x).symm.trans (ag x))

/-! ## G2∘G3 -/

/-- The value of the generated function's syntax tree. -/
def codeEval : Code → List (BitVec 32) → Option (BitVec 32)
  | .rust f, a => f.eval a
  | .wgsl f, a => f.eval a

/-- **G2∘G3.** On every input, the code's syntax tree returns a word on the convention's
arguments, and the word read by the convention is the implementation's result. -/
def Computes (conv : Convention I) (run : I.ρ → I.σ) (code : Code) : Prop :=
  ∀ x, ∃ w, codeEval code (conv.args x) = some w ∧ conv.read w = run x

/-- **The one G2/G3 lemma.** Generated code from a lowering of `run` computes `run`: G2 is the
lowering's `agrees`, G3 the product's `Model.toRust_eval`/`Model.toWgsl_eval`. -/
theorem genCode_computes {conv : Convention I} {run : I.ρ → I.σ} (l : ImplLowering conv run)
    {site : Site} {name : String} {code : Code} (h : genCode site l.model name = .ok code) :
    Computes conv run code := by
  obtain ⟨program, hc, hf⟩ := genCode_checked h
  intro x
  cases code with
  | rust f =>
    exact ⟨_, Frontend.Model.toRust_eval name hc hf (conv.args x) (l.arity x), l.agrees x⟩
  | wgsl f =>
    exact ⟨_, Frontend.Model.toWgsl_eval name hc hf (conv.args x) (l.arity x), l.agrees x⟩

/-- The product route, through the same lemma. -/
theorem product_code?_computes {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface} {p : Plan m need} {l : Lowering conv p.chosen}
    {name : String} {code : Code} (h : p.code? l name = .ok code) :
    Computes conv p.chosen.impl code :=
  genCode_computes (ImplLowering.ofProduct l) (site := p.chosen.site) (name := name) h

/-- S1's route (the previous study's `CPlan`), through the same lemma. -/
theorem S1_code?_computes {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface} {p : CPlan m need} {l : CLowering conv p.chosen}
    {name : String} {code : Code} (h : p.code? l name = .ok code) :
    Computes conv p.chosen.impl code :=
  genCode_computes (ImplLowering.ofS1 l) (site := p.chosen.site) (name := name) h

/-! ## Refusals and the emission step -/

/-- Why code is not returned: the product's refusal, wrapped (its constructors are not restated),
and the four of this connection. -/
inductive TRefusal where
  | product (r : Refusal)
  | subjectMismatch
  | paramsMismatch
  | excluded
  | levelUnmet (want : Level)
  deriving DecidableEq

/-- **The one emission step.** Site, generation, then the subject and the parameter names bound to
the generated code. No level, no evidence, no accuracy. -/
def emit (available : List Site) (site : Site) (model : Frontend.Model) (wantSubject : String)
    (wantParams : List String) (name : String) : Except (List TRefusal) Code :=
  let siteR := if available.contains site then [] else [TRefusal.product (.siteUnavailable site)]
  match genCode site model name with
  | .error r => .error (siteR ++ [.product r])
  | .ok code =>
    let bind := (if wantSubject == subject site code.print then [] else [TRefusal.subjectMismatch]) ++
      (if wantParams == model.params then [] else [TRefusal.paramsMismatch])
    match siteR ++ bind with
    | [] => .ok code
    | rs => .error rs

theorem emit_ok_iff {available : List Site} {site : Site} {model : Frontend.Model}
    {ws : String} {wp : List String} {name : String} {code : Code} :
    emit available site model ws wp name = .ok code ↔
      genCode site model name = .ok code ∧ site ∈ available ∧ ws = subject site code.print ∧
        wp = model.params := by
  unfold emit
  cases hg : genCode site model name with
  | error r => simp
  | ok c =>
    constructor
    · intro h
      by_cases hs : site ∈ available <;> by_cases h1 : ws = subject site c.print <;>
        by_cases h2 : wp = model.params <;> simp_all
    · rintro ⟨hc, hs, h1, h2⟩
      cases hc
      simp [hs, h1, h2]

theorem emit_genCode {available : List Site} {site : Site} {model : Frontend.Model}
    {ws : String} {wp : List String} {name : String} {code : Code}
    (h : emit available site model ws wp name = .ok code) : genCode site model name = .ok code :=
  (emit_ok_iff.1 h).1

/-- **S4.** Emission binds the parameter names: a returned code means they are the model's. -/
theorem emit_ok_params {available : List Site} {site : Site} {model : Frontend.Model}
    {ws : String} {wp : List String} {name : String} {code : Code}
    (h : emit available site model ws wp name = .ok code) : wp = model.params :=
  (emit_ok_iff.1 h).2.2.2

theorem emit_ok_subject {available : List Site} {site : Site} {model : Frontend.Model}
    {ws : String} {wp : List String} {name : String} {code : Code}
    (h : emit available site model ws wp name = .ok code) : ws = subject site code.print :=
  (emit_ok_iff.1 h).2.2.1

/-- **S5.** A positive from a kernel-checked generation and one printer equation. -/
theorem emit_of {available : List Site} {site : Site} {model : Frontend.Model}
    {ws : String} {wp : List String} {name : String} {code : Code}
    (hg : genCode site model name = .ok code) (hs : site ∈ available)
    (hp : ws = subject site code.print) (hw : wp = model.params) :
    emit available site model ws wp name = .ok code :=
  emit_ok_iff.2 ⟨hg, hs, hp, hw⟩

/-- Emitted code computes the lowering's implementation (P2-1). -/
theorem emit_computes {conv : Convention I} {run : I.ρ → I.σ} (l : ImplLowering conv run)
    {available : List Site} {site : Site} {ws : String} {wp : List String} {name : String}
    {code : Code} (h : emit available site l.model ws wp name = .ok code) :
    Computes conv run code :=
  genCode_computes l (emit_genCode h)

/-! ## Selection of the target (copy of the match of `Plan.toRust?`/`Plan.toWgsl?`) -/

def codeRust? : Code → Except (List TRefusal) Rust.U32FnDef
  | .rust f => .ok f
  | .wgsl _ => .error [.product (.siteMismatch .wgsl .rust)]

def codeWgsl? : Code → Except (List TRefusal) Wgsl.U32FnDef
  | .wgsl f => .ok f
  | .rust _ => .error [.product (.siteMismatch .rust .wgsl)]

theorem codeRust?_ok_iff {c : Code} {f : Rust.U32FnDef} : codeRust? c = .ok f ↔ c = .rust f := by
  cases c <;> simp [codeRust?]

theorem codeWgsl?_ok_iff {c : Code} {f : Wgsl.U32FnDef} : codeWgsl? c = .ok f ↔ c = .wgsl f := by
  cases c <;> simp [codeWgsl?]

theorem bind_ok {β : Type} {r : Except (List TRefusal) Code} {g : Code → Except (List TRefusal) β} {b : β}
    (h : r.bind g = .ok b) : ∃ c, r = .ok c ∧ g c = .ok b := by
  cases r with
  | error e => cases h
  | ok c => exact ⟨c, rfl, h⟩

end EvidenceGen
