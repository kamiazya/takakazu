import ModelFrontend
import TargetCapabilities.Open
import TransformComposition.Program
import ConformanceHarness.Contract

/-!
# A strict compilation request

A `CompilationRequest` names a model (`ModelFrontend.Model`, as the frontend of
`model-frontend` reads it from a Lean definition), a `Target`, the name of the function to emit
and the guarantee the caller requires, a comparator contract of `conformance-harness`
(`ConformanceHarness.Contract`). `compile` returns a `CompiledArtifact` (the IR program, the
program after the target's pass, the target AST and its printed text) or an `Unsupported` reason, and nothing else: it never picks
another target, a weaker guarantee or a changed program.

A `Target` is an open adapter of `target-capabilities` (`OpenAdapter`: its own legality and
issues, a lowering, an AST semantics, a printer and the obligation `sound`) with its route: a
pass from the IR to the IR (`TransformComposition.Pass`), exact, with a decidable precondition
and the diagnostic for a program that does not meet it, and the proof `bridge` that what the
pass establishes is the adapter's legality. The adapter is itself a pass (`OpenAdapter.toPass`),
whose soundness is `OpenAdapter.sound`, and the route followed by the adapter is
`Pass.comp` of the two (`Target.chain`); the bridge is its one proof obligation.

What an open adapter provides is exact: `OpenAdapter.sound` is equality of values, so its
guarantee is `exactBits` (`adapterGuarantee`). `OpenAdapter.offers` is not consulted:
`adapterGuarantee` follows from `sound`, which every open adapter keeps, and `rustOpenAdapter`
and `wgslOpenAdapter` offer `exact` (`openAdapters_offer`). A request is accepted for a required
contract only when `implies adapterGuarantee` holds of it, an order on contracts proven against
`Contract.accepts` (`implies_sound`): exact bits imply exact bits and equality up to NaN; a
tolerance in ulps is not implied, since it rejects NaN words that exact bits accept; a declared
failure is implied by nothing but itself.

Theorems:

* `compile_sound`: what `compile` returns evaluates to the model's denotation on every list of
  arguments of the length of the parameters, the required contract accepts its observation
  where the model's is expected, and its text is the adapter's printer applied to it. By
  `Model.toProgram_eval`, `Pass.Exact.comp`, `Pass.Exact.eval_eq`, `OpenAdapter.sound` (in
  `OpenAdapter.toPass`) and `implies_sound`; nothing about a model.
* `compile_guarantee_unsupported`: a guarantee that the adapter's does not imply is refused.
* `compile_illegal_unsupported`: a model whose program, after the pass, is not legal for the
  adapter is refused.
* `compile_frontend_unsupported`: a model that the frontend's translation refuses is refused
  with its diagnostic.
* `compile_ok`: a request whose guarantee is implied, whose model the frontend translates and
  whose program meets the pass's precondition compiles, to the chain's output.

Searched for an order on comparator contracts in `conformance-harness` (only the lemmas
`accepts_exactBits_nanEqual`, `withinUlps_mono`, `wordsAgree_mono`) and in
`target-capabilities` (`Relation.satisfies`, the inclusion of the sets of binary32 results its
own vocabulary of relations accepts); neither is an order on `Contract`, so `implies` is defined
here.
-/

namespace EndToEndRequest

open Evidentc ModelFrontend TargetCapabilities TransformComposition ConformanceHarness

/-! ## Guarantees -/

/-- What the contract `c` accepts, `d` accepts too. -/
def implies : Contract → Contract → Bool
  | .exactBits, .exactBits => true
  | .exactBits, .nanEqual => true
  | .nanEqual, .nanEqual => true
  | .ulps k, .ulps k' => decide (k ≤ k')
  | .declaredFailure, .declaredFailure => true
  | _, _ => false

/-- The order is sound for `Contract.accepts`. -/
theorem implies_sound {c d : Contract} (h : implies c d = true) {want got : Obs}
    (hc : c.accepts want got = true) : d.accepts want got = true := by
  cases c <;> cases d <;> simp only [implies, Bool.false_eq_true] at h
  · exact hc
  · exact accepts_exactBits_nanEqual hc
  · exact hc
  · rename_i k k'
    cases want <;> cases got <;> simp only [Contract.accepts, Bool.false_eq_true] at hc ⊢
    exact wordsAgree_mono (fun a b hab => withinUlps_mono (of_decide_eq_true h) hab) hc
  · exact hc

/-- The guarantee of every open adapter: `OpenAdapter.sound` is equality of values. -/
def adapterGuarantee : Contract := .exactBits

/-- The observation of a value of the `u32` family: one word, or a failure for no value. -/
def obs : Option (BitVec 32) → Obs
  | some w => .value [UInt32.ofBitVec w]
  | none => .failure

theorem exactBits_obs_some (w : BitVec 32) :
    Contract.exactBits.accepts (obs (some w)) (obs (some w)) = true := by
  simp [obs, Contract.accepts, wordsAgree, Contract.word]

/-! ## Targets -/

/-- The AST of an open adapter as a language. -/
abbrev astLang (a : OpenAdapter) : Lang (List (BitVec 32)) (Option (BitVec 32)) :=
  ⟨a.Ast, a.eval⟩

/-- An open adapter as an exact pass from the IR: its precondition is its legality, its
soundness is `OpenAdapter.sound`. -/
def _root_.TargetCapabilities.OpenAdapter.toPass (a : OpenAdapter) (name : String) :
    Pass irU32 (astLang a) :=
  Pass.exact (a.lower name) (fun p => a.legal p = true) (fun _ => True)
    (fun p h x => a.sound name p h x) (fun _ _ => trivial)

theorem _root_.TargetCapabilities.OpenAdapter.toPass_exact (a : OpenAdapter) (name : String) :
    (a.toPass name).Exact :=
  Pass.exact_exact _ _ _ _ _

/-- A target: an open adapter and the route to it. -/
structure Target where
  adapter : OpenAdapter
  /-- The pass that runs before the adapter. -/
  pass : Pass irU32 irU32
  exact : pass.Exact
  decPre : DecidablePred pass.pre
  /-- The diagnostic for a program that does not meet the pass's precondition. -/
  preMessage : String
  /-- What the pass establishes is the adapter's legality. -/
  bridge : ∀ q, pass.post q → adapter.legal q = true

/-- The route followed by the adapter. -/
def Target.chain (t : Target) (name : String) : Pass irU32 (astLang t.adapter) :=
  t.pass.comp (t.adapter.toPass name) t.bridge

/-! ## Requests and their compilation -/

structure CompilationRequest where
  model : Model
  target : Target
  /-- The name of the emitted function. -/
  name : String
  /-- The guarantee the caller requires of the emitted function against the model. -/
  guarantee : Contract

/-- What a successful compilation returns. -/
structure CompiledArtifact (t : Target) where
  /-- The IR program that the frontend generated. -/
  program : Ir.Program
  /-- The program after the target's pass, which the adapter lowers. -/
  optimized : Ir.Program
  ast : t.adapter.Ast
  /-- The adapter's printer applied to `ast`. -/
  text : String

/-- Why a request is refused. -/
inductive Unsupported (t : Target) where
  /-- The required guarantee is not implied by the adapter's. -/
  | guarantee (required provided : Contract)
  /-- The frontend's translation refuses the model, with its diagnostic. -/
  | frontend (diagnostic : String)
  /-- The program does not meet the pass's precondition: its diagnostic, and the adapter's own
  issues of the program. -/
  | precondition (diagnostic : String) (issues : List t.adapter.Issue)

/-- Strict compilation: an artifact, or the reason it is refused. -/
def compile (r : CompilationRequest) :
    Except (Unsupported r.target) (CompiledArtifact r.target) :=
  if implies adapterGuarantee r.guarantee then
    match r.model.toProgram with
    | .error d => .error (.frontend d)
    | .ok p =>
      haveI := r.target.decPre
      if r.target.pass.pre p then
        let ast := (r.target.chain r.name).run p
        .ok ⟨p, r.target.pass.run p, ast, r.target.adapter.print ast⟩
      else .error (.precondition r.target.preMessage (r.target.adapter.issues p))
  else .error (.guarantee r.guarantee adapterGuarantee)

/-- What `compile` returns comes from a translated program that meets the pass's precondition,
under a guarantee that the adapter's implies. -/
theorem compile_ok_inv {r : CompilationRequest} {art : CompiledArtifact r.target}
    (h : compile r = .ok art) :
    implies adapterGuarantee r.guarantee = true ∧ r.model.toProgram = .ok art.program ∧
      r.target.pass.pre art.program ∧ art.ast = (r.target.chain r.name).run art.program ∧
      art.text = r.target.adapter.print art.ast ∧ art.optimized = r.target.pass.run art.program := by
  unfold compile at h
  split at h
  · next hg =>
    split at h
    · cases h
    · next p hp =>
      split at h
      · next hpre =>
        cases h
        exact ⟨hg, hp, hpre, rfl, rfl, rfl⟩
      · cases h
  · cases h

/-- **Soundness.** What `compile` returns evaluates to the model's denotation on every list of
arguments of the length of its parameters, the required contract accepts its observation where
the model's is expected, and its text is the printer applied to it. -/
theorem compile_sound {r : CompilationRequest} {art : CompiledArtifact r.target}
    (h : compile r = .ok art) :
    (∀ args : List (BitVec 32), args.length = r.model.params.length →
      r.target.adapter.eval art.ast args = some (r.model.denote args) ∧
      r.guarantee.accepts (obs (some (r.model.denote args)))
        (obs (r.target.adapter.eval art.ast args)) = true) ∧
      art.text = r.target.adapter.print art.ast := by
  obtain ⟨hg, hp, hpre, hast, htext, -⟩ := compile_ok_inv h
  refine ⟨fun args hl => ?_, htext⟩
  have he : r.target.adapter.eval art.ast args = some (r.model.denote args) := by
    rw [hast]
    exact ((r.target.exact.comp (r.target.adapter.toPass_exact r.name) r.target.bridge).eval_eq
      (P := r.target.chain r.name) hpre args).trans (Model.toProgram_eval hp args hl)
  refine ⟨he, ?_⟩
  rw [he]
  exact implies_sound hg (exactBits_obs_some _)

/-- **Refusal of the guarantee.** A guarantee that the adapter's does not imply is refused, with
both. -/
theorem compile_guarantee_unsupported {r : CompilationRequest}
    (h : implies adapterGuarantee r.guarantee = false) :
    compile r = .error (.guarantee r.guarantee adapterGuarantee) := by
  simp [compile, h]

/-- **Refusal of an illegal program.** If the program of the model, after the pass, is not
legal for the adapter, `compile` refuses the request. -/
theorem compile_illegal_unsupported {r : CompilationRequest} {p : Ir.Program}
    (hp : r.model.toProgram = .ok p) (hl : r.target.adapter.legal (r.target.pass.run p) = false) :
    ∃ u, compile r = .error u := by
  cases hc : compile r with
  | error u => exact ⟨u, rfl⟩
  | ok art =>
    obtain ⟨_, hp', hpre, _⟩ := compile_ok_inv hc
    rw [hp] at hp'
    cases hp'
    have := r.target.bridge _ (r.target.pass.establishes _ hpre)
    rw [hl] at this
    exact absurd this Bool.false_ne_true

/-- **Refusal by the frontend.** A model that the frontend's translation refuses is refused with
its diagnostic, whatever the target. -/
theorem compile_frontend_unsupported {r : CompilationRequest} {d : String}
    (hg : implies adapterGuarantee r.guarantee = true) (hp : r.model.toProgram = .error d) :
    compile r = .error (.frontend d) := by
  simp [compile, hg, hp]

/-- A request whose guarantee is implied, whose model is translated and whose program meets the
pass's precondition compiles to the chain's output. -/
theorem compile_ok {r : CompilationRequest} {p : Ir.Program}
    (hg : implies adapterGuarantee r.guarantee = true) (hp : r.model.toProgram = .ok p)
    (hpre : r.target.pass.pre p) :
    compile r = .ok ⟨p, r.target.pass.run p, (r.target.chain r.name).run p,
      r.target.adapter.print ((r.target.chain r.name).run p)⟩ := by
  haveI := r.target.decPre
  simp only [compile, hg, if_true, hp]
  rw [if_pos hpre]

/-- Two compiled requests of one model, for any two targets, agree on every list of arguments of
the length of its parameters: both return the model's denotation. Agreement says nothing about
whether the model is the intended one. -/
theorem compile_agree {r₁ r₂ : CompilationRequest} (hm : r₁.model = r₂.model)
    {a₁ : CompiledArtifact r₁.target} {a₂ : CompiledArtifact r₂.target}
    (h₁ : compile r₁ = .ok a₁) (h₂ : compile r₂ = .ok a₂) (args : List (BitVec 32))
    (hl : args.length = r₁.model.params.length) :
    r₁.target.adapter.eval a₁.ast args = r₂.target.adapter.eval a₂.ast args := by
  rw [((compile_sound h₁).1 args hl).1, ((compile_sound h₂).1 args (hm ▸ hl)).1, hm]


end EndToEndRequest
