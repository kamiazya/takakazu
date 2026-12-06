import EndToEndRequest
import TypedFailureRequest.Derive

/-!
# A strict compilation request with allowed failures

A `Request` holds what `EndToEndRequest.CompilationRequest` holds (a model of the frontend, a
target of `end-to-end-request`, a function name, a required comparator contract) and the
failures it allows, `allowed : Outcomes.Requirement`. `compile` returns an `Artifact` (a status
program and a value program, their target ASTs and printed texts) or an `Unsupported` reason:

* the guarantee is not implied by the adapter's (`implies` of `end-to-end-request`);
* a failure of the declaration derived from the model (`Model.decl`) is not allowed, by name
  and kind (`failureNotAllowed`, with the input at which it occurs);
* a static obligation of `Outcomes.unmet` is unmet (`unmet`, with their names);
* the declaration does not cover the requested space (`spaceNotCovered`, with a length of the
  space and the number of parameters);
* the frontend refuses the model (`frontend`), or the model has a division and a `let`
  (`fragment`);
* a program does not meet the target pass's precondition (`precondition`, naming the program,
  with the pass's diagnostic and the adapter's issues).

`compile_sound` of `end-to-end-request` is about a `CompilationRequest`, whose model is a
`ModelFrontend.Model`. The value program has a `select`, which the term language does not
have, so it is not a model, and a model that divides by a variable does not pass the IR check.
`compileProgram_sound` is the same composition for an `Ir.Program`: `Target.chain`,
`Pass.Exact.comp` and `Pass.Exact.eval_eq` of `transform-composition`,
`OpenAdapter.toPass_exact`, `implies_sound` and `exactBits_obs_some`.

Theorems:

* `compile_admits`: on every list of arguments of the length of the parameters, both ASTs have
  a value, the outcome they read back (`readback`) is admitted by the derived declaration
  (`Decl.Admits`), a failure it reports is allowed, `Decl.Allowed` holds, and the required
  contract accepts each AST's observation where its program's is expected.
* `compile_paired`: where the status AST returns `0`, the value AST returns the model's
  denotation: the `select` of a divisor changes nothing where success is reported.
* `compile_failureNotAllowed`, `compile_unmet`, `compile_spaceNotCovered`: the typed refusals.
* `covers_iff`, `compile_covers`: the check of the lengths decides `Decl.Covers`, and the
  declaration of what `compile` returns covers the requested space: the domain is not narrowed.
* `compile_noDiv_text`: for a model with no division, the value text is the text that
  `EndToEndRequest.compile` returns.
-/

namespace TypedFailureRequest

open Evidentc Evidentc.Ir Evidentc.Outcomes ModelFrontend TransformComposition
open ConformanceHarness (Contract)
open EndToEndRequest (Target implies adapterGuarantee obs implies_sound exactBits_obs_some)

/-! ## Programs -/

/-- `e`, reading every parameter `p` as `p & 0`, so that rustc's `unused_variables` lint has
nothing to report; the value is `e`'s (`eval_pad`). -/
def pad (ps : List String) (e : Expr) : Expr :=
  ps.foldl (fun acc p => .or acc (.and (.var p) (.lit 0))) e

theorem eval_pad (env : Env) :
    ∀ (ps : List String) (e : Expr), (∀ p ∈ ps, ∃ w, (env.lookup p).map (·.2) = some w) →
      (pad ps e).eval env = e.eval env
  | [], _, _ => rfl
  | p :: ps, e, h => by
    rw [pad, List.foldl_cons, ← pad, eval_pad env ps _ fun q hq => h q (List.mem_cons_of_mem _ hq)]
    obtain ⟨w, hw⟩ := h p (List.mem_cons_self ..)
    cases he : e.eval env <;> simp [Expr.eval, he, hw]

theorem lookup_paramEnv : ∀ (ps : List String) (args : List W), args.length = ps.length →
    ∀ p ∈ ps, ∃ w, ((paramEnv ps args).lookup p).map (·.2) = some w
  | [], _, _, _, h => by simp at h
  | q :: ps, [], hl, _, _ => by simp at hl
  | q :: ps, a :: as, hl, p, hp => by
    simp only [paramEnv, List.zip_cons_cons, List.map_cons, Env.lookup]
    by_cases hq : q = p
    · simp [hq]
    · simp only [hq, if_false]
      exact lookup_paramEnv ps as (by simpa using hl) p ((List.mem_cons.mp hp).resolve_left (Ne.symm hq))

/-- The status program: no statements, the status expression read through `pad`. -/
def statusProgram (ps : List String) (f : Expr) : Program := ⟨ps, [], pad ps f⟩

/-- The diagnostic for a model with a division and a `let`. -/
def fragmentMessage : String :=
  "typed-failure-request: a model with a division is compiled only when its body is one expression"

/-- A target and why a request for it is refused. -/
inductive Unsupported (t : Target) where
  | guarantee (required provided : Contract)
  | failureNotAllowed (name : String) (kind : FailureKind) (witness : List W)
  | unmet (obligations : List String)
  | spaceNotCovered (length parameters : Nat)
  | frontend (diagnostic : String)
  | fragment (diagnostic : String)
  | precondition (program diagnostic : String) (issues : List t.adapter.Issue)

/-- The status and the value programs of a model. -/
def programs (t : Target) (m : Model) : Except (Unsupported t) (Program × Program) :=
  if m.body.hasDiv then
    match _h : m.body with
    | .ret e =>
      if m.params.Nodup then
        .ok (statusProgram m.params (gen m.params e).status, ⟨m.params, [], (gen m.params e).2⟩)
      else .error (.frontend duplicateParamMessage)
    | .let_ .. => .error (.fragment fragmentMessage)
  else
    match m.toProgram with
    | .ok p => .ok (statusProgram m.params (.lit 0), p)
    | .error d => .error (.frontend d)

theorem toProgram_nodup {m : Model} {p : Program} (h : m.toProgram = .ok p) :
    m.params.Nodup ∧ p.params = m.params := by
  unfold Model.toProgram at h
  split at h
  · split at h
    · cases h; exact ⟨by assumption, rfl⟩
    · cases h
  · cases h

theorem eval_statusProgram {ps : List String} {f : Expr} (hn : ps.Nodup) {args : List W}
    (hl : args.length = ps.length) :
    (statusProgram ps f).eval args = f.eval (paramEnv ps args) := by
  simp only [Program.eval, statusProgram, if_pos (And.intro hn hl), execStmts]
  exact eval_pad _ ps f (lookup_paramEnv ps args hl)

/-- **The programs.** The status program returns the status of the checked evaluation and the
value program its word, on every list of arguments of the length of the parameters. -/
theorem programs_eval {t : Target} {m : Model} {s v : Program}
    (h : programs t m = .ok (s, v)) (args : List W) (hl : args.length = m.params.length) :
    s.eval args = some (m.run args).status ∧ v.eval args = some (m.run args).word := by
  unfold programs at h
  split at h
  · split at h
    · next e hb =>
      split at h
      · next hn =>
        cases h
        have hg := gen_holds m.params args _ (agrees_paramEnv _ _ hl) hn rfl e
        have hr : m.run args = e.run args := by simp only [Model.run, hb, Body.run]
        rw [eval_statusProgram hn hl, hr]
        refine ⟨hg.1, ?_⟩
        simp only [Program.eval, if_pos (And.intro hn hl), execStmts]
        exact hg.2
      · cases h
    · cases h
  · next hd =>
    split at h
    · next p hp =>
      cases h
      obtain ⟨hn, -⟩ := toProgram_nodup hp
      have hr := body_run_noDiv m.body args (by simpa using hd)
      simp only [Model.run, hr, Res.status, Res.word]
      exact ⟨by rw [eval_statusProgram hn hl]; rfl, Model.toProgram_eval hp args hl⟩
    · cases h

/-! ## A program through a target -/

/-- The route of the target followed by its adapter, where the program meets the pass's
precondition. -/
def compileProgram (t : Target) (role name : String) (p : Program) :
    Except (Unsupported t) t.adapter.Ast :=
  haveI := t.decPre
  if t.pass.pre p then .ok ((t.chain name).run p)
  else .error (.precondition role t.preMessage (t.adapter.issues p))

/-- **Soundness for a program.** The AST of a program that meets the pass's precondition
returns what the program returns, and a contract that exact bits imply accepts its observation
where the program's is expected. The composition of `compile_sound`, for an `Ir.Program`. -/
theorem compileProgram_sound {t : Target} {name : String} {p : Program} (hpre : t.pass.pre p)
    {g : Contract} (hg : implies adapterGuarantee g = true) (args : List W) :
    t.adapter.eval ((t.chain name).run p) args = p.eval args ∧
      ∀ w, p.eval args = some w →
        g.accepts (obs (some w)) (obs (t.adapter.eval ((t.chain name).run p) args)) = true := by
  have he : t.adapter.eval ((t.chain name).run p) args = p.eval args :=
    (t.exact.comp (t.adapter.toPass_exact name) t.bridge).eval_eq (P := t.chain name) hpre args
  refine ⟨he, fun w hw => ?_⟩
  rw [he, hw]
  exact implies_sound hg (exactBits_obs_some _)

/-! ## Requests -/

structure Request where
  model : Model
  target : Target
  /-- The name of the value function; the status function is `statusName name`. -/
  name : String
  guarantee : Contract
  /-- The failures the caller allows, by name and kind, whether success must be reachable, and
  the input space it needs. -/
  allowed : Requirement (List W)
  /-- The lengths of the argument lists of `allowed.space`, by which `compile` decides
  `Decl.Covers` (`covers_iff`): the space itself is a predicate on every list. -/
  lengths : List Nat
  space_lengths : ∀ x, allowed.space x = true → x.length ∈ lengths
  lengths_space : ∀ n ∈ lengths, ∃ x, allowed.space x = true ∧ x.length = n

def statusName (name : String) : String := name ++ "_status"

structure Artifact (t : Target) where
  status : Program
  value : Program
  statusAst : t.adapter.Ast
  valueAst : t.adapter.Ast
  statusText : String
  valueText : String

/-- Both programs through the target. -/
def assemble (t : Target) (name : String) (s v : Program) : Except (Unsupported t) (Artifact t) :=
  match compileProgram t "status" (statusName name) s, compileProgram t "value" name v with
  | .ok sa, .ok va => .ok ⟨s, v, sa, va, t.adapter.print sa, t.adapter.print va⟩
  | .error u, _ => .error u
  | _, .error u => .error u

/-- The first failure of `d` that `req` does not allow, by name and kind. -/
def firstNotAllowed (req : Requirement (List W)) (d : Decl (List W) W W) :
    Option (FailureCase (List W) W) :=
  d.failures.find? fun c => !req.failures.contains (c.name, c.kind)

/-- The first length of the requested space that is not the number of the model's parameters. -/
def firstUncovered (r : Request) : Option Nat :=
  r.lengths.find? (· != r.model.params.length)

/-- **The check decides coverage.** The declaration derived from the model covers the requested
space exactly when every length of the space is the number of the model's parameters. -/
theorem covers_iff (r : Request) : r.model.decl.Covers r.allowed ↔ firstUncovered r = none := by
  constructor
  · intro hc
    refine List.find?_eq_none.2 fun n hn => ?_
    obtain ⟨x, hx, rfl⟩ := r.lengths_space n hn
    have := hc x hx
    simp only [Model.decl] at this
    simpa using this
  · intro h x hx
    have := List.find?_eq_none.1 h _ (r.space_lengths x hx)
    simp only [Model.decl]
    simpa using this

/-- Strict compilation with allowed failures: an artifact, or the reason it is refused. -/
def compile (r : Request) : Except (Unsupported r.target) (Artifact r.target) :=
  if implies adapterGuarantee r.guarantee then
    match firstNotAllowed r.allowed r.model.decl with
    | some c => .error (.failureNotAllowed c.name c.kind c.witness)
    | none =>
      if unmet r.allowed r.model.decl = [] then
        match firstUncovered r with
        | some n => .error (.spaceNotCovered n r.model.params.length)
        | none =>
          match programs r.target r.model with
          | .ok (s, v) => assemble r.target r.name s v
          | .error u => .error u
      else .error (.unmet (unmet r.allowed r.model.decl))
  else .error (.guarantee r.guarantee adapterGuarantee)

/-- The outcome that the two ASTs read back on `args`. -/
def Artifact.outcome {t : Target} (a : Artifact t) (args : List W) : Option (Outcome W W) := do
  pure (readback (← t.adapter.eval a.statusAst args) (← t.adapter.eval a.valueAst args))

theorem compileProgram_ok {t : Target} {role name : String} {p : Program} {a : t.adapter.Ast}
    (h : compileProgram t role name p = .ok a) : t.pass.pre p ∧ a = (t.chain name).run p := by
  unfold compileProgram at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem assemble_ok {t : Target} {name : String} {s v : Program} {art : Artifact t}
    (h : assemble t name s v = .ok art) :
    art.status = s ∧ art.value = v ∧ t.pass.pre s ∧ t.pass.pre v ∧
      art.statusAst = (t.chain (statusName name)).run s ∧ art.valueAst = (t.chain name).run v ∧
      art.statusText = t.adapter.print art.statusAst ∧ art.valueText = t.adapter.print art.valueAst := by
  unfold assemble at h
  split at h
  · next sa va hs hv =>
    cases h
    obtain ⟨hs1, rfl⟩ := compileProgram_ok hs
    obtain ⟨hv1, rfl⟩ := compileProgram_ok hv
    exact ⟨rfl, rfl, hs1, hv1, rfl, rfl, rfl, rfl⟩
  · cases h
  · cases h

theorem compile_ok_inv {r : Request} {art : Artifact r.target} (h : compile r = .ok art) :
    implies adapterGuarantee r.guarantee = true ∧ firstNotAllowed r.allowed r.model.decl = none ∧
      unmet r.allowed r.model.decl = [] ∧ firstUncovered r = none ∧
      programs r.target r.model = .ok (art.status, art.value) ∧
      assemble r.target r.name art.status art.value = .ok art := by
  unfold compile at h
  split at h
  · next hg =>
    split at h
    · cases h
    · next hf =>
      split at h
      · next hu =>
        split at h
        · cases h
        · next hc =>
          split at h
          · next s v hp =>
            obtain ⟨rfl, rfl, -⟩ := assemble_ok h
            exact ⟨hg, hf, hu, hc, hp, h⟩
          · cases h
      · cases h
  · cases h

/-- **The domain is not narrowed.** The declaration derived from the model of what `compile`
returns covers the requested space (`Decl.Covers`), so `compile_admits` speaks of every input of
that space. -/
theorem compile_covers {r : Request} {art : Artifact r.target} (h : compile r = .ok art) :
    r.model.decl.Covers r.allowed :=
  (covers_iff r).2 (compile_ok_inv h).2.2.2.1

/-- **Soundness.** What `compile` returns reads back, on every list of arguments of the length of
the parameters, an outcome that the declaration derived from the model admits, whose failure is
allowed; the declared failures are exactly the allowed ones; and the required contract accepts
each AST's observation where its program's is expected. -/
theorem compile_admits {r : Request} {art : Artifact r.target} (h : compile r = .ok art) :
    r.model.decl.Allowed r.allowed ∧
    ∀ args : List W, args.length = r.model.params.length →
      ∃ s v, r.target.adapter.eval art.statusAst args = some s ∧
        r.target.adapter.eval art.valueAst args = some v ∧
        r.model.decl.Admits args (readback s v) ∧
        (∀ n e, readback s v = .err n e → ∃ k, (n, k) ∈ r.allowed.failures) ∧
        r.guarantee.accepts (obs (some s)) (obs (r.target.adapter.eval art.statusAst args)) = true ∧
        r.guarantee.accepts (obs (some v)) (obs (r.target.adapter.eval art.valueAst args)) = true := by
  obtain ⟨hg, hf, hu, -, hp, ha⟩ := compile_ok_inv h
  obtain ⟨-, -, hs, hv, hsa, hva, -⟩ := assemble_ok ha
  refine ⟨?_, fun args hl => ?_⟩
  · obtain ⟨-, hall, hreq, -⟩ :=
      staticCheck_parts ((staticCheck_eq_true_iff_unmet_eq_nil _ _).2 hu)
    intro q
    exact ⟨fun hq => List.contains_iff_mem.1 (List.all_eq_true.1 hall q hq),
      fun hq => List.contains_iff_mem.1 (List.all_eq_true.1 hreq q hq)⟩
  obtain ⟨hse, hve⟩ := programs_eval hp args hl
  have cs := compileProgram_sound (name := statusName r.name) hs hg args
  have cv := compileProgram_sound (name := r.name) hv hg args
  rw [← hsa] at cs
  rw [← hva] at cv
  refine ⟨_, _, cs.1.trans hse, cv.1.trans hve, admits_run r.model args, ?_, cs.2 _ hse, cv.2 _ hve⟩
  intro n e he
  cases hr : r.model.run args with
  | ok w => simp [readback, hr, Res.status] at he
  | error p =>
    have hd := hasDiv_of_error hr
    simp only [readback, hr, Res.status, Res.word] at he
    simp at he
    obtain ⟨rfl, -⟩ := he
    have hnone := List.find?_eq_none.1 hf
    have hc : (⟨zeroDivisor, .mathematical, fun x => (r.model.run x).status == 1,
        fun x => (r.model.run x).word, r.model.failWitness⟩ : FailureCase (List W) W) ∈
        r.model.decl.failures := by simp [Model.decl, hd]
    have := hnone _ hc
    simp only [Bool.not_eq_true', Bool.not_eq_false] at this
    exact ⟨_, List.contains_iff_mem.1 (by simpa using this)⟩

/-- **The select is paired with the status.** Where the status AST of what `compile` returns
reports success, the value AST returns the model's denotation: the guard of every divisor
chooses the divisor itself. -/
theorem compile_paired {r : Request} {art : Artifact r.target} (h : compile r = .ok art)
    (args : List W) (hl : args.length = r.model.params.length)
    (h0 : r.target.adapter.eval art.statusAst args = some 0) :
    r.target.adapter.eval art.valueAst args = some (r.model.denote args) := by
  obtain ⟨-, -, -, -, hp, ha⟩ := compile_ok_inv h
  obtain ⟨-, -, hs, hv, hsa, hva, -⟩ := assemble_ok ha
  obtain ⟨hse, hve⟩ := programs_eval hp args hl
  have cs := (compileProgram_sound (name := statusName r.name) hs (g := .exactBits) rfl args).1
  have cv := (compileProgram_sound (name := r.name) hv (g := .exactBits) rfl args).1
  rw [← hsa] at cs
  rw [← hva] at cv
  rw [cs, hse] at h0
  rw [cv, hve]
  cases hr : r.model.run args with
  | ok w => simp [Res.word, body_run_ok r.model.body args hr, Model.denote]
  | error p => simp [hr, Res.status] at h0

/-- **Typed refusal.** A failure of the derived declaration that the requirement does not allow
is refused with its name, kind and witness. -/
theorem compile_failureNotAllowed {r : Request} {c : FailureCase (List W) W}
    (hg : implies adapterGuarantee r.guarantee = true)
    (hc : firstNotAllowed r.allowed r.model.decl = some c) :
    compile r = .error (.failureNotAllowed c.name c.kind c.witness) := by
  simp [compile, hg, hc]

/-- An unmet static obligation is refused with the names of the unmet ones. -/
theorem compile_unmet {r : Request} (hg : implies adapterGuarantee r.guarantee = true)
    (hc : firstNotAllowed r.allowed r.model.decl = none) (hu : unmet r.allowed r.model.decl ≠ []) :
    compile r = .error (.unmet (unmet r.allowed r.model.decl)) := by
  simp [compile, hg, hc, hu]

/-- **Typed refusal of a narrower domain.** A length of the requested space that is not the
number of the model's parameters is refused with that length, and the declaration does not cover
the space. -/
theorem compile_spaceNotCovered {r : Request} {n : Nat}
    (hg : implies adapterGuarantee r.guarantee = true)
    (hc : firstNotAllowed r.allowed r.model.decl = none) (hu : unmet r.allowed r.model.decl = [])
    (hn : firstUncovered r = some n) :
    compile r = .error (.spaceNotCovered n r.model.params.length) ∧
      ¬ r.model.decl.Covers r.allowed := by
  refine ⟨by simp [compile, hg, hc, hu, hn], fun hcov => ?_⟩
  rw [covers_iff, hn] at hcov
  cases hcov

/-- **No change without failures.** For a model with no division, the value text is the text
that `EndToEndRequest.compile` returns for the same model, target, name and guarantee. -/
theorem compile_noDiv_text {r : Request} {art : Artifact r.target} (hd : r.model.body.hasDiv = false)
    (h : compile r = .ok art) {art' : EndToEndRequest.CompiledArtifact r.target}
    (h' : EndToEndRequest.compile ⟨r.model, r.target, r.name, r.guarantee⟩ = .ok art') :
    art.valueText = art'.text := by
  obtain ⟨-, -, -, -, hp, ha⟩ := compile_ok_inv h
  obtain ⟨-, -, -, -, -, hva, -, hvt⟩ := assemble_ok ha
  obtain ⟨-, hp', -, hast, htext, -⟩ := EndToEndRequest.compile_ok_inv h'
  simp only [programs, hd, Bool.false_eq_true, if_false, hp', Except.ok.injEq,
    Prod.mk.injEq] at hp
  rw [hvt, hva, ← hp.2, htext, hast]

end TypedFailureRequest
