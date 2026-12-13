import TypedFailureRequest.Request
import FailureOutcomes.Examples
import ModelFrontendModels

/-!
# Instances

`a / b` and `(a / b) / c`, read by the frontend's command `model_frontend` from Lean
definitions, compile for the Rust and WGSL targets of `end-to-end-request` under requirements
that allow `zeroDivisor` (`div_compiles`, `divDiv_compiles`). From `compile_admits` alone:

* the implementation that the artifacts of `a / b` read back is `Certified divReq divDecl` of
  `failure-outcomes` (`div_certified`), for either target;
* where the status AST of `a / b` returns `0`, the divisor is not zero, so the Lean `if` that
  its guard `select(b == 0, 1, b)` denotes is `b` (`div_status_zero`).

The xoshiro128++ output of `model-frontend-models`, which has no division, compiles under a
requirement that allows no failure, and its value text is the text that `end-to-end-request`
compiles for it (`plusPlus_text_eq`, from `compile_noDiv_text`).
-/

namespace TypedFailureRequest

open Evidentc Evidentc.Ir Evidentc.Outcomes ModelFrontend
open EndToEndRequest (Target rustTarget wgslTarget)

def checkedDiv (a b : BitVec 32) : BitVec 32 := a / b

model_frontend divModel from checkedDiv

def checkedDivDiv (a b c : BitVec 32) : BitVec 32 := a / b / c

model_frontend divDivModel from checkedDivDiv

/-- The space of the argument lists of length `k` has the lengths `[k]`. -/
theorem length_lengths (k : Nat) (x : List W) (h : (x.length == k) = true) : x.length ∈ [k] := by
  simpa using h

theorem lengths_length (k : Nat) (n : Nat) (h : n ∈ [k]) :
    ∃ x : List W, (x.length == k) = true ∧ x.length = n :=
  ⟨List.replicate k 0, by simp, by simpa using (List.mem_singleton.1 h).symm⟩

/-- The requirement of `a / b`: two arguments, the failure `zeroDivisor`, success reachable. -/
def divAllowed : Requirement (List W) :=
  ⟨fun x => x.length == 2, [(zeroDivisor, .mathematical)], true⟩

def divDivAllowed : Requirement (List W) :=
  ⟨fun x => x.length == 3, [(zeroDivisor, .mathematical)], true⟩

def divRequest (t : Target) : Request :=
  ⟨divModel, t, "checked_div", .exactBits, divAllowed, [2], length_lengths 2, lengths_length 2⟩

def divDivRequest (t : Target) : Request :=
  ⟨divDivModel, t, "checked_div_div", .exactBits, divDivAllowed, [3], length_lengths 3,
    lengths_length 3⟩

theorem div_compiles :
    (∃ art, compile (divRequest rustTarget) = .ok art) ∧
      ∃ art, compile (divRequest wgslTarget) = .ok art := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem divDiv_compiles :
    (∃ art, compile (divDivRequest rustTarget) = .ok art) ∧
      ∃ art, compile (divDivRequest wgslTarget) = .ok art := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- The checked evaluation of `a / b`. -/
theorem divModel_run (a b : W) :
    divModel.run [a, b] = if b = 0 then .error a else .ok (a / b) := by
  have : divModel.run [a, b] = chk (· / ·) (.ok a) (.ok b) := rfl
  rw [this]
  by_cases hb : b = 0 <;>
    simp [hb, chk, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- The implementation that an artifact of `a / b` reads back, on the pairs of `failure-outcomes`. -/
def divImplOf {t : Target} (art : Artifact t) (x : W × W) : Outcome W W :=
  (art.outcome [x.1, x.2]).getD (.err "" 0)

/-- The outcome that a compiled artifact reads back is the one the declaration admits. -/
theorem outcome_eq {r : Request} {art : Artifact r.target} (h : compile r = .ok art)
    (args : List W) (hl : args.length = r.model.params.length) :
    art.outcome args = some (readback (r.model.run args).status (r.model.run args).word) := by
  obtain ⟨s, v, hs, hv, hadm, -⟩ := (compile_admits h).2 args hl
  simp [Artifact.outcome, hs, hv, ← admits_eq hadm, bind, Option.bind, pure]

/-- **`a / b` is certified by `failure-outcomes`.** For either target, the implementation that
the artifacts read back is `Certified divReq divDecl`: it equals `divImpl`, so the theorem
`div_certified` applies. -/
theorem div_certified {t : Target} {art : Artifact t} (h : compile (divRequest t) = .ok art) :
    Certified FailureOutcomes.Examples.divReq FailureOutcomes.Examples.divDecl (divImplOf art) := by
  have : divImplOf art = FailureOutcomes.Examples.divImpl := by
    funext x
    obtain ⟨a, b⟩ := x
    -- Stated over `t` and `divModel`: `simp` does not match the artifact's target
    -- `(divRequest t).target` against `t` (Lean v4.36.0).
    have ho : art.outcome [a, b] =
        some (readback (divModel.run [a, b]).status (divModel.run [a, b]).word) :=
      outcome_eq h [a, b] rfl
    simp only [divImplOf, ho, Option.getD_some, divModel_run]
    by_cases hb : b = 0#32
    · simp [hb, readback, Res.status, Res.word, FailureOutcomes.Examples.divImpl, zeroDivisor]
    · have hb' : ¬ (b == 0) = true := by simpa using hb
      simp [hb, readback, Res.status, Res.word, FailureOutcomes.Examples.divImpl, hb',
        FailureOutcomes.Examples.eval_div]
  rw [this]
  exact FailureOutcomes.Examples.div_certified

/-- **The guard of `a / b` is paired with the status.** Where the status AST returns `0`, the
divisor is not zero. The second conjunct is the Lean `if` that the guard `select(b == 0, 1, b)`
denotes, not a statement about the AST's `select`. -/
theorem div_status_zero {t : Target} {art : Artifact t} (h : compile (divRequest t) = .ok art)
    (a b : W) (h0 : t.adapter.eval art.statusAst [a, b] = some 0) :
    b ≠ 0 ∧ (if b = 0 then 1 else b) = b := by
  obtain ⟨s, v, hs, -, hadm, -⟩ := (compile_admits h).2 [a, b] rfl
  have hs0 : s = 0 := by
    have hs' : t.adapter.eval art.statusAst [a, b] = some s := hs
    rw [hs'] at h0; exact Option.some.inj h0
  have ho := admits_eq hadm
  rw [hs0, show (divRequest t).model = divModel from rfl, divModel_run] at ho
  by_cases hb : b = 0
  · simp [hb, readback, Res.status] at ho
  · exact ⟨hb, if_neg hb⟩

/-! ## A model with no division -/

/-- The requirement of a model with two arguments that may not fail. -/
def noFailure2 : Requirement (List W) := ⟨fun x => x.length == 2, [], true⟩

def plusPlusRequest (t : Target) : Request :=
  ⟨ModelFrontendModels.plusPlusModel, t, Xoshiro128Output.plusPlusFnName, .exactBits, noFailure2,
    [2], length_lengths 2, lengths_length 2⟩

/-- **No change without failures.** The value text of the xoshiro128++ output is the text that
`end-to-end-request` compiles for it, for both targets. -/
theorem plusPlus_text_eq :
    (∃ art art', compile (plusPlusRequest rustTarget) = .ok art ∧
      EndToEndRequest.compile EndToEndRequest.plusPlusRust = .ok art' ∧
      art.valueText = art'.text) ∧
    ∃ art art', compile (plusPlusRequest wgslTarget) = .ok art ∧
      EndToEndRequest.compile EndToEndRequest.plusPlusWgsl = .ok art' ∧
      art.valueText = art'.text :=
  ⟨⟨_, _, rfl, rfl, compile_noDiv_text (r := plusPlusRequest rustTarget) rfl rfl rfl⟩,
    ⟨_, _, rfl, rfl, compile_noDiv_text (r := plusPlusRequest wgslTarget) rfl rfl rfl⟩⟩

end TypedFailureRequest
