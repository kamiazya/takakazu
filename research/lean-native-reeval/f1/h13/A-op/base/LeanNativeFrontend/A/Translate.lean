import LeanNativeFrontend.A.Term
import Evidentc.Frontend.Translate

/-!
# A: the translation to the shared `u32` IR

A copy of `Evidentc.Frontend.Translate` for the term language of `A.Term`. The tags are erased:
every tag of an operation is realized by the IR operation of the same name. `addAssoc` is
written `a + (b + c)`, and `Exp.toIr_eval` uses its witness for that case. The environment
lemmas (`Agrees`, `lookup_agrees`, `agrees_paramEnv`) and the diagnostics are reused, not copied.
-/

namespace LeanNativeFrontend.A

open Evidentc
open Evidentc.Frontend (Agrees lookup_agrees agrees_paramEnv boundTwiceMessage
  duplicateParamMessage)

def Exp.toIr {n : Nat} (names : List String) : Exp n → Ir.Expr
  | .var i _ => .var (names.getD i "")
  | .lit v => .lit v
  | .xor _ a b => .xor (a.toIr names) (b.toIr names)
  | .and _ a b => .and (a.toIr names) (b.toIr names)
  | .or _ a b => .or (a.toIr names) (b.toIr names)
  | .not a => .not (a.toIr names)
  | .add _ a b => .add (a.toIr names) (b.toIr names)
  | .sub _ a b => .sub (a.toIr names) (b.toIr names)
  | .mul _ a b => .mul (a.toIr names) (b.toIr names)
  | .div _ a b => .div (a.toIr names) (b.toIr names)
  | .rem _ a b => .rem (a.toIr names) (b.toIr names)
  | .shl a k => .shl (a.toIr names) k
  | .shr a k => .shr (a.toIr names) k
  | .rotl a k => .rotl (a.toIr names) k
  | .shlBy a b => .shlBy (a.toIr names) (b.toIr names)
  | .shrBy a b => .shrBy (a.toIr names) (b.toIr names)
  | .addAssoc _ _ a b c => .add (a.toIr names) (.add (b.toIr names) (c.toIr names))
  | .select a b t f => .select .lt (a.toIr names) (b.toIr names) (t.toIr names) (f.toIr names)
  | .selectEq a b t f => .select .eq (a.toIr names) (b.toIr names) (t.toIr names) (f.toIr names)

def Body.toIr {n : Nat} (names : List String) : Body n → Except String (List Ir.Stmt × Ir.Expr)
  | .ret e => .ok ([], e.toIr names)
  | .let_ x e rest =>
    if names.contains x then .error (boundTwiceMessage x)
    else match rest.toIr (x :: names) with
      | .ok (ss, r) => .ok (.decl x (e.toIr names) :: ss, r)
      | .error msg => .error msg

def Model.toProgram (m : Model) : Except String Ir.Program :=
  if m.params.Nodup then
    match m.body.toIr m.params with
    | .ok (ss, r) => .ok { params := m.params, body := ss, result := r }
    | .error msg => .error msg
  else .error duplicateParamMessage

def Model.toChecked (m : Model) : Except String Ir.Program :=
  match m.toProgram with
  | .ok p => if p.checked then .ok p else .error Ir.Program.uncheckedMessage
  | .error msg => .error msg

/-! ## Correctness -/

theorem Exp.toIr_eval {n : Nat} (names : List String) (ρ : List (BitVec 32)) (env : Ir.Env)
    (ha : Agrees names ρ env) (hn : names.Nodup) (hl : names.length = n) :
    ∀ e : Exp n, (e.toIr names).eval env = some (e.denote ρ)
  | .var i hi => by
    simp only [Exp.toIr, Ir.Expr.eval, Exp.denote]
    exact lookup_agrees names ρ env i ha hn (hl ▸ hi)
  | .lit _ => rfl
  | .xor _ a b | .and _ a b | .or _ a b | .add _ a b | .sub _ a b | .mul _ a b | .div _ a b
  | .rem _ a b => by
    simp [Exp.toIr, Ir.Expr.eval, Exp.denote, Exp.toIr_eval names ρ env ha hn hl a,
      Exp.toIr_eval names ρ env ha hn hl b]
  | .not a | .shl a _ | .shr a _ | .rotl a _ => by
    simp [Exp.toIr, Ir.Expr.eval, Exp.denote, Exp.toIr_eval names ρ env ha hn hl a]
  | .shlBy a b => by
    simp [Exp.toIr, Ir.Expr.eval, Exp.denote, Exp.toIr_eval names ρ env ha hn hl a,
      Exp.toIr_eval names ρ env ha hn hl b, BitVec.shiftLeft_eq']
  | .shrBy a b => by
    simp [Exp.toIr, Ir.Expr.eval, Exp.denote, Exp.toIr_eval names ρ env ha hn hl a,
      Exp.toIr_eval names ρ env ha hn hl b, BitVec.ushiftRight_eq']
  | .addAssoc _ w a b c => by
    simp only [Exp.toIr, Ir.Expr.eval, Exp.denote, Exp.toIr_eval names ρ env ha hn hl a,
      Exp.toIr_eval names ρ env ha hn hl b, Exp.toIr_eval names ρ env ha hn hl c,
      Option.pure_def]
    exact congrArg some (w.assoc _ _ _).symm
  | .select a b t f => by
    simp [Exp.toIr, Ir.Expr.eval, Exp.denote, Exp.toIr_eval names ρ env ha hn hl a,
      Exp.toIr_eval names ρ env ha hn hl b, Exp.toIr_eval names ρ env ha hn hl t,
      Exp.toIr_eval names ρ env ha hn hl f, Ir.CmpOp.apply, BitVec.ult_iff_lt]
  | .selectEq a b t f => by
    simp [Exp.toIr, Ir.Expr.eval, Exp.denote, Exp.toIr_eval names ρ env ha hn hl a,
      Exp.toIr_eval names ρ env ha hn hl b, Exp.toIr_eval names ρ env ha hn hl t,
      Exp.toIr_eval names ρ env ha hn hl f, Ir.CmpOp.apply]

theorem Body.toIr_eval {n : Nat} :
    ∀ (b : Body n) (names : List String) (ρ : List (BitVec 32)) (env : Ir.Env)
      (ss : List Ir.Stmt) (r : Ir.Expr),
      b.toIr names = .ok (ss, r) → Agrees names ρ env → names.Nodup → names.length = n →
      (Ir.execStmts env ss).bind r.eval = some (b.denote ρ)
  | .ret e, names, ρ, env, ss, r, h, ha, hn, hl => by
    simp only [Body.toIr, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [Ir.execStmts, Body.denote] using Exp.toIr_eval names ρ env ha hn hl e
  | .let_ x e rest, names, ρ, env, ss, r, h, ha, hn, hl => by
    simp only [Body.toIr] at h
    split at h
    · cases h
    · next hx =>
      split at h
      · next ss' r' hrest =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv := Exp.toIr_eval names ρ env ha hn hl e
        have ha' : Agrees (x :: names) (e.denote ρ :: ρ) ((x, true, e.denote ρ) :: env) :=
          ⟨by simp [ha.1], by simp [ha.2]⟩
        have hn' : (x :: names).Nodup := List.nodup_cons.mpr ⟨by simpa using hx, hn⟩
        have ih := Body.toIr_eval rest (x :: names) (e.denote ρ :: ρ) _ ss' r' hrest ha' hn'
          (by simp [hl])
        simp only [Ir.execStmts, Ir.Stmt.exec, hv, Body.denote]
        exact ih
      · cases h

theorem Model.toProgram_eval {m : Model} {p : Ir.Program} (h : m.toProgram = .ok p)
    (args : List (BitVec 32)) (hl : args.length = m.params.length) :
    p.eval args = some (m.denote args) := by
  unfold Model.toProgram at h
  split at h
  · next hn =>
    split at h
    · next ss r hb =>
      cases h
      simp only [Ir.Program.eval, hn, hl, and_self, ↓reduceIte]
      exact Body.toIr_eval m.body m.params args _ ss r hb (agrees_paramEnv _ _ hl) hn rfl
    · cases h
  · cases h

theorem Model.toChecked_toProgram {m : Model} {p : Ir.Program} (h : m.toChecked = .ok p) :
    m.toProgram = .ok p ∧ p.checked = true := by
  unfold Model.toChecked at h
  split at h
  · next p' hp =>
    split at h
    · next hc => cases h; exact ⟨hp, hc⟩
    · cases h
  · cases h

theorem Model.toChecked_of_not_checked {m : Model} {p : Ir.Program} (h : m.toProgram = .ok p)
    (hc : p.checked = false) : m.toChecked = .error Ir.Program.uncheckedMessage := by
  simp [Model.toChecked, h, hc]

/-- End to end: the checked translation followed by the existing checked Rust and WGSL
lowerings returns the model's denotation. -/
theorem Model.toRust_toWgsl_eval {m : Model} {p : Ir.Program} (name : String)
    (h : m.toChecked = .ok p) (args : List (BitVec 32)) (hl : args.length = m.params.length) :
    (p.toRust name).eval args = some (m.denote args) ∧
      (p.toWgsl name).eval args = some (m.denote args) := by
  have ⟨hp, hc⟩ := Model.toChecked_toProgram h
  have he := Model.toProgram_eval hp args hl
  exact ⟨by rw [p.toRust?_eval name _ (by simp [Ir.Program.toRust?, hc]) args, he],
    by rw [p.toWgsl?_eval name _ (by simp [Ir.Program.toWgsl?, hc]) args, he]⟩

end LeanNativeFrontend.A
