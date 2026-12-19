import Evidentc.Frontend.Term
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# From the term language to the shared `u32` IR

`Model.toProgram` writes a model as an `Ir.Program`: the parameters, one `decl` per `let`, and
the result, each operation as the IR operation of the same name and each variable as the name
it was bound with. The IR reads a variable by name, innermost first, so a name bound twice
would let a variable read the wrong binding: the translation refuses it with a diagnostic
(`duplicateParamMessage`, `boundTwiceMessage`) instead of renaming. That is the one condition
it adds; it does not change, mask or guard any operation.

`Model.toProgram_eval` proves, for every model, every program it returns and every list of
arguments of the length of the parameters, that the program returns the model's denotation.
`Model.toChecked` also requires the IR check (`Ir.Program.checked`) and refuses with the
check's message (`Ir.Program.uncheckedMessage`): the frontend does not narrow the domain of a
model to make it pass. `Model.toRust_eval` and `Model.toWgsl_eval` compose these with the
existing checked lowerings and their theorems (`Ir.Program.toRust?_eval`,
`Ir.Program.toWgsl?_eval`).
-/

namespace Evidentc.Frontend

open Evidentc

/-- The IR expression: each variable becomes the name at its index in `names`. -/
def Exp.toIr {n : Nat} (names : List String) : Exp n → Ir.Expr
  | .var i _ => .var (names.getD i "")
  | .lit v => .lit v
  | .xor a b => .xor (a.toIr names) (b.toIr names)
  | .and a b => .and (a.toIr names) (b.toIr names)
  | .or a b => .or (a.toIr names) (b.toIr names)
  | .not a => .not (a.toIr names)
  | .add a b => .add (a.toIr names) (b.toIr names)
  | .sub a b => .sub (a.toIr names) (b.toIr names)
  | .mul a b => .mul (a.toIr names) (b.toIr names)
  | .div a b => .div (a.toIr names) (b.toIr names)
  | .rem a b => .rem (a.toIr names) (b.toIr names)
  | .shl a k => .shl (a.toIr names) k
  | .shr a k => .shr (a.toIr names) k
  | .rotl a k => .rotl (a.toIr names) k
  | .shlBy a b => .shlBy (a.toIr names) (b.toIr names)
  | .shrBy a b => .shrBy (a.toIr names) (b.toIr names)
  | .selectEq a b t f => .select .eq (a.toIr names) (b.toIr names) (t.toIr names) (f.toIr names)

/-- The diagnostic for a `let` whose name is already bound. -/
def boundTwiceMessage (x : String) : String :=
  s!"model-frontend: the name {x} is bound twice; the IR reads a variable by name, so rename one binding"

/-- The diagnostic for a parameter name that occurs twice. -/
def duplicateParamMessage : String :=
  "model-frontend: a parameter name occurs twice"

/-- The statements and the result of a body, with `names` the names in scope. -/
def Body.toIr {n : Nat} (names : List String) : Body n → Except String (List Ir.Stmt × Ir.Expr)
  | .ret e => .ok ([], e.toIr names)
  | .let_ x e rest =>
    if names.contains x then .error (boundTwiceMessage x)
    else match rest.toIr (x :: names) with
      | .ok (ss, r) => .ok (.decl x (e.toIr names) :: ss, r)
      | .error msg => .error msg

/-- The IR program of a model, or a diagnostic. -/
def Model.toProgram (m : Model) : Except String Ir.Program :=
  if m.params.Nodup then
    match m.body.toIr m.params with
    | .ok (ss, r) => .ok { params := m.params, body := ss, result := r }
    | .error msg => .error msg
  else .error duplicateParamMessage

/-- The IR program of a model if it also passes the IR check, or a diagnostic. -/
def Model.toChecked (m : Model) : Except String Ir.Program :=
  match m.toProgram with
  | .ok p => if p.checked then .ok p else .error Ir.Program.uncheckedMessage
  | .error msg => .error msg

/-! ## Correctness -/

/-- The IR environment binds `names` to `ρ`, in order (mutability aside). -/
def Agrees (names : List String) (ρ : List (BitVec 32)) (env : Ir.Env) : Prop :=
  env.map (fun b => (b.1, b.2.2)) = names.zip ρ ∧ names.length = ρ.length

theorem getD_mem {names : List String} {i : Nat} (h : i < names.length) :
    names.getD i "" ∈ names := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- Reading the `i`-th name of distinct names gives the `i`-th value. -/
theorem lookup_agrees :
    ∀ (names : List String) (ρ : List (BitVec 32)) (env : Ir.Env) (i : Nat),
      Agrees names ρ env → names.Nodup → i < names.length →
      (env.lookup (names.getD i "")).map (·.2) = some (lookup ρ i)
  | [], _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, ⟨_, hl⟩, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, ⟨hm, _⟩, _, _ => by simp at hm
  | x :: ns, v :: vs, (y, mu, w) :: env, i, ⟨hm, hl⟩, hn, hi => by
    simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨rfl, rfl⟩, hm⟩ := hm
    rw [List.nodup_cons] at hn
    cases i with
    | zero => simp [Ir.Env.lookup, lookup]
    | succ j =>
      have hj : j < ns.length := by simpa using hi
      have hne : ¬ y = ns.getD j "" := fun h => hn.1 (h ▸ getD_mem hj)
      simp only [List.getD_cons_succ, Ir.Env.lookup, if_neg hne, lookup]
      exact lookup_agrees ns vs env j ⟨hm, by simpa using hl⟩ hn.2 hj

/-- The IR expression returns the denotation, wherever the environment binds distinct names to
the values in scope. -/
theorem Exp.toIr_eval {n : Nat} (names : List String) (ρ : List (BitVec 32)) (env : Ir.Env)
    (ha : Agrees names ρ env) (hn : names.Nodup) (hl : names.length = n) :
    ∀ e : Exp n, (e.toIr names).eval env = some (e.denote ρ)
  | .var i hi => by
    simp only [Exp.toIr, Ir.Expr.eval, Exp.denote]
    exact lookup_agrees names ρ env i ha hn (hl ▸ hi)
  | .lit _ => rfl
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .div a b | .rem a b => by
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
  | .selectEq a b t f => by
    simp [Exp.toIr, Ir.Expr.eval, Exp.denote, Exp.toIr_eval names ρ env ha hn hl a,
      Exp.toIr_eval names ρ env ha hn hl b, Exp.toIr_eval names ρ env ha hn hl t,
      Exp.toIr_eval names ρ env ha hn hl f, Ir.CmpOp.apply]

/-- The statements of a body run, and its result returns the denotation. -/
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
        have hn' : (x :: names).Nodup :=
          List.nodup_cons.mpr ⟨by simpa using hx, hn⟩
        have ih := Body.toIr_eval rest (x :: names) (e.denote ρ :: ρ) _ ss' r' hrest ha' hn'
          (by simp [hl])
        simp only [Ir.execStmts, Ir.Stmt.exec, hv, Body.denote]
        exact ih
      · cases h

/-- The parameters bound to the arguments, as the IR binds them. -/
theorem agrees_paramEnv (params : List String) (args : List (BitVec 32))
    (hl : args.length = params.length) : Agrees params args (Ir.paramEnv params args) := by
  refine ⟨?_, hl.symm⟩
  simp only [Ir.paramEnv, List.map_map]
  conv => rhs; rw [← List.map_id (params.zip args)]
  rfl

/-- **The translation keeps the value.** For every model and every program it returns, the
program returns the model's denotation on every list of arguments of the length of the
parameters. -/
theorem Model.toProgram_eval {m : Model} {p : Ir.Program} (h : m.toProgram = .ok p)
    (args : List (BitVec 32)) (hl : args.length = m.params.length) :
    p.eval args = some (m.denote args) := by
  unfold Model.toProgram at h
  split at h
  · next hn =>
    split at h
    · next ss r hb =>
      cases h
      have hp : m.params.Nodup ∧ args.length = m.params.length := ⟨hn, hl⟩
      simp only [Ir.Program.eval, if_pos hp]
      exact Body.toIr_eval m.body m.params args _ ss r hb (agrees_paramEnv _ _ hl) hn rfl
    · cases h
  · cases h

/-- The checked translation returns only programs that pass the IR check. -/
theorem Model.toChecked_checked {m : Model} {p : Ir.Program} (h : m.toChecked = .ok p) :
    p.checked = true := by
  unfold Model.toChecked at h
  split at h
  · split at h
    · next hc => cases h; exact hc
    · cases h
  · cases h

/-- The checked translation returns what the translation returns. -/
theorem Model.toChecked_toProgram {m : Model} {p : Ir.Program} (h : m.toChecked = .ok p) :
    m.toProgram = .ok p := by
  unfold Model.toChecked at h
  split at h
  · next p' hp =>
    split at h
    · cases h; exact hp
    · cases h
  · cases h

/-- The checked translation refuses a program that fails the IR check with the check's
message, and nothing else. -/
theorem Model.toChecked_of_not_checked {m : Model} {p : Ir.Program} (h : m.toProgram = .ok p)
    (hc : p.checked = false) : m.toChecked = .error Ir.Program.uncheckedMessage := by
  simp [Model.toChecked, h, hc]

/-- End to end in Rust: the checked translation followed by the existing checked Rust lowering
returns the model's denotation. -/
theorem Model.toRust_eval {m : Model} {p : Ir.Program} {f : Rust.U32FnDef} (name : String)
    (h : m.toChecked = .ok p) (hf : p.toRust? name = .ok f)
    (args : List (BitVec 32)) (hl : args.length = m.params.length) :
    f.eval args = some (m.denote args) := by
  rw [p.toRust?_eval name f hf args, Model.toProgram_eval (Model.toChecked_toProgram h) args hl]

/-- End to end in WGSL: the checked translation followed by the existing checked WGSL lowering
returns the model's denotation. -/
theorem Model.toWgsl_eval {m : Model} {p : Ir.Program} {f : Wgsl.U32FnDef} (name : String)
    (h : m.toChecked = .ok p) (hf : p.toWgsl? name = .ok f)
    (args : List (BitVec 32)) (hl : args.length = m.params.length) :
    f.eval args = some (m.denote args) := by
  rw [p.toWgsl?_eval name f hf args, Model.toProgram_eval (Model.toChecked_toProgram h) args hl]

/-- A checked program is accepted by both checked lowerings. -/
theorem Model.toChecked_lowerings {m : Model} {p : Ir.Program} (name : String)
    (h : m.toChecked = .ok p) :
    p.toRust? name = .ok (p.toRust name) ∧ p.toWgsl? name = .ok (p.toWgsl name) := by
  have hc := Model.toChecked_checked h
  exact ⟨by simp [Ir.Program.toRust?, hc], by simp [Ir.Program.toWgsl?, hc]⟩

end Evidentc.Frontend
