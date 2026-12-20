import Evidentc.Ir.Indexed
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Target.RustIndexed
import Evidentc.Target.WgslIndexed

/-!
# Lowering indexed programs to Rust and WGSL

An `Ir.IndexedProgram` of length `N`, with the array named `state`, becomes

```
pub fn NAME(state: &mut [u32; N]) {         fn NAME(state: ptr<function, array<u32, N>>) {
    let x = state[e as usize];                  let x = (*state)[e];
    state[e as usize] = v;                      (*state)[e] = v;
    for i in 0..Mu32 { ... }                    for (var i = 0u; i < Mu; i++) { ... }
}                                           }
```

(`Evidentc.Rust.IndexedFnDef`, `Evidentc.Wgsl.IndexedFnDef`): a scalar statement is lowered
as by `Ir.Stmt.toRust` and `Ir.Stmt.toWgsl`, except that a declaration that no later statement
of its block assigns (`Ir.iAssigned`) is printed as `let` (`Ir.iStmtsToRust`,
`Ir.iStmtsToWgsl`; its meaning is `Ir.execILet`, which changes no value, `Evidentc.Ir.Let`),
an expression as by `Ir.Expr.toRust` and
`Ir.Expr.toWgsl`, a `load` to an immutable binding of the indexed word, a `store` to an
assignment to it, and a `loop` to the target's counted loop.

* `Ir.IndexedProgram.toRust_run`: for every program that passes
  `Ir.IndexedProgram.stateChecked` and every array, the Rust function leaves in the array the
  words that the IR program leaves (`Ir.IndexedProgram.run`, both `none` included). Rust
  panics on an index out of range, which its semantics gives no value, so whenever the IR
  program returns words, no index of the Rust function is out of range.
* `Ir.IndexedProgram.toWgsl_run`: the same for WGSL, for every behavior `o` of an access out
  of range (`Evidentc.Oob`), that is, whatever outcome of an out-of-bounds access WGSL
  allows an implementation (§ 6.5.7 Out-of-Bounds Access): the WGSL function leaves the
  words of `Ir.IndexedProgram.run`. It follows from `Ir.IndexedProgram.runWith_eq_run`, by
  which no access of a checked program is out of range.
* `Ir.IndexedProgram.toWgsl_noConstArith`: no `+` or `*` of the WGSL function is a
  const-expression, as for the other lowerings (`Ir.Program.toWgsl_noConstArith`): every
  expression of a checked program is `Ir.Expr.checked`.

`toRust?`, `toWgsl?` and their `_run`, `_noConstArith` and `_ok_iff` theorems are the checked
lowerings.

This module depends on Lean core only.
-/

namespace Evidentc

/-! ## Rust -/

mutual
def Ir.IStmt.toRust : Ir.IStmt → Rust.IStmt
  | .stmt s => .stmt s.toRust
  | .load n e => .load n e.toRust
  | .store e v => .store e.toRust v.toRust
  | .loop i n body => .forRange i n (Ir.iStmtsToRust body)

/-- `Ir.IStmt.toRust` of every statement of a block, except that a declaration of `n` that no
later statement of the block assigns (`Ir.iAssigned`) becomes `let n = e;`. -/
def Ir.iStmtsToRust : List Ir.IStmt → List Rust.IStmt
  | [] => []
  | .stmt (.decl n e) :: ss =>
    .stmt (if Ir.iAssigned n ss then .letMut n e.toRust else .letImm n e.toRust) ::
      Ir.iStmtsToRust ss
  | .stmt (.assign n e) :: ss => (Ir.IStmt.stmt (.assign n e)).toRust :: Ir.iStmtsToRust ss
  | .stmt (.loop i c body) :: ss => (Ir.IStmt.stmt (.loop i c body)).toRust :: Ir.iStmtsToRust ss
  | .load n e :: ss => (Ir.IStmt.load n e).toRust :: Ir.iStmtsToRust ss
  | .store e v :: ss => (Ir.IStmt.store e v).toRust :: Ir.iStmtsToRust ss
  | .loop i c body :: ss => (Ir.IStmt.loop i c body).toRust :: Ir.iStmtsToRust ss
end

/-- An indexed program as a Rust function that updates `state: &mut [u32; N]` in place.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toRust?`. -/
def Ir.IndexedProgram.toRust (name state : String) (p : Ir.IndexedProgram) : Rust.IndexedFnDef where
  name := name
  state := state
  len := p.len
  body := Ir.iStmtsToRust p.body

mutual
theorem Ir.IStmt.declNames_toRust : ∀ s : Ir.IStmt, Rust.IStmt.declNames s.toRust = Ir.IStmt.declNames s
  | .stmt s => Ir.Stmt.declNames_toRust s
  | .load _ _ | .store _ _ => rfl
  | .loop i _ body => by
    simp only [Ir.IStmt.toRust, Rust.IStmt.declNames, Ir.IStmt.declNames, Ir.iDeclNames_iStmtsToRust body]

/-- The lowered block declares the names that the IR block declares. -/
theorem Ir.iDeclNames_iStmtsToRust : ∀ ss : List Ir.IStmt,
    Rust.iDeclNames (Ir.iStmtsToRust ss) = Ir.iDeclNames ss
  | [] => rfl
  | .stmt (.decl n _) :: ss => by
    rw [Ir.iStmtsToRust, Rust.iDeclNames, Ir.iDeclNames, Ir.iDeclNames_iStmtsToRust ss]
    split <;> rfl
  | .stmt (.assign n e) :: ss => by
    rw [Ir.iStmtsToRust, Rust.iDeclNames, Ir.iDeclNames, Ir.iDeclNames_iStmtsToRust ss]
    rfl
  | .stmt (.loop i c body) :: ss => by
    rw [Ir.iStmtsToRust, Rust.iDeclNames, Ir.iDeclNames, Ir.iDeclNames_iStmtsToRust ss]
    exact congrArg (· ++ _) (Ir.Stmt.declNames_toRust (.loop i c body))
  | .load n e :: ss | .store n e :: ss => by
    rw [Ir.iStmtsToRust, Rust.iDeclNames, Ir.iDeclNames, Ir.iDeclNames_iStmtsToRust ss]
    rfl
  | .loop i c body :: ss => by
    rw [Ir.iStmtsToRust, Rust.iDeclNames, Ir.iDeclNames, Ir.iDeclNames_iStmtsToRust ss,
      Ir.IStmt.declNames_toRust (.loop i c body)]
end

theorem Ir.iDeclNames_toRust : ∀ ss : List Ir.IStmt,
    Rust.iDeclNames (ss.map Ir.IStmt.toRust) = Ir.iDeclNames ss
  | [] => rfl
  | s :: ss => by
    simp only [List.map_cons, Rust.iDeclNames, Ir.iDeclNames, Ir.IStmt.declNames_toRust s,
      Ir.iDeclNames_toRust ss]

mutual
/-- A checked indexed statement runs in Rust as in the IR, where an access out of range has
no value in both. -/
theorem Ir.IStmt.toRust_exec (len : Nat) : ∀ (ctx lets : Ir.Ctx) (s : Ir.IStmt), s.checked len ctx lets = true →
    ∀ st, Rust.IStmt.exec st s.toRust = Ir.IStmt.exec Oob.trap st s
  | _, _, .stmt (.decl n e), h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toRust, Rust.IStmt.exec, Ir.IStmt.exec,
      Ir.Stmt.toRust_exec (.decl n e) h.1 st.1]
  | _, _, .stmt (.assign n e), h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toRust, Rust.IStmt.exec, Ir.IStmt.exec,
      Ir.Stmt.toRust_exec (.assign n e) h.1 st.1]
  | _, _, .stmt (.loop ..), h, _ => by simp [Ir.IStmt.checked] at h
  | _, _, .load n e, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toRust, Rust.IStmt.exec, Ir.IStmt.exec, e.toRust_eval st.1 h.1.1]
  | _, _, .store e v, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toRust, Rust.IStmt.exec, Ir.IStmt.exec, e.toRust_eval st.1 h.1.1,
      v.toRust_eval st.1 h.1.2]
  | ctx, _, .loop i n body, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := Ir.execIStmts_iStmtsToRust len ((i, n) :: ctx) [] body h.2
    simp only [Ir.IStmt.toRust, Rust.IStmt.exec, Ir.IStmt.exec, if_pos h.1.1.1, ih,
      Ir.execILet_dropScope]

/-- Checked indexed statements, printed as a block (`Ir.iStmtsToRust`), run in Rust as
`Ir.execILet` runs them. -/
theorem Ir.execIStmts_iStmtsToRust (len : Nat) : ∀ (ctx lets : Ir.Ctx) (ss : List Ir.IStmt),
    Ir.iStmtsChecked len ctx lets ss = true →
    ∀ st, Rust.execIStmts st (Ir.iStmtsToRust ss) = Ir.execILet Oob.trap st ss
  | _, _, [], _, _ => rfl
  | ctx, _, .stmt (.decl n e) :: ss, h, st => by
    simp only [Ir.iStmtsChecked, Ir.IStmt.checked, Bool.and_eq_true] at h
    have ih := Ir.execIStmts_iStmtsToRust len ctx _ ss h.2
    cases ha : Ir.iAssigned n ss <;>
      simp only [Ir.iStmtsToRust, ha, Rust.execIStmts, Rust.IStmt.exec, Rust.Stmt.exec, Ir.execILet,
        e.toRust_eval st.1 h.1.1, if_true, if_false, Bool.false_eq_true, ih] <;>
      cases Ir.Expr.eval st.1 e <;> rfl
  | _, _, .stmt (.loop ..) :: _, h, _ => by simp [Ir.iStmtsChecked, Ir.IStmt.checked] at h
  | ctx, _, .stmt (.assign n e) :: ss, h, st | ctx, _, .load n e :: ss, h, st
  | ctx, _, .store n e :: ss, h, st | ctx, _, .loop n _ e :: ss, h, st => by
    simp only [Ir.iStmtsChecked, Bool.and_eq_true] at h
    simp only [Ir.iStmtsToRust, Rust.execIStmts, Ir.execILet, Ir.IStmt.toRust_exec len ctx _ _ h.1 st]
    cases Ir.IStmt.exec Oob.trap st _ with
    | none => rfl
    | some st' => exact Ir.execIStmts_iStmtsToRust len ctx _ ss h.2 st'
end

/-- Checked indexed statements, each lowered on its own (declarations as `let mut`), run in
Rust as in the IR. -/
theorem Ir.execIStmts_toRust (len : Nat) : ∀ (ctx lets : Ir.Ctx) (ss : List Ir.IStmt),
    Ir.iStmtsChecked len ctx lets ss = true →
    ∀ st, Rust.execIStmts st (ss.map Ir.IStmt.toRust) = Ir.execIStmts Oob.trap st ss
  | _, _, [], _, _ => rfl
  | ctx, _, s :: ss, h, st => by
    simp only [Ir.iStmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Rust.execIStmts, Ir.execIStmts, Ir.IStmt.toRust_exec len ctx _ s h.1 st]
    cases Ir.IStmt.exec Oob.trap st s with
    | none => rfl
    | some st' => exact Ir.execIStmts_toRust len ctx _ ss h.2 st'

/-- For every program that passes the check with the array named `state`, and every array
`s`, the Rust function leaves in `s` the words that the IR program leaves (both `none`
included). An index out of range panics in Rust and has no value in the semantics, so
whenever the IR program returns words, no index of the Rust function is out of range. -/
theorem Ir.IndexedProgram.toRust_run (name state : String) (p : Ir.IndexedProgram)
    (h : p.stateChecked state = true) (s : List (BitVec 32)) :
    (p.toRust name state).run s = p.run s := by
  obtain ⟨hc, hst⟩ := Ir.IndexedProgram.stateChecked_parts h
  obtain ⟨-, -, hb, -⟩ := Ir.IndexedProgram.checked_parts hc
  simp only [Rust.IndexedFnDef.run, Ir.IndexedProgram.run, Ir.IndexedProgram.runWith,
    Ir.IndexedProgram.toRust, Ir.iDeclNames_iStmtsToRust]
  by_cases hs : s.length = p.len
  · rw [if_pos ⟨hs, hst⟩, if_pos hs, Ir.execIStmts_iStmtsToRust p.len [] [] p.body hb, Ir.execILet_words]
  · rw [if_neg (fun h' => hs h'.1), if_neg hs]

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.IndexedProgram.stateChecked`. -/
def Ir.IndexedProgram.toRust? (name state : String) (p : Ir.IndexedProgram) :
    Except String Rust.IndexedFnDef :=
  Target.checkName name <|
    if p.stateChecked state then .ok (p.toRust name state)
    else .error Ir.IndexedProgram.uncheckedMessage

/-- What `toRust?` emits has a `Target.validName` function name. -/
theorem Ir.IndexedProgram.toRust?_validName {name state : String} {p} {f}
    (h : Ir.IndexedProgram.toRust? name state p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.IndexedProgram.toRust? at h; exact h)

theorem Ir.IndexedProgram.toRust?_run (name state : String) (p : Ir.IndexedProgram)
    (f : Rust.IndexedFnDef) (hf : p.toRust? name state = .ok f) (s : List (BitVec 32)) :
    f.run s = p.run s := by
  unfold Ir.IndexedProgram.toRust? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toRust_run name state h s
  · cases hf

theorem Ir.IndexedProgram.toRust?_ok_iff (name state : String) (p : Ir.IndexedProgram) :
    (∃ f, p.toRust? name state = .ok f) ↔ p.stateChecked state = true
      ∧ Target.validName name = true := by
  unfold Ir.IndexedProgram.toRust?
  rw [Target.exists_checkName_ok, and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · intro ⟨f, hf⟩
    split at hf
    · assumption
    · cases hf
  · intro h
    rw [if_pos h]
    exact ⟨_, rfl⟩

/-! ## WGSL -/

mutual
def Ir.IStmt.toWgsl : Ir.IStmt → Wgsl.IStmt
  | .stmt s => .stmt s.toWgsl
  | .load n e => .load n e.toWgsl
  | .store e v => .store e.toWgsl v.toWgsl
  | .loop i n body => .forRange i n (Ir.iStmtsToWgsl body)

/-- `Ir.IStmt.toWgsl` of every statement of a block, except that a declaration of `n` that no
later statement of the block assigns (`Ir.iAssigned`) becomes `let n = e;`. -/
def Ir.iStmtsToWgsl : List Ir.IStmt → List Wgsl.IStmt
  | [] => []
  | .stmt (.decl n e) :: ss =>
    .stmt (if Ir.iAssigned n ss then .varDecl n e.toWgsl else .letDecl n e.toWgsl) ::
      Ir.iStmtsToWgsl ss
  | .stmt (.assign n e) :: ss => (Ir.IStmt.stmt (.assign n e)).toWgsl :: Ir.iStmtsToWgsl ss
  | .stmt (.loop i c body) :: ss => (Ir.IStmt.stmt (.loop i c body)).toWgsl :: Ir.iStmtsToWgsl ss
  | .load n e :: ss => (Ir.IStmt.load n e).toWgsl :: Ir.iStmtsToWgsl ss
  | .store e v :: ss => (Ir.IStmt.store e v).toWgsl :: Ir.iStmtsToWgsl ss
  | .loop i c body :: ss => (Ir.IStmt.loop i c body).toWgsl :: Ir.iStmtsToWgsl ss
end

/-- An indexed program as a WGSL function that updates the array behind
`state: ptr<function, array<u32, N>>`.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toWgsl?`. -/
def Ir.IndexedProgram.toWgsl (name state : String) (p : Ir.IndexedProgram) : Wgsl.IndexedFnDef where
  name := name
  state := state
  len := p.len
  body := Ir.iStmtsToWgsl p.body

mutual
theorem Ir.IStmt.declNames_toWgsl : ∀ s : Ir.IStmt, Wgsl.IStmt.declNames s.toWgsl = Ir.IStmt.declNames s
  | .stmt s => Ir.Stmt.declNames_toWgsl s
  | .load _ _ | .store _ _ => rfl
  | .loop i _ body => by
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.declNames, Ir.IStmt.declNames, Ir.iDeclNames_iStmtsToWgsl body]

/-- The lowered block declares the names that the IR block declares. -/
theorem Ir.iDeclNames_iStmtsToWgsl : ∀ ss : List Ir.IStmt,
    Wgsl.iDeclNames (Ir.iStmtsToWgsl ss) = Ir.iDeclNames ss
  | [] => rfl
  | .stmt (.decl n _) :: ss => by
    rw [Ir.iStmtsToWgsl, Wgsl.iDeclNames, Ir.iDeclNames, Ir.iDeclNames_iStmtsToWgsl ss]
    split <;> rfl
  | .stmt (.assign n e) :: ss => by
    rw [Ir.iStmtsToWgsl, Wgsl.iDeclNames, Ir.iDeclNames, Ir.iDeclNames_iStmtsToWgsl ss]
    rfl
  | .stmt (.loop i c body) :: ss => by
    rw [Ir.iStmtsToWgsl, Wgsl.iDeclNames, Ir.iDeclNames, Ir.iDeclNames_iStmtsToWgsl ss]
    exact congrArg (· ++ _) (Ir.Stmt.declNames_toWgsl (.loop i c body))
  | .load n e :: ss | .store n e :: ss => by
    rw [Ir.iStmtsToWgsl, Wgsl.iDeclNames, Ir.iDeclNames, Ir.iDeclNames_iStmtsToWgsl ss]
    rfl
  | .loop i c body :: ss => by
    rw [Ir.iStmtsToWgsl, Wgsl.iDeclNames, Ir.iDeclNames, Ir.iDeclNames_iStmtsToWgsl ss,
      Ir.IStmt.declNames_toWgsl (.loop i c body)]
end

theorem Ir.iDeclNames_toWgsl : ∀ ss : List Ir.IStmt,
    Wgsl.iDeclNames (ss.map Ir.IStmt.toWgsl) = Ir.iDeclNames ss
  | [] => rfl
  | s :: ss => by
    simp only [List.map_cons, Wgsl.iDeclNames, Ir.iDeclNames, Ir.IStmt.declNames_toWgsl s,
      Ir.iDeclNames_toWgsl ss]

mutual
/-- A checked indexed statement runs in WGSL as in the IR, for every behavior out of range. -/
theorem Ir.IStmt.toWgsl_exec (o : Oob) (len : Nat) : ∀ (ctx lets : Ir.Ctx) (s : Ir.IStmt),
    s.checked len ctx lets = true → ∀ st, Wgsl.IStmt.exec o st s.toWgsl = Ir.IStmt.exec o st s
  | _, _, .stmt (.decl n e), h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.exec, Ir.IStmt.exec,
      Ir.Stmt.toWgsl_exec (.decl n e) h.1 st.1]
  | _, _, .stmt (.assign n e), h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.exec, Ir.IStmt.exec,
      Ir.Stmt.toWgsl_exec (.assign n e) h.1 st.1]
  | _, _, .stmt (.loop ..), h, _ => by simp [Ir.IStmt.checked] at h
  | _, _, .load n e, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.exec, Ir.IStmt.exec, e.toWgsl_eval st.1 h.1.1]
  | _, _, .store e v, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.exec, Ir.IStmt.exec, e.toWgsl_eval st.1 h.1.1,
      v.toWgsl_eval st.1 h.1.2]
  | ctx, _, .loop i n body, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have ih := Ir.execIStmts_iStmtsToWgsl o len ((i, n) :: ctx) [] body h.2
    have hc : n < 2 ^ 32 ∧ i ∉ Wgsl.iDeclNames (Ir.iStmtsToWgsl body) := by
      rw [Ir.iDeclNames_iStmtsToWgsl]
      refine ⟨h.1.1.1, fun hm => ?_⟩
      have := h.1.2
      simp [hm] at this
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.exec, Ir.IStmt.exec, if_pos hc, ih, Ir.execILet_dropScope]

/-- Checked indexed statements, printed as a block (`Ir.iStmtsToWgsl`), run in WGSL as
`Ir.execILet` runs them, for every behavior out of range. -/
theorem Ir.execIStmts_iStmtsToWgsl (o : Oob) (len : Nat) : ∀ (ctx lets : Ir.Ctx) (ss : List Ir.IStmt),
    Ir.iStmtsChecked len ctx lets ss = true →
    ∀ st, Wgsl.execIStmts o st (Ir.iStmtsToWgsl ss) = Ir.execILet o st ss
  | _, _, [], _, _ => rfl
  | ctx, _, .stmt (.decl n e) :: ss, h, st => by
    simp only [Ir.iStmtsChecked, Ir.IStmt.checked, Bool.and_eq_true] at h
    have ih := Ir.execIStmts_iStmtsToWgsl o len ctx _ ss h.2
    cases ha : Ir.iAssigned n ss <;>
      simp only [Ir.iStmtsToWgsl, ha, Wgsl.execIStmts, Wgsl.IStmt.exec, Wgsl.Stmt.exec, Ir.execILet,
        e.toWgsl_eval st.1 h.1.1, if_true, if_false, Bool.false_eq_true, ih] <;>
      cases Ir.Expr.eval st.1 e <;> rfl
  | _, _, .stmt (.loop ..) :: _, h, _ => by simp [Ir.iStmtsChecked, Ir.IStmt.checked] at h
  | ctx, _, .stmt (.assign n e) :: ss, h, st | ctx, _, .load n e :: ss, h, st
  | ctx, _, .store n e :: ss, h, st | ctx, _, .loop n _ e :: ss, h, st => by
    simp only [Ir.iStmtsChecked, Bool.and_eq_true] at h
    simp only [Ir.iStmtsToWgsl, Wgsl.execIStmts, Ir.execILet, Ir.IStmt.toWgsl_exec o len ctx _ _ h.1 st]
    cases Ir.IStmt.exec o st _ with
    | none => rfl
    | some st' => exact Ir.execIStmts_iStmtsToWgsl o len ctx _ ss h.2 st'
end

/-- Checked indexed statements, each lowered on its own (declarations as `var`), run in WGSL
as in the IR, for every behavior out of range. -/
theorem Ir.execIStmts_toWgsl (o : Oob) (len : Nat) : ∀ (ctx lets : Ir.Ctx) (ss : List Ir.IStmt),
    Ir.iStmtsChecked len ctx lets ss = true →
    ∀ st, Wgsl.execIStmts o st (ss.map Ir.IStmt.toWgsl) = Ir.execIStmts o st ss
  | _, _, [], _, _ => rfl
  | ctx, _, s :: ss, h, st => by
    simp only [Ir.iStmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Wgsl.execIStmts, Ir.execIStmts, Ir.IStmt.toWgsl_exec o len ctx _ s h.1 st]
    cases Ir.IStmt.exec o st s with
    | none => rfl
    | some st' => exact Ir.execIStmts_toWgsl o len ctx _ ss h.2 st'

/-- For every program that passes the check with the array named `state`, every array `s` and
every behavior `o` of an access out of range, the WGSL function leaves in `s` the words that
the IR program leaves (`Ir.IndexedProgram.run`, both `none` included). The result does not
depend on `o`: whichever outcome of an out-of-bounds access WGSL allows an implementation
(§ 6.5.7), none arises, since no access of a checked program is out of range
(`Ir.IndexedProgram.runWith_eq_run`). -/
theorem Ir.IndexedProgram.toWgsl_run (name state : String) (p : Ir.IndexedProgram)
    (h : p.stateChecked state = true) (o : Oob) (s : List (BitVec 32)) :
    (p.toWgsl name state).run o s = p.run s := by
  obtain ⟨hc, hst⟩ := Ir.IndexedProgram.stateChecked_parts h
  obtain ⟨hpos, -, hb, hnd⟩ := Ir.IndexedProgram.checked_parts hc
  rw [← p.runWith_eq_run o hc]
  simp only [Wgsl.IndexedFnDef.run, Ir.IndexedProgram.runWith, Ir.IndexedProgram.toWgsl,
    Ir.iDeclNames_iStmtsToWgsl]
  by_cases hs : s.length = p.len
  · rw [if_pos ⟨hs, hpos, hnd, hst⟩, if_pos hs, Ir.execIStmts_iStmtsToWgsl o p.len [] [] p.body hb,
      Ir.execILet_words]
  · rw [if_neg (fun h' => hs h'.1), if_neg hs]

mutual
theorem Ir.IStmt.toWgsl_noConstArith (len : Nat) : ∀ (ctx lets : Ir.Ctx) (s : Ir.IStmt),
    s.checked len ctx lets = true → s.toWgsl.noConstArith = true
  | _, _, .stmt (.decl _ e), h => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    exact e.toWgsl_noConstArith h.1
  | _, _, .stmt (.assign _ e), h => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    exact e.toWgsl_noConstArith h.1
  | _, _, .stmt (.loop ..), h => by simp [Ir.IStmt.checked] at h
  | _, _, .load _ e, h => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    exact e.toWgsl_noConstArith h.1.1
  | _, _, .store e v, h => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.noConstArith, e.toWgsl_noConstArith h.1.1,
      v.toWgsl_noConstArith h.1.2, Bool.and_self]
  | ctx, _, .loop i n body, h => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.noConstArith,
      Ir.iStmtsToWgsl_noConstArith len ((i, n) :: ctx) [] body h.2]

/-- In the lowering of a checked block, no `+` or `*` is a const-expression. -/
theorem Ir.iStmtsToWgsl_noConstArith (len : Nat) : ∀ (ctx lets : Ir.Ctx) (ss : List Ir.IStmt),
    Ir.iStmtsChecked len ctx lets ss = true → Wgsl.iStmtsNoConstArith (Ir.iStmtsToWgsl ss) = true
  | _, _, [], _ => rfl
  | ctx, _, .stmt (.decl n e) :: ss, h => by
    simp only [Ir.iStmtsChecked, Ir.IStmt.checked, Bool.and_eq_true] at h
    rw [Ir.iStmtsToWgsl, Wgsl.iStmtsNoConstArith, Ir.iStmtsToWgsl_noConstArith len ctx _ ss h.2,
      Bool.and_true]
    split <;> exact e.toWgsl_noConstArith h.1.1
  | _, _, .stmt (.loop ..) :: _, h => by simp [Ir.iStmtsChecked, Ir.IStmt.checked] at h
  | ctx, _, .stmt (.assign n e) :: ss, h | ctx, _, .load n e :: ss, h
  | ctx, _, .store n e :: ss, h | ctx, _, .loop n _ e :: ss, h => by
    simp only [Ir.iStmtsChecked, Bool.and_eq_true] at h
    simp only [Ir.iStmtsToWgsl, Wgsl.iStmtsNoConstArith, Ir.IStmt.toWgsl_noConstArith len ctx _ _ h.1,
      Ir.iStmtsToWgsl_noConstArith len ctx _ ss h.2, Bool.and_self]
end

/-- In the lowering of checked indexed statements, each on its own, no `+` or `*` is a
const-expression. -/
theorem Ir.iStmts_toWgsl_noConstArith (len : Nat) : ∀ (ctx lets : Ir.Ctx) (ss : List Ir.IStmt),
    Ir.iStmtsChecked len ctx lets ss = true → Wgsl.iStmtsNoConstArith (ss.map Ir.IStmt.toWgsl) = true
  | _, _, [], _ => rfl
  | ctx, _, s :: ss, h => by
    simp only [Ir.iStmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Wgsl.iStmtsNoConstArith, Ir.IStmt.toWgsl_noConstArith len ctx _ s h.1,
      Ir.iStmts_toWgsl_noConstArith len ctx _ ss h.2, Bool.and_self]

/-- In the WGSL function lowered from a checked program, no `+` or `*` is a const-expression. -/
theorem Ir.IndexedProgram.toWgsl_noConstArith (name state : String) (p : Ir.IndexedProgram)
    (h : p.checked = true) : (p.toWgsl name state).noConstArith = true := by
  obtain ⟨-, -, hb, -⟩ := Ir.IndexedProgram.checked_parts h
  exact Ir.iStmtsToWgsl_noConstArith p.len [] [] p.body hb

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.IndexedProgram.stateChecked`. -/
def Ir.IndexedProgram.toWgsl? (name state : String) (p : Ir.IndexedProgram) :
    Except String Wgsl.IndexedFnDef :=
  Target.checkName name <|
    if p.stateChecked state then .ok (p.toWgsl name state)
    else .error Ir.IndexedProgram.uncheckedMessage

/-- What `toWgsl?` emits has a `Target.validName` function name. -/
theorem Ir.IndexedProgram.toWgsl?_validName {name state : String} {p} {f}
    (h : Ir.IndexedProgram.toWgsl? name state p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.IndexedProgram.toWgsl? at h; exact h)

theorem Ir.IndexedProgram.toWgsl?_run (name state : String) (p : Ir.IndexedProgram)
    (f : Wgsl.IndexedFnDef) (hf : p.toWgsl? name state = .ok f) (o : Oob) (s : List (BitVec 32)) :
    f.run o s = p.run s := by
  unfold Ir.IndexedProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_run name state h o s
  · cases hf

theorem Ir.IndexedProgram.toWgsl?_noConstArith (name state : String) (p : Ir.IndexedProgram)
    (f : Wgsl.IndexedFnDef) (hf : p.toWgsl? name state = .ok f) : f.noConstArith = true := by
  unfold Ir.IndexedProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_noConstArith name state (Ir.IndexedProgram.stateChecked_parts h).1
  · cases hf

theorem Ir.IndexedProgram.toWgsl?_ok_iff (name state : String) (p : Ir.IndexedProgram) :
    (∃ f, p.toWgsl? name state = .ok f) ↔ p.stateChecked state = true
      ∧ Target.validName name = true := by
  unfold Ir.IndexedProgram.toWgsl?
  rw [Target.exists_checkName_ok, and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · intro ⟨f, hf⟩
    split at hf
    · assumption
    · cases hf
  · intro h
    rw [if_pos h]
    exact ⟨_, rfl⟩


/-! ## Refused function names

The function name is printed verbatim, so the checked lowerings refuse a name that is not
`Target.validName` (`Target.checkName`), before they check the program. Each `example` below
is checked by the kernel, on a program that the lowering accepts with a valid name: a name
that would end the function and start another, the empty name, two keywords and a name with
upper case letters are refused with `Target.invalidNameMessage`, and with a valid name the
checked lowering returns the unchecked one. -/

namespace NameTest

/-- Copy the word at index `2` of an array of three words to index `0`. -/
private def copyWord : Ir.IndexedProgram := ⟨3, [.load "x" (.lit 2), .store (.lit 0) (.var "x")]⟩

example : ["f(x: u32) -> u32 { 0 }\npub fn g", "", "fn", "loop", "CamelCase"].all (fun n =>
    (match copyWord.toRust? n "s" with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match copyWord.toWgsl? n "s" with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false)) = true := by
  decide +kernel
example : copyWord.toRust? "copy" "s" = .ok (copyWord.toRust "copy" "s") := rfl
example : copyWord.toWgsl? "copy" "s" = .ok (copyWord.toWgsl "copy" "s") := rfl

end NameTest

end Evidentc
