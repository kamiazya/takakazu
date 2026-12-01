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
as by `Ir.Stmt.toRust` and `Ir.Stmt.toWgsl`, an expression as by `Ir.Expr.toRust` and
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

/-- `Ir.IStmt.toRust` of every statement (`Ir.iStmtsToRust_eq`: it is `List.map`). -/
def Ir.iStmtsToRust : List Ir.IStmt → List Rust.IStmt
  | [] => []
  | s :: ss => s.toRust :: Ir.iStmtsToRust ss
end

theorem Ir.iStmtsToRust_eq : ∀ ss : List Ir.IStmt, Ir.iStmtsToRust ss = ss.map Ir.IStmt.toRust
  | [] => rfl
  | s :: ss => by rw [Ir.iStmtsToRust, Ir.iStmtsToRust_eq ss, List.map_cons]

/-- An indexed program as a Rust function that updates `state: &mut [u32; N]` in place. -/
def Ir.IndexedProgram.toRust (name state : String) (p : Ir.IndexedProgram) : Rust.IndexedFnDef where
  name := name
  state := state
  len := p.len
  body := p.body.map Ir.IStmt.toRust

mutual
theorem Ir.IStmt.declNames_toRust : ∀ s : Ir.IStmt, Rust.IStmt.declNames s.toRust = Ir.IStmt.declNames s
  | .stmt s => Ir.Stmt.declNames_toRust s
  | .load _ _ | .store _ _ => rfl
  | .loop i _ body => by
    simp only [Ir.IStmt.toRust, Rust.IStmt.declNames, Ir.IStmt.declNames, Ir.iStmtsToRust_eq,
      Ir.iDeclNames_toRust body]

theorem Ir.iDeclNames_toRust : ∀ ss : List Ir.IStmt,
    Rust.iDeclNames (ss.map Ir.IStmt.toRust) = Ir.iDeclNames ss
  | [] => rfl
  | s :: ss => by
    simp only [List.map_cons, Rust.iDeclNames, Ir.iDeclNames, Ir.IStmt.declNames_toRust s,
      Ir.iDeclNames_toRust ss]
end

mutual
/-- A checked indexed statement runs in Rust as in the IR, where an access out of range has
no value in both. -/
theorem Ir.IStmt.toRust_exec (len : Nat) : ∀ (ctx : Ir.Ctx) (s : Ir.IStmt), s.checked len ctx = true →
    ∀ st, Rust.IStmt.exec st s.toRust = Ir.IStmt.exec Oob.trap st s
  | _, .stmt (.decl n e), h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toRust, Rust.IStmt.exec, Ir.IStmt.exec,
      Ir.Stmt.toRust_exec (.decl n e) h.1 st.1]
  | _, .stmt (.assign n e), h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toRust, Rust.IStmt.exec, Ir.IStmt.exec,
      Ir.Stmt.toRust_exec (.assign n e) h.1 st.1]
  | _, .stmt (.loop ..), h, _ => by simp [Ir.IStmt.checked] at h
  | _, .load n e, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toRust, Rust.IStmt.exec, Ir.IStmt.exec, e.toRust_eval st.1 h.1.1]
  | _, .store e v, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toRust, Rust.IStmt.exec, Ir.IStmt.exec, e.toRust_eval st.1 h.1.1,
      v.toRust_eval st.1 h.1.2]
  | ctx, .loop i n body, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := Ir.execIStmts_toRust len ((i, n) :: ctx) body h.2
    simp only [Ir.IStmt.toRust, Rust.IStmt.exec, Ir.IStmt.exec, if_pos h.1.1.1, Ir.iStmtsToRust_eq, ih]

theorem Ir.execIStmts_toRust (len : Nat) : ∀ (ctx : Ir.Ctx) (ss : List Ir.IStmt),
    Ir.iStmtsChecked len ctx ss = true →
    ∀ st, Rust.execIStmts st (ss.map Ir.IStmt.toRust) = Ir.execIStmts Oob.trap st ss
  | _, [], _, _ => rfl
  | ctx, s :: ss, h, st => by
    simp only [Ir.iStmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Rust.execIStmts, Ir.execIStmts, Ir.IStmt.toRust_exec len ctx s h.1 st]
    cases Ir.IStmt.exec Oob.trap st s with
    | none => rfl
    | some st' => exact Ir.execIStmts_toRust len ctx ss h.2 st'
end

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
    Ir.IndexedProgram.toRust, Ir.iDeclNames_toRust]
  by_cases hs : s.length = p.len
  · rw [if_pos ⟨hs, hst⟩, if_pos hs, Ir.execIStmts_toRust p.len [] p.body hb]
  · rw [if_neg (fun h' => hs h'.1), if_neg hs]

/-- The checked lowering: refuses a program that is not `Ir.IndexedProgram.stateChecked`. -/
def Ir.IndexedProgram.toRust? (name state : String) (p : Ir.IndexedProgram) :
    Except String Rust.IndexedFnDef :=
  if p.stateChecked state then .ok (p.toRust name state)
  else .error Ir.IndexedProgram.uncheckedMessage

theorem Ir.IndexedProgram.toRust?_run (name state : String) (p : Ir.IndexedProgram)
    (f : Rust.IndexedFnDef) (hf : p.toRust? name state = .ok f) (s : List (BitVec 32)) :
    f.run s = p.run s := by
  unfold Ir.IndexedProgram.toRust? at hf
  split at hf
  · next h =>
    cases hf
    exact p.toRust_run name state h s
  · cases hf

theorem Ir.IndexedProgram.toRust?_ok_iff (name state : String) (p : Ir.IndexedProgram) :
    (∃ f, p.toRust? name state = .ok f) ↔ p.stateChecked state = true := by
  unfold Ir.IndexedProgram.toRust?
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

/-- `Ir.IStmt.toWgsl` of every statement (`Ir.iStmtsToWgsl_eq`: it is `List.map`). -/
def Ir.iStmtsToWgsl : List Ir.IStmt → List Wgsl.IStmt
  | [] => []
  | s :: ss => s.toWgsl :: Ir.iStmtsToWgsl ss
end

theorem Ir.iStmtsToWgsl_eq : ∀ ss : List Ir.IStmt, Ir.iStmtsToWgsl ss = ss.map Ir.IStmt.toWgsl
  | [] => rfl
  | s :: ss => by rw [Ir.iStmtsToWgsl, Ir.iStmtsToWgsl_eq ss, List.map_cons]

/-- An indexed program as a WGSL function that updates the array behind
`state: ptr<function, array<u32, N>>`. -/
def Ir.IndexedProgram.toWgsl (name state : String) (p : Ir.IndexedProgram) : Wgsl.IndexedFnDef where
  name := name
  state := state
  len := p.len
  body := p.body.map Ir.IStmt.toWgsl

mutual
theorem Ir.IStmt.declNames_toWgsl : ∀ s : Ir.IStmt, Wgsl.IStmt.declNames s.toWgsl = Ir.IStmt.declNames s
  | .stmt s => Ir.Stmt.declNames_toWgsl s
  | .load _ _ | .store _ _ => rfl
  | .loop i _ body => by
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.declNames, Ir.IStmt.declNames, Ir.iStmtsToWgsl_eq,
      Ir.iDeclNames_toWgsl body]

theorem Ir.iDeclNames_toWgsl : ∀ ss : List Ir.IStmt,
    Wgsl.iDeclNames (ss.map Ir.IStmt.toWgsl) = Ir.iDeclNames ss
  | [] => rfl
  | s :: ss => by
    simp only [List.map_cons, Wgsl.iDeclNames, Ir.iDeclNames, Ir.IStmt.declNames_toWgsl s,
      Ir.iDeclNames_toWgsl ss]
end

mutual
/-- A checked indexed statement runs in WGSL as in the IR, for every behavior out of range. -/
theorem Ir.IStmt.toWgsl_exec (o : Oob) (len : Nat) : ∀ (ctx : Ir.Ctx) (s : Ir.IStmt),
    s.checked len ctx = true → ∀ st, Wgsl.IStmt.exec o st s.toWgsl = Ir.IStmt.exec o st s
  | _, .stmt (.decl n e), h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.exec, Ir.IStmt.exec,
      Ir.Stmt.toWgsl_exec (.decl n e) h.1 st.1]
  | _, .stmt (.assign n e), h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.exec, Ir.IStmt.exec,
      Ir.Stmt.toWgsl_exec (.assign n e) h.1 st.1]
  | _, .stmt (.loop ..), h, _ => by simp [Ir.IStmt.checked] at h
  | _, .load n e, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.exec, Ir.IStmt.exec, e.toWgsl_eval st.1 h.1.1]
  | _, .store e v, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.exec, Ir.IStmt.exec, e.toWgsl_eval st.1 h.1.1,
      v.toWgsl_eval st.1 h.1.2]
  | ctx, .loop i n body, h, st => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have ih := Ir.execIStmts_toWgsl o len ((i, n) :: ctx) body h.2
    have hc : n < 2 ^ 32 ∧ i ∉ Wgsl.iDeclNames (body.map Ir.IStmt.toWgsl) := by
      rw [Ir.iDeclNames_toWgsl]
      refine ⟨h.1.1.1, fun hm => ?_⟩
      have := h.1.2
      simp [hm] at this
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.exec, Ir.IStmt.exec, if_pos hc, Ir.iStmtsToWgsl_eq, ih]

theorem Ir.execIStmts_toWgsl (o : Oob) (len : Nat) : ∀ (ctx : Ir.Ctx) (ss : List Ir.IStmt),
    Ir.iStmtsChecked len ctx ss = true →
    ∀ st, Wgsl.execIStmts o st (ss.map Ir.IStmt.toWgsl) = Ir.execIStmts o st ss
  | _, [], _, _ => rfl
  | ctx, s :: ss, h, st => by
    simp only [Ir.iStmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Wgsl.execIStmts, Ir.execIStmts, Ir.IStmt.toWgsl_exec o len ctx s h.1 st]
    cases Ir.IStmt.exec o st s with
    | none => rfl
    | some st' => exact Ir.execIStmts_toWgsl o len ctx ss h.2 st'
end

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
    Ir.iDeclNames_toWgsl]
  by_cases hs : s.length = p.len
  · rw [if_pos ⟨hs, hpos, hnd, hst⟩, if_pos hs, Ir.execIStmts_toWgsl o p.len [] p.body hb]
  · rw [if_neg (fun h' => hs h'.1), if_neg hs]

mutual
theorem Ir.IStmt.toWgsl_noConstArith (len : Nat) : ∀ (ctx : Ir.Ctx) (s : Ir.IStmt),
    s.checked len ctx = true → s.toWgsl.noConstArith = true
  | _, .stmt (.decl _ e), h => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    exact e.toWgsl_noConstArith h.1
  | _, .stmt (.assign _ e), h => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    exact e.toWgsl_noConstArith h.1
  | _, .stmt (.loop ..), h => by simp [Ir.IStmt.checked] at h
  | _, .load _ e, h => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    exact e.toWgsl_noConstArith h.1.1
  | _, .store e v, h => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.noConstArith, e.toWgsl_noConstArith h.1.1,
      v.toWgsl_noConstArith h.1.2, Bool.and_self]
  | ctx, .loop i n body, h => by
    simp only [Ir.IStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.IStmt.toWgsl, Wgsl.IStmt.noConstArith, Ir.iStmtsToWgsl_eq,
      Ir.iStmts_toWgsl_noConstArith len ((i, n) :: ctx) body h.2]

theorem Ir.iStmts_toWgsl_noConstArith (len : Nat) : ∀ (ctx : Ir.Ctx) (ss : List Ir.IStmt),
    Ir.iStmtsChecked len ctx ss = true → Wgsl.iStmtsNoConstArith (ss.map Ir.IStmt.toWgsl) = true
  | _, [], _ => rfl
  | ctx, s :: ss, h => by
    simp only [Ir.iStmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Wgsl.iStmtsNoConstArith, Ir.IStmt.toWgsl_noConstArith len ctx s h.1,
      Ir.iStmts_toWgsl_noConstArith len ctx ss h.2, Bool.and_self]
end

/-- In the WGSL function lowered from a checked program, no `+` or `*` is a const-expression. -/
theorem Ir.IndexedProgram.toWgsl_noConstArith (name state : String) (p : Ir.IndexedProgram)
    (h : p.checked = true) : (p.toWgsl name state).noConstArith = true := by
  obtain ⟨-, -, hb, -⟩ := Ir.IndexedProgram.checked_parts h
  exact Ir.iStmts_toWgsl_noConstArith p.len [] p.body hb

/-- The checked lowering: refuses a program that is not `Ir.IndexedProgram.stateChecked`. -/
def Ir.IndexedProgram.toWgsl? (name state : String) (p : Ir.IndexedProgram) :
    Except String Wgsl.IndexedFnDef :=
  if p.stateChecked state then .ok (p.toWgsl name state)
  else .error Ir.IndexedProgram.uncheckedMessage

theorem Ir.IndexedProgram.toWgsl?_run (name state : String) (p : Ir.IndexedProgram)
    (f : Wgsl.IndexedFnDef) (hf : p.toWgsl? name state = .ok f) (o : Oob) (s : List (BitVec 32)) :
    f.run o s = p.run s := by
  unfold Ir.IndexedProgram.toWgsl? at hf
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_run name state h o s
  · cases hf

theorem Ir.IndexedProgram.toWgsl?_noConstArith (name state : String) (p : Ir.IndexedProgram)
    (f : Wgsl.IndexedFnDef) (hf : p.toWgsl? name state = .ok f) : f.noConstArith = true := by
  unfold Ir.IndexedProgram.toWgsl? at hf
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_noConstArith name state (Ir.IndexedProgram.stateChecked_parts h).1
  · cases hf

theorem Ir.IndexedProgram.toWgsl?_ok_iff (name state : String) (p : Ir.IndexedProgram) :
    (∃ f, p.toWgsl? name state = .ok f) ↔ p.stateChecked state = true := by
  unfold Ir.IndexedProgram.toWgsl?
  constructor
  · intro ⟨f, hf⟩
    split at hf
    · assumption
    · cases hf
  · intro h
    rw [if_pos h]
    exact ⟨_, rfl⟩

end Evidentc
