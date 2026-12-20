import Evidentc.Ir.F32Indexed
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Target.RustF32Indexed
import Evidentc.Target.WgslF32Indexed

/-!
# Lowering `f32` indexed programs to Rust and WGSL

An `Ir.F32IndexedProgram` of length `N` with the arrays `cur` (read only) and `prev`
(writable) becomes

```
pub fn NAME(cur: &[f32; N], prev: &mut [f32; N]) {   fn NAME(cur: ptr<function, array<f32, N>>,
                                                             prev: ptr<function, array<f32, N>>) {
    let x = cur[e as usize];                             let x = (*cur)[e];
    prev[e as usize] = v;                                (*prev)[e] = v;
    for i in 0..Mu32 { ... }                             for (var i = 0u; i < Mu; i++) { ... }
}                                                     }
```

(`Evidentc.Rust.FIndexedFnDef`, `Evidentc.Wgsl.FIndexedFnDef`): an index is lowered as by
`Ir.Expr.toRust` and `Ir.Expr.toWgsl`, a stored value as by `Ir.FExpr.toRust` and
`Ir.FExpr.toWgsl`, a `load` to an immutable binding of the indexed value, a `store` to an
assignment to it, and a `loop` to the target's counted loop.

* `Ir.F32IndexedProgram.toRust_runWith`: for every checked program, every binary32 interface
  `ops` and all arrays, the Rust function leaves the arrays that the IR program leaves over
  `ops` with `OobOf.trap` (both `none` included); `Ir.F32IndexedProgram.toRust_run` is the
  case of `Binary32.rne`, the IR's semantics. Rust panics on an index out of range, which
  its semantics gives no value, so whenever the IR program returns arrays, no index of the
  Rust function is out of range.
* `Ir.F32IndexedProgram.toWgsl_runWith`: the same for WGSL, for every behavior `o` of an
  access out of range (`Evidentc.OobOf`), which does not change the result, since no access of
  a checked program is out of range (`Ir.F32IndexedProgram.runWith_eq_run`);
  `Ir.F32IndexedProgram.toWgsl_run` is the case of `Binary32.rne`.
* `Ir.F32IndexedProgram.toWgsl_noConstArith`: no `+`, `-`, `*` or `/` of the WGSL function is
  a const-expression.

That a target's `f32` arithmetic is the IR's (`Binary32.rne`) is not part of these theorems:
they hold for every binary32 interface, and which one a compiler and a machine implement is
an assumption, as for `Ir.F32Program` (WGSL in particular allows other roundings, see
`Evidentc.Wgsl`).

`toRust?`, `toWgsl?` and their `_runWith`, `_noConstArith` and `_ok_iff` theorems are the
checked lowerings.

This module depends on Lean core only.
-/

namespace Evidentc

/-! ## Rust -/

mutual
def Ir.FIStmt.toRust : Ir.FIStmt → Rust.FIStmt
  | .load n a e => .load n a e.toRust
  | .store a e v => .store a e.toRust v.toRust
  | .loop i n body => .forRange i n (Ir.fStmtsToRust body)

/-- `Ir.FIStmt.toRust` of every statement (`Ir.fStmtsToRust_eq`: it is `List.map`). -/
def Ir.fStmtsToRust : List Ir.FIStmt → List Rust.FIStmt
  | [] => []
  | s :: ss => s.toRust :: Ir.fStmtsToRust ss
end

theorem Ir.fStmtsToRust_eq : ∀ ss : List Ir.FIStmt, Ir.fStmtsToRust ss = ss.map Ir.FIStmt.toRust
  | [] => rfl
  | s :: ss => by rw [Ir.fStmtsToRust, Ir.fStmtsToRust_eq ss, List.map_cons]

/-- An `f32` indexed program as a Rust function with one array reference per array.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toRust?`. -/
def Ir.F32IndexedProgram.toRust (name : String) (p : Ir.F32IndexedProgram) : Rust.FIndexedFnDef where
  name := name
  arrays := p.arrays
  len := p.len
  body := p.body.map Ir.FIStmt.toRust

mutual
theorem Ir.FIStmt.declNames_toRust : ∀ s : Ir.FIStmt, Rust.FIStmt.declNames s.toRust = Ir.FIStmt.declNames s
  | .load _ _ _ | .store _ _ _ => rfl
  | .loop i _ body => by
    simp only [Ir.FIStmt.toRust, Rust.FIStmt.declNames, Ir.FIStmt.declNames, Ir.fStmtsToRust_eq,
      Ir.fDeclNames_toRust body]

theorem Ir.fDeclNames_toRust : ∀ ss : List Ir.FIStmt,
    Rust.fDeclNames (ss.map Ir.FIStmt.toRust) = Ir.fDeclNames ss
  | [] => rfl
  | s :: ss => by
    simp only [List.map_cons, Rust.fDeclNames, Ir.fDeclNames, Ir.FIStmt.declNames_toRust s,
      Ir.fDeclNames_toRust ss]
end

section Rust

variable {F : Type} (ops : Binary32Ops F)

mutual
/-- A checked statement runs in Rust as in the IR, over every binary32 interface, where an
access out of range has no value in both. -/
theorem Ir.FIStmt.toRust_exec (len : Nat) (ws : List Bool) : ∀ (ctx : Ir.Ctx) (s : Ir.FIStmt),
    s.checked len ws ctx = true →
    ∀ st, Rust.FIStmt.exec ops ws st s.toRust = Ir.FIStmt.exec ops OobOf.trap st s
  | _, .load n a e, h, st => by
    simp only [Ir.FIStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.FIStmt.toRust, Rust.FIStmt.exec, Ir.FIStmt.exec, e.toRust_eval st.1 h.1.1]
  | _, .store a e v, h, st => by
    simp only [Ir.FIStmt.checked, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Ir.FIStmt.toRust, Rust.FIStmt.exec, Ir.FIStmt.exec, e.toRust_eval st.1 h.1.1.1,
      v.toRust_evalF32 ops st.1 st.2.1 h.1.2, h.2]
  | ctx, .loop i n body, h, st => by
    simp only [Ir.FIStmt.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := Ir.execFIStmts_toRust len ws ((i, n) :: ctx) body h.2
    simp only [Ir.FIStmt.toRust, Rust.FIStmt.exec, Ir.FIStmt.exec, if_pos h.1.1, Ir.fStmtsToRust_eq, ih]

theorem Ir.execFIStmts_toRust (len : Nat) (ws : List Bool) : ∀ (ctx : Ir.Ctx) (ss : List Ir.FIStmt),
    Ir.fStmtsChecked len ws ctx ss = true →
    ∀ st, Rust.execFIStmts ops ws st (ss.map Ir.FIStmt.toRust) = Ir.execFIStmts ops OobOf.trap st ss
  | _, [], _, _ => rfl
  | ctx, s :: ss, h, st => by
    simp only [Ir.fStmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Rust.execFIStmts, Ir.execFIStmts, Ir.FIStmt.toRust_exec len ws ctx s h.1 st]
    cases Ir.FIStmt.exec ops OobOf.trap st s with
    | none => rfl
    | some st' => exact Ir.execFIStmts_toRust len ws ctx ss h.2 st'
end

end Rust

/-- The names of the arrays and the declared names of a checked program: the array names are
distinct and none is declared. -/
theorem Ir.F32IndexedProgram.names_parts {p : Ir.F32IndexedProgram} (h : p.names.Nodup) :
    (p.arrays.map (·.1)).Nodup ∧ ∀ n ∈ p.arrays.map (·.1), n ∉ Ir.fDeclNames p.body := by
  simp only [Ir.F32IndexedProgram.names, List.Nodup, List.pairwise_append] at h
  exact ⟨h.1, fun n hn hd => h.2.2 n hn n hd rfl⟩

/-- For every checked program, every binary32 interface `ops` and all arrays, the Rust
function leaves the arrays that the IR program leaves over `ops` (both `none` included). An
index out of range panics in Rust and has no value in the IR with `OobOf.trap`, so whenever
the IR program returns arrays, no index of the Rust function is out of range. -/
theorem Ir.F32IndexedProgram.toRust_runWith {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32IndexedProgram) (h : p.checked = true) (arrs : List (List F)) :
    (p.toRust name).run ops arrs = p.runWith ops OobOf.trap arrs := by
  obtain ⟨-, -, hb, hnd⟩ := Ir.F32IndexedProgram.checked_parts h
  obtain ⟨hn1, hn2⟩ := Ir.F32IndexedProgram.names_parts hnd
  simp only [Rust.FIndexedFnDef.run, Ir.F32IndexedProgram.runWith, Ir.F32IndexedProgram.toRust,
    Ir.fDeclNames_toRust]
  by_cases hs : arrs.length = p.arrays.length ∧ arrs.all (·.length == p.len)
  · rw [if_pos ⟨hs.1, hs.2, hn1, hn2⟩, if_pos hs, Ir.execFIStmts_toRust ops p.len _ [] p.body hb]
  · rw [if_neg (fun h' => hs ⟨h'.1, h'.2.1⟩), if_neg hs]

/-- The case of the IR's semantics: the Rust function read in IEEE 754 binary32 with
round-to-nearest-even leaves the arrays of `Ir.F32IndexedProgram.run`. -/
theorem Ir.F32IndexedProgram.toRust_run (name : String) (p : Ir.F32IndexedProgram)
    (h : p.checked = true) (arrs : List (List (BitVec 32))) :
    (p.toRust name).run Binary32.rne arrs = p.run arrs :=
  p.toRust_runWith Binary32.rne name h arrs

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.F32IndexedProgram.checked`. -/
def Ir.F32IndexedProgram.toRust? (name : String) (p : Ir.F32IndexedProgram) :
    Except String Rust.FIndexedFnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toRust name)
    else .error Ir.F32IndexedProgram.uncheckedMessage

/-- What `toRust?` emits has a `Target.validName` function name. -/
theorem Ir.F32IndexedProgram.toRust?_validName {name : String} {p} {f}
    (h : Ir.F32IndexedProgram.toRust? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.F32IndexedProgram.toRust? at h; exact h)

theorem Ir.F32IndexedProgram.toRust?_runWith {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32IndexedProgram) (f : Rust.FIndexedFnDef) (hf : p.toRust? name = .ok f)
    (arrs : List (List F)) : f.run ops arrs = p.runWith ops OobOf.trap arrs := by
  unfold Ir.F32IndexedProgram.toRust? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toRust_runWith ops name h arrs
  · cases hf

theorem Ir.F32IndexedProgram.toRust?_ok_iff (name : String) (p : Ir.F32IndexedProgram) :
    (∃ f, p.toRust? name = .ok f) ↔ p.checked = true ∧ Target.validName name = true := by
  unfold Ir.F32IndexedProgram.toRust?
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
def Ir.FIStmt.toWgsl : Ir.FIStmt → Wgsl.FIStmt
  | .load n a e => .load n a e.toWgsl
  | .store a e v => .store a e.toWgsl v.toWgsl
  | .loop i n body => .forRange i n (Ir.fStmtsToWgsl body)

/-- `Ir.FIStmt.toWgsl` of every statement (`Ir.fStmtsToWgsl_eq`: it is `List.map`). -/
def Ir.fStmtsToWgsl : List Ir.FIStmt → List Wgsl.FIStmt
  | [] => []
  | s :: ss => s.toWgsl :: Ir.fStmtsToWgsl ss
end

theorem Ir.fStmtsToWgsl_eq : ∀ ss : List Ir.FIStmt, Ir.fStmtsToWgsl ss = ss.map Ir.FIStmt.toWgsl
  | [] => rfl
  | s :: ss => by rw [Ir.fStmtsToWgsl, Ir.fStmtsToWgsl_eq ss, List.map_cons]

/-- An `f32` indexed program as a WGSL function with one pointer parameter per array.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toWgsl?`. -/
def Ir.F32IndexedProgram.toWgsl (name : String) (p : Ir.F32IndexedProgram) : Wgsl.FIndexedFnDef where
  name := name
  arrays := p.arrays.map (·.1)
  len := p.len
  body := p.body.map Ir.FIStmt.toWgsl

mutual
theorem Ir.FIStmt.declNames_toWgsl : ∀ s : Ir.FIStmt, Wgsl.FIStmt.declNames s.toWgsl = Ir.FIStmt.declNames s
  | .load _ _ _ | .store _ _ _ => rfl
  | .loop i _ body => by
    simp only [Ir.FIStmt.toWgsl, Wgsl.FIStmt.declNames, Ir.FIStmt.declNames, Ir.fStmtsToWgsl_eq,
      Ir.fDeclNames_toWgsl body]

theorem Ir.fDeclNames_toWgsl : ∀ ss : List Ir.FIStmt,
    Wgsl.fDeclNames (ss.map Ir.FIStmt.toWgsl) = Ir.fDeclNames ss
  | [] => rfl
  | s :: ss => by
    simp only [List.map_cons, Wgsl.fDeclNames, Ir.fDeclNames, Ir.FIStmt.declNames_toWgsl s,
      Ir.fDeclNames_toWgsl ss]
end

section Wgsl

variable {F : Type} (ops : Binary32Ops F)

mutual
/-- A checked statement runs in WGSL as in the IR, over every binary32 interface and for every
behavior out of range. -/
theorem Ir.FIStmt.toWgsl_exec (o : OobOf F) (len : Nat) (ws : List Bool) : ∀ (ctx : Ir.Ctx) (s : Ir.FIStmt),
    s.checked len ws ctx = true → ∀ st, Wgsl.FIStmt.exec ops o st s.toWgsl = Ir.FIStmt.exec ops o st s
  | _, .load n a e, h, st => by
    simp only [Ir.FIStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.FIStmt.toWgsl, Wgsl.FIStmt.exec, Ir.FIStmt.exec, e.toWgsl_eval st.1 h.1.1]
  | _, .store a e v, h, st => by
    simp only [Ir.FIStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.FIStmt.toWgsl, Wgsl.FIStmt.exec, Ir.FIStmt.exec, e.toWgsl_eval st.1 h.1.1.1,
      v.toWgsl_evalF32 ops st.1 st.2.1 h.1.2]
  | ctx, .loop i n body, h, st => by
    simp only [Ir.FIStmt.checked, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have ih := Ir.execFIStmts_toWgsl o len ws ((i, n) :: ctx) body h.2
    have hc : n < 2 ^ 32 ∧ i ∉ Wgsl.fDeclNames (body.map Ir.FIStmt.toWgsl) := by
      rw [Ir.fDeclNames_toWgsl]
      refine ⟨h.1.1, fun hm => ?_⟩
      have := h.1.2
      simp [hm] at this
    simp only [Ir.FIStmt.toWgsl, Wgsl.FIStmt.exec, Ir.FIStmt.exec, if_pos hc, Ir.fStmtsToWgsl_eq, ih]

theorem Ir.execFIStmts_toWgsl (o : OobOf F) (len : Nat) (ws : List Bool) :
    ∀ (ctx : Ir.Ctx) (ss : List Ir.FIStmt), Ir.fStmtsChecked len ws ctx ss = true →
    ∀ st, Wgsl.execFIStmts ops o st (ss.map Ir.FIStmt.toWgsl) = Ir.execFIStmts ops o st ss
  | _, [], _, _ => rfl
  | ctx, s :: ss, h, st => by
    simp only [Ir.fStmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Wgsl.execFIStmts, Ir.execFIStmts, Ir.FIStmt.toWgsl_exec o len ws ctx s h.1 st]
    cases Ir.FIStmt.exec ops o st s with
    | none => rfl
    | some st' => exact Ir.execFIStmts_toWgsl o len ws ctx ss h.2 st'
end

end Wgsl

/-- For every checked program, every binary32 interface `ops`, every behavior `o` of an access
out of range and all arrays, the WGSL function leaves the arrays that the IR program leaves
over `ops` with `OobOf.trap` (both `none` included). The result does not depend on `o`:
whichever outcome of an out-of-bounds access WGSL allows an implementation (§ 6.5.7), none
arises, since no access of a checked program is out of range
(`Ir.F32IndexedProgram.runWith_eq_run`). -/
theorem Ir.F32IndexedProgram.toWgsl_runWith {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32IndexedProgram) (h : p.checked = true) (o : OobOf F) (arrs : List (List F)) :
    (p.toWgsl name).run ops o arrs = p.runWith ops OobOf.trap arrs := by
  obtain ⟨hpos, -, hb, hnd⟩ := Ir.F32IndexedProgram.checked_parts h
  rw [← p.runWith_eq_run ops o h]
  simp only [Wgsl.FIndexedFnDef.run, Ir.F32IndexedProgram.runWith, Ir.F32IndexedProgram.toWgsl,
    Ir.fDeclNames_toWgsl, List.length_map]
  have hnd' : (p.arrays.map (·.1) ++ Ir.fDeclNames p.body).Nodup := hnd
  by_cases hs : arrs.length = p.arrays.length ∧ arrs.all (·.length == p.len)
  · rw [if_pos ⟨hs.1, hs.2, hpos, hnd'⟩, if_pos hs, Ir.execFIStmts_toWgsl ops o p.len _ [] p.body hb]
  · rw [if_neg (fun h' => hs ⟨h'.1, h'.2.1⟩), if_neg hs]

/-- The case of the IR's semantics: the WGSL function read in IEEE 754 binary32 with
round-to-nearest-even leaves the arrays of `Ir.F32IndexedProgram.run`, for every behavior out
of range. -/
theorem Ir.F32IndexedProgram.toWgsl_run (name : String) (p : Ir.F32IndexedProgram)
    (h : p.checked = true) (o : OobOf (BitVec 32)) (arrs : List (List (BitVec 32))) :
    (p.toWgsl name).run Binary32.rne o arrs = p.run arrs :=
  p.toWgsl_runWith Binary32.rne name h o arrs

mutual
theorem Ir.FIStmt.toWgsl_noConstArith (len : Nat) (ws : List Bool) : ∀ (ctx : Ir.Ctx) (s : Ir.FIStmt),
    s.checked len ws ctx = true → s.toWgsl.noConstArith = true
  | _, .load _ _ e, h => by
    simp only [Ir.FIStmt.checked, Bool.and_eq_true] at h
    exact e.toWgsl_noConstArith h.1.1
  | _, .store _ e v, h => by
    simp only [Ir.FIStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.FIStmt.toWgsl, Wgsl.FIStmt.noConstArith, e.toWgsl_noConstArith h.1.1.1,
      v.toWgsl_noConstArith h.1.2, Bool.and_self]
  | ctx, .loop i n body, h => by
    simp only [Ir.FIStmt.checked, Bool.and_eq_true] at h
    simp only [Ir.FIStmt.toWgsl, Wgsl.FIStmt.noConstArith, Ir.fStmtsToWgsl_eq,
      Ir.fStmts_toWgsl_noConstArith len ws ((i, n) :: ctx) body h.2]

theorem Ir.fStmts_toWgsl_noConstArith (len : Nat) (ws : List Bool) : ∀ (ctx : Ir.Ctx) (ss : List Ir.FIStmt),
    Ir.fStmtsChecked len ws ctx ss = true → Wgsl.fStmtsNoConstArith (ss.map Ir.FIStmt.toWgsl) = true
  | _, [], _ => rfl
  | ctx, s :: ss, h => by
    simp only [Ir.fStmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Wgsl.fStmtsNoConstArith, Ir.FIStmt.toWgsl_noConstArith len ws ctx s h.1,
      Ir.fStmts_toWgsl_noConstArith len ws ctx ss h.2, Bool.and_self]
end

/-- In the WGSL function lowered from a checked program, no `+`, `-`, `*` or `/` is a
const-expression. -/
theorem Ir.F32IndexedProgram.toWgsl_noConstArith (name : String) (p : Ir.F32IndexedProgram)
    (h : p.checked = true) : (p.toWgsl name).noConstArith = true := by
  obtain ⟨-, -, hb, -⟩ := Ir.F32IndexedProgram.checked_parts h
  exact Ir.fStmts_toWgsl_noConstArith p.len _ [] p.body hb

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.F32IndexedProgram.checked`. -/
def Ir.F32IndexedProgram.toWgsl? (name : String) (p : Ir.F32IndexedProgram) :
    Except String Wgsl.FIndexedFnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toWgsl name)
    else .error Ir.F32IndexedProgram.uncheckedMessage

/-- What `toWgsl?` emits has a `Target.validName` function name. -/
theorem Ir.F32IndexedProgram.toWgsl?_validName {name : String} {p} {f}
    (h : Ir.F32IndexedProgram.toWgsl? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.F32IndexedProgram.toWgsl? at h; exact h)

theorem Ir.F32IndexedProgram.toWgsl?_runWith {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32IndexedProgram) (f : Wgsl.FIndexedFnDef) (hf : p.toWgsl? name = .ok f) (o : OobOf F)
    (arrs : List (List F)) : f.run ops o arrs = p.runWith ops OobOf.trap arrs := by
  unfold Ir.F32IndexedProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_runWith ops name h o arrs
  · cases hf

theorem Ir.F32IndexedProgram.toWgsl?_noConstArith (name : String) (p : Ir.F32IndexedProgram)
    (f : Wgsl.FIndexedFnDef) (hf : p.toWgsl? name = .ok f) : f.noConstArith = true := by
  unfold Ir.F32IndexedProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_noConstArith name h
  · cases hf

theorem Ir.F32IndexedProgram.toWgsl?_ok_iff (name : String) (p : Ir.F32IndexedProgram) :
    (∃ f, p.toWgsl? name = .ok f) ↔ p.checked = true ∧ Target.validName name = true := by
  unfold Ir.F32IndexedProgram.toWgsl?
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

-- `b[i + 1] = a[(i + 1) - 1] + a[i + 2]` for the middle cell of 3, with `(i + 1) - 1` written as
-- the wrapping sum `(i + 1) + (2^32 - 1)`, lowered and printed.
private def middleSum : Ir.F32IndexedProgram :=
  ⟨3, [("a", false), ("b", true)],
    [.loop "i" 1 [.load "l" 0 (.add (.add (.var "i") (.lit 1)) (.lit 0xFFFFFFFF)),
      .load "r" 0 (.add (.var "i") (.lit 2)),
      .store 1 (.add (.var "i") (.lit 1)) (.add (.var "l") (.var "r"))]]⟩

#guard (middleSum.toRust "middle").print = "pub fn middle(a: &[f32; 3], b: &mut [f32; 3]) {\n" ++
  "    for i in 0..1u32 {\n" ++
  "        let l = a[i.wrapping_add(1u32).wrapping_add(4294967295u32) as usize];\n" ++
  "        let r = a[i.wrapping_add(2u32) as usize];\n" ++
  "        b[i.wrapping_add(1u32) as usize] = (l) + (r);\n" ++
  "    }\n}"
#guard (middleSum.toWgsl "middle").print =
  "fn middle(a: ptr<function, array<f32, 3>>, b: ptr<function, array<f32, 3>>) {\n" ++
  "    for (var i = 0u; i < 1u; i++) {\n" ++
  "        let l = (*a)[(i + 1u) + 4294967295u];\n" ++
  "        let r = (*a)[i + 2u];\n" ++
  "        (*b)[i + 1u] = (l) + (r);\n" ++
  "    }\n}"
#guard (middleSum.toRust "middle").run Binary32.rne [[0x3F800000, 0, 0x40000000], [0, 0, 0]] =
  middleSum.run [[0x3F800000, 0, 0x40000000], [0, 0, 0]]
#guard (middleSum.toWgsl "middle").run Binary32.rne OobOf.trap [[0x3F800000, 0, 0x40000000], [0, 0, 0]] =
  middleSum.run [[0x3F800000, 0, 0x40000000], [0, 0, 0]]


/-! ## Refused function names

The function name is printed verbatim, so the checked lowerings refuse a name that is not
`Target.validName` (`Target.checkName`), before they check the program. Each `example` below
is checked by the kernel, on a program that the lowering accepts with a valid name: a name
that would end the function and start another, the empty name, two keywords and a name with
upper case letters are refused with `Target.invalidNameMessage`, and with a valid name the
checked lowering returns the unchecked one. -/

example : ["f(x: u32) -> u32 { 0 }\npub fn g", "", "fn", "loop", "CamelCase"].all (fun n =>
    (match middleSum.toRust? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match middleSum.toWgsl? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false)) = true := by
  decide +kernel
example : middleSum.toRust? "middle" = .ok (middleSum.toRust "middle") := rfl
example : middleSum.toWgsl? "middle" = .ok (middleSum.toWgsl "middle") := rfl

end Evidentc
