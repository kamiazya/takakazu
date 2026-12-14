import Evidentc.Ir.Indexed

/-!
# `u32` indexed programs with `u32` parameters

A `U32ParamProgram` is a `u32` indexed program of the IR (`Evidentc.Ir.IndexedProgram`, the
field `core`: one array of `u32` words updated in place) together with a list of names of `u32`
parameters. The body is the core program's body, unchanged: it reads a parameter by its name, as
it reads a loop counter (`Ir.Expr.var`). There is no statement that can assign a parameter in a
checked program.

This is the `u32` sibling of `Evidentc.Ir.ParamProgram`, with the same names (`runWith`, `run`,
`checked`, `names`, `paramsRead`, `runWith_nil`, `checked_nil`, `runWith_eq_run`).

## Semantics

`U32ParamProgram.runWith o p args s` binds the parameters once, before the body runs, with the
binding of the parameters of the IR (`Evidentc.Ir.bindParams`, every parameter of type `u32`:
immutably in the environment, `none` when the number of arguments differs), and runs the core
body (`Ir.execIStmts`) from that environment instead of the empty one. The IR's semantics,
`U32ParamProgram.run`, is the one with `Oob.trap`, as for `IndexedProgram.run`.

A program with no parameters is its core program (`runWith_nil`, `checked_nil`).

## The check

`U32ParamProgram.checked` is `IndexedProgram.checked` with the parameters added where they
matter: the names of the parameters and of all declarations are distinct and each
`Target.validName`; the body reads only names in scope, starting with the parameters, which are
not mutable (`Ir.iInScope p.params []`); every parameter is read (`paramsRead`: rustc reports an
unread parameter, `unused_variables`, which `-D warnings` makes an error). The bounds of the
indices are those of the core check (`Ir.iStmtsChecked`, with no counter in scope): a parameter
has no interval (`Ir.Expr.bound` knows the loop counters and the recorded declarations only), so
an index that needs one is refused, except through the clamp `select .lt a (.lit m) a f`.
`stateChecked state` adds the name of the array for the lowerings.

`U32ParamProgram.runWith_eq_run`: a checked program has the same result under every `Oob`.

Incubated in experiments/scalar-params (as `ScalarParams.U32Ir`, namespace `ScalarParams`).
-/

namespace Evidentc.Ir

open Evidentc Evidentc.Ir

/-- A `u32` indexed program with `u32` parameters, bound once per run. -/
structure U32ParamProgram where
  params : List String
  core : IndexedProgram
  deriving Repr

/-- The parameters with their type, as `Ir.bindParams` takes them. -/
def U32ParamProgram.typed (ps : List String) : List (String × Ty) := ps.map (·, Ty.u32)

/-- The arguments as `Ir.bindParams` takes them (there is no `f32` argument). -/
def U32ParamProgram.args (vs : List (BitVec 32)) : List (BitVec 32 ⊕ Empty) := vs.map .inl

/-- The words that the program leaves in an array whose words are `s`, from the parameter values
`args`, with `o` for the accesses out of range; `none` unless the parameter names are distinct,
the arguments match the parameters in number, and `s` has `len` words. -/
def U32ParamProgram.runWith (o : Oob) (p : U32ParamProgram) (args s : List (BitVec 32)) :
    Option (List (BitVec 32)) :=
  if p.params.Nodup ∧ s.length = p.core.len then do
    let (env, _) ← bindParams (U32ParamProgram.typed p.params) (U32ParamProgram.args args)
    (execIStmts o (env, s) p.core.body).map (·.2)
  else none

/-- The IR's semantics: an access out of range has no value. -/
def U32ParamProgram.run (p : U32ParamProgram) (args s : List (BitVec 32)) : Option (List (BitVec 32)) :=
  p.runWith Oob.trap args s

/-- A program without parameters, run without arguments, is its core program. -/
theorem U32ParamProgram.runWith_nil (o : Oob) (c : IndexedProgram) (s : List (BitVec 32)) :
    (U32ParamProgram.mk [] c).runWith o [] s = c.runWith o s := by
  simp only [U32ParamProgram.runWith, IndexedProgram.runWith, U32ParamProgram.typed,
    U32ParamProgram.args, List.map_nil, List.nodup_nil, true_and, bindParams]
  split <;> rfl

/-! ## The check -/

/-- The names of the parameters and the declared names. -/
def U32ParamProgram.names (p : U32ParamProgram) : List String :=
  p.params ++ iDeclNames p.core.body

/-- Every parameter is read by the body: its binding before the body may be read (`Ir.iLive`).
The names are distinct in a checked program, so a read of the name is a read of the
parameter. -/
def U32ParamProgram.paramsRead (p : U32ParamProgram) : Bool :=
  p.params.all fun n => iLive n false p.core.body

/-- The program is checked: `IndexedProgram.checked` with the parameters in scope, not mutable,
at the start of the body, their names distinct from all others and valid, and each of them
read. -/
def U32ParamProgram.checked (p : U32ParamProgram) : Bool :=
  decide (0 < p.core.len) && decide (p.core.len < 2 ^ 32) && iStmtsChecked p.core.len [] [] p.core.body &&
    decide p.names.Nodup && p.names.all Target.validName && p.core.valuesRead &&
    iInScope p.params [] p.core.body && p.paramsRead

/-- The check before a lowering with the array named `state`: the program is checked, and
`state` is neither a parameter nor declared by the body, and is `Target.validName`. -/
def U32ParamProgram.stateChecked (p : U32ParamProgram) (state : String) : Bool :=
  p.checked && !p.names.contains state && Target.validName state

/-- The error of the checked lowerings of programs with parameters. -/
def U32ParamProgram.uncheckedMessage : String :=
  IndexedProgram.uncheckedMessage ++ ", or a parameter is named like another parameter, a " ++
  "declaration or the state, or a parameter is read by no statement"

/-- A program without parameters is checked exactly when its core program is. -/
theorem U32ParamProgram.checked_nil (c : IndexedProgram) :
    (U32ParamProgram.mk [] c).checked = c.checked := by
  simp [U32ParamProgram.checked, IndexedProgram.checked, U32ParamProgram.names,
    U32ParamProgram.paramsRead]
  rfl

/-- With the array named `state`, a program without parameters passes the check exactly when its
core program does. -/
theorem U32ParamProgram.stateChecked_nil (c : IndexedProgram) (state : String) :
    (U32ParamProgram.mk [] c).stateChecked state = c.stateChecked state := by
  simp only [U32ParamProgram.stateChecked, IndexedProgram.stateChecked, U32ParamProgram.checked_nil,
    U32ParamProgram.names, List.nil_append]

theorem U32ParamProgram.checked_parts {p : U32ParamProgram} (h : p.checked = true) :
    0 < p.core.len ∧ iStmtsChecked p.core.len [] [] p.core.body = true ∧ p.names.Nodup := by
  simp only [U32ParamProgram.checked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2⟩

/-- The names of a program that passes the check with `state`: the parameters, `state` and the
declared names are all distinct. -/
theorem U32ParamProgram.stateChecked_parts {p : U32ParamProgram} {state : String}
    (h : p.stateChecked state = true) :
    p.checked = true ∧ p.params.Nodup ∧ (p.params ++ [state]).Nodup ∧
      (p.params ++ [state] ++ iDeclNames p.core.body).Nodup ∧
      ∀ n ∈ p.params ++ [state], n ∉ iDeclNames p.core.body := by
  simp only [U32ParamProgram.stateChecked, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq] at h
  obtain ⟨⟨hc, hs⟩, -⟩ := h
  have hnd := (U32ParamProgram.checked_parts hc).2.2
  have hns : state ∉ p.names := fun hm => hs state hm rfl
  simp only [U32ParamProgram.names] at hnd hns
  have hall : (p.params ++ [state] ++ iDeclNames p.core.body).Nodup := by
    rw [List.append_assoc]
    have hnd' := List.pairwise_append.mp hnd
    refine List.pairwise_append.mpr ⟨hnd'.1, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun hm => hns (List.mem_append_right _ hm), hnd'.2.1⟩
    · intro a ha b hb hab
      subst hab
      rcases List.mem_append.mp hb with hb | hb
      · rw [List.mem_singleton.mp hb] at ha
        exact hns (List.mem_append_left _ ha)
      · exact hnd'.2.2 a ha a hb rfl
  have hps := hall.sublist (List.sublist_append_left _ _)
  exact ⟨hc, hps.sublist (List.sublist_append_left _ _), hps,
    hall, fun n hn hd => (List.pairwise_append.mp hall).2.2 n hn n hd rfl⟩

/-! ## Every access of a checked program is in range -/

/-- A checked program has the same result under every behavior out of range, for all parameter
values: the parameters add no index bound, so the proof of `IndexedProgram.runWith_eq_run`
(`Ir.execIStmts_inRange`) applies from the environment that binds them. -/
theorem U32ParamProgram.runWith_eq_run (o : Oob) (p : U32ParamProgram) (h : p.checked = true)
    (args s : List (BitVec 32)) : p.runWith o args s = p.run args s := by
  obtain ⟨-, hb, -⟩ := U32ParamProgram.checked_parts h
  simp only [U32ParamProgram.run, U32ParamProgram.runWith]
  split
  · next hs =>
    cases bindParams (U32ParamProgram.typed p.params) (U32ParamProgram.args args) with
    | none => rfl
    | some ef =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [(execIStmts_inRange o Oob.trap p.core.len [] [] p.core.body hb (ef.1, s)
        ⟨fun n c hc => by simp at hc, hs.2, HoldsAny.nil _⟩).1]
  · rfl

end Evidentc.Ir
