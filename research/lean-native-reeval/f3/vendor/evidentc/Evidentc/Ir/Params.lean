import Evidentc.Ir.F32Indexed

/-!
# `f32` indexed programs with scalar parameters

A `ParamProgram` is an `f32` indexed program of the IR (`Evidentc.Ir.F32IndexedProgram`, the
field `core`) together with a list of scalar parameters, each a name and a type, `u32` or
`f32` (`Evidentc.Ir.Ty`). The body is the core program's body, unchanged: it reads an `f32`
parameter by its name, as it reads a loaded value (`Ir.FExpr.var`), and a `u32` parameter as it
reads a loop counter (`Ir.Expr.var`, inside an `f32` value through `Ir.FExpr.ofU32`). There is
no statement that writes a parameter.

## Semantics

`ParamProgram.runWith ops o p args arrs` binds the parameters once, before the body runs, with
the binding of the parameters of `Ir.F32Program` (`Evidentc.Ir.bindParams`: a `u32`
parameter immutably in the `u32` environment, an `f32` parameter in the `f32` environment,
`none` when the arguments do not match the parameters in number and type), and runs the core
body (`Ir.execFIStmts`) from those environments instead of empty ones. Nothing in the body can
change a parameter, so each parameter has one value for the whole run. The IR's semantics,
`ParamProgram.run`, is the one with `Binary32.rne` and `OobOf.trap`, as for
`F32IndexedProgram.run`.

A program with no parameters is its core program (`ParamProgram.runWith_nil`,
`ParamProgram.checked_nil`).

## The check

`ParamProgram.checked` is `F32IndexedProgram.checked` with the parameters added where they
matter: the names of the parameters, of the arrays and of all declarations are distinct and
each `Target.validName`; the body reads only names in scope, starting with the `u32`
parameters and the `f32` parameters in scope (`Ir.fInScope`); every parameter is read
(`ParamProgram.paramsRead`: rustc reports an unread parameter, `unused_variables`, which
`-D warnings` makes an error). The bounds of the indices are those of the core check
(`Ir.fStmtsChecked`, with no counter in scope): a `u32` parameter has no interval
(`Ir.Expr.bound` knows the loop counters only), so an index that needs one is refused; an
index may still read a parameter through the clamp `select .lt a (.lit m) a f`.

`ParamProgram.runWith_eq_run`: a checked program has the same result under every `OobOf`.

Incubated in experiments/scalar-params (as `ScalarParams.Ir`, namespace `ScalarParams`).
-/

namespace Evidentc.Ir

open Evidentc Evidentc.Ir

/-- An `f32` indexed program with scalar parameters, bound once per run. -/
structure ParamProgram where
  params : List (String × Ty)
  core : F32IndexedProgram
  deriving Repr

/-- The names of the parameters. -/
def ParamProgram.paramNames (p : ParamProgram) : List String := p.params.map (·.1)

section Semantics

variable {F : Type} (ops : Binary32Ops F)

/-- The arrays that the program leaves, from the parameter values `args` (`.inl` for a `u32`,
`.inr` for an `f32` parameter) and the arrays `arrs`, over the binary32 interface `ops` and with
`o` for the accesses out of range; `none` unless the parameter names are distinct, the
arguments match the parameters, and there is one array of `len` values for each array. -/
def ParamProgram.runWith (o : OobOf F) (p : ParamProgram) (args : List (BitVec 32 ⊕ F))
    (arrs : List (List F)) : Option (List (List F)) :=
  if p.paramNames.Nodup ∧ arrs.length = p.core.arrays.length ∧ arrs.all (·.length == p.core.len) then do
    let (env, fenv) ← bindParams p.params args
    (execFIStmts ops o (env, fenv, arrs) p.core.body).map (·.2.2)
  else none

end Semantics

/-- The IR's semantics: `Binary32.rne` on bit patterns, and an access out of range has no
value. -/
def ParamProgram.run (p : ParamProgram) (args : List (BitVec 32 ⊕ BitVec 32))
    (arrs : List (List (BitVec 32))) : Option (List (List (BitVec 32))) :=
  p.runWith Binary32.rne OobOf.trap args arrs

/-- A program without parameters, run without arguments, is its core program. -/
theorem ParamProgram.runWith_nil {F : Type} (ops : Binary32Ops F) (o : OobOf F)
    (c : F32IndexedProgram) (arrs : List (List F)) :
    (ParamProgram.mk [] c).runWith ops o [] arrs = c.runWith ops o arrs := by
  simp only [ParamProgram.runWith, ParamProgram.paramNames, F32IndexedProgram.runWith, List.map_nil,
    List.nodup_nil, true_and, bindParams]
  split <;> rfl

/-! ## The check -/

mutual
/-- The statement reads the `u32` name `n`: in an index, or in a stored value (in a
conversion to `f32`). -/
def stmtReadsU32 (n : String) : FIStmt → Bool
  | .load _ _ e => e.reads n
  | .store _ e v => e.reads n || v.readsU32 n
  | .loop _ _ body => stmtsReadU32 n body

/-- One of the statements reads the `u32` name `n`. -/
def stmtsReadU32 (n : String) : List FIStmt → Bool
  | [] => false
  | s :: ss => stmtReadsU32 n s || stmtsReadU32 n ss
end

/-- Every parameter is read by the body: an `f32` one by a stored value (`Ir.fReads`), a `u32`
one by an index or a stored value (`stmtsReadU32`). The names are distinct in a checked
program, so a read of the name is a read of the parameter. -/
def ParamProgram.paramsRead (p : ParamProgram) : Bool :=
  p.params.all fun (n, t) => match t with
    | .f32 => fReads n p.core.body
    | .u32 => stmtsReadU32 n p.core.body

/-- The names of the parameters with type `t`. -/
def ParamProgram.namesOf (p : ParamProgram) (t : Ty) : List String :=
  (p.params.filter (·.2 == t)).map (·.1)

/-- The names of the parameters, of the arrays and the declared names. -/
def ParamProgram.names (p : ParamProgram) : List String :=
  p.paramNames ++ p.core.names

/-- The program is checked: `F32IndexedProgram.checked` with the parameters in scope at the
start of the body, their names distinct from all others and valid, and each of them read. -/
def ParamProgram.checked (p : ParamProgram) : Bool :=
  decide (0 < p.core.len) && decide (p.core.len < 2 ^ 32) &&
    fStmtsChecked p.core.len (p.core.arrays.map (·.2)) [] p.core.body &&
    decide p.names.Nodup && p.names.all Target.validName && fLoadsRead p.core.body &&
    fInScope (p.namesOf .u32) (p.namesOf .f32) p.core.body && p.paramsRead

/-- The error of the checked lowerings of programs with parameters. -/
def ParamProgram.uncheckedMessage : String :=
  F32IndexedProgram.uncheckedMessage ++ ", or a parameter is named like another parameter, an " ++
  "array or a declaration, or a parameter is read by no statement"

/-- A program without parameters is checked exactly when its core program is. -/
theorem ParamProgram.checked_nil (c : F32IndexedProgram) :
    (ParamProgram.mk [] c).checked = c.checked := by
  simp [ParamProgram.checked, F32IndexedProgram.checked, ParamProgram.names, ParamProgram.paramNames,
    ParamProgram.namesOf, ParamProgram.paramsRead]

theorem ParamProgram.checked_parts {p : ParamProgram} (h : p.checked = true) :
    0 < p.core.len ∧ fStmtsChecked p.core.len (p.core.arrays.map (·.2)) [] p.core.body = true ∧
      p.names.Nodup := by
  simp only [ParamProgram.checked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2⟩

/-- The names of a checked program split as the parameters', the arrays' and the declared
ones, all distinct from each other. -/
theorem ParamProgram.names_parts {p : ParamProgram} (h : p.names.Nodup) :
    p.paramNames.Nodup ∧ (p.paramNames ++ p.core.arrays.map (·.1)).Nodup ∧
      (p.paramNames ++ p.core.arrays.map (·.1) ++ fDeclNames p.core.body).Nodup ∧
      ∀ n ∈ p.paramNames ++ p.core.arrays.map (·.1), n ∉ fDeclNames p.core.body := by
  have h' : (p.paramNames ++ p.core.arrays.map (·.1) ++ fDeclNames p.core.body).Nodup := by
    simpa [ParamProgram.names, F32IndexedProgram.names, List.append_assoc] using h
  have hpa := h'.sublist (List.sublist_append_left _ _)
  exact ⟨hpa.sublist (List.sublist_append_left _ _), hpa, h',
    fun n hn hd => (List.pairwise_append.mp h').2.2 n hn n hd rfl⟩

/-! ## Every access of a checked program is in range -/

/-- A checked program has the same result under every behavior out of range, over every
binary32 interface and for all parameter values: the parameters add no index, so the proof of
`F32IndexedProgram.runWith_eq_run` (`Ir.execFIStmts_inRange`) applies from the environments that
bind them. -/
theorem ParamProgram.runWith_eq_run {F : Type} (ops : Binary32Ops F) (o : OobOf F)
    (p : ParamProgram) (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) (arrs : List (List F)) :
    p.runWith ops o args arrs = p.runWith ops OobOf.trap args arrs := by
  obtain ⟨-, hb, -⟩ := ParamProgram.checked_parts h
  simp only [ParamProgram.runWith]
  split
  · next hs =>
    have hl : ∀ a ∈ arrs, a.length = p.core.len := by
      intro a ha
      have := List.all_eq_true.mp hs.2.2 a ha
      simpa using this
    cases bindParams p.params args with
    | none => rfl
    | some ef =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [(execFIStmts_inRange ops o OobOf.trap p.core.len _ [] p.core.body hb (ef.1, ef.2, arrs)
        ⟨fun n c hc => by simp at hc, hl⟩).1]
  · rfl

end Evidentc.Ir
