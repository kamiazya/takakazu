import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Ir.IndexedLower

/-!
# The check of the `u32` IR, split by where each restriction comes from

`Evidentc.Ir.Expr.checked` and `Evidentc.Ir.Program.checked` are conjunctions of restrictions
of different origin: some keep every operation in the domain where the IR's `u32` operations
and every target's agree (a non-zero divisor, a loop count that fits a `u32`), some bound the
amount of a shift or rotation below `32`, which Rust and WGSL need, some are Rust's
(rustc's E0689 for a method call on an integer literal of unknown type, the
`unused_comparisons` and unused-value lints, Rust keywords), and some are WGSL's (const-expression
rules, the emulation of a rotation by two shifts, a second declaration of a name, WGSL keywords,
reserved words and predeclared names).

Here every conjunct becomes an `Issue`: the operation that raises it and a `Reason`, whose
`Reason.scope` says whose restriction it is (`Scope.ir` for every target, `Scope.rustAndWgsl`
for Rust's and WGSL's, `Scope.rust`, `Scope.wgsl`) and whose `Reason.semantic` says whether a
lowering theorem of `Ir.Program` needs it (the
target's AST semantics gives the operation no value, or another value, without it) or only the
tool (rustc's lints, naga's const-expression and redeclaration rules, which the AST semantics
does not model). `Expr.issues`, `stmtsIssues` and `Program.issues` list the issues of a term;
`Expr.irValid`, `Expr.rustLegal`, `Expr.wgslLegal` and the `Program` versions say that a term
has none of the scope.

`Expr.checked_iff_split` and `Program.checked_iff_split` prove that the existing check holds
exactly when the three predicates hold: the split loses nothing and adds nothing.

`Scope.ir` is not a property of the IR's semantics, which gives every operation a value
(`BitVec` shifts by `32` or more give `0`, `x % 0 = x`): it is the part of the restrictions
that no target is known to do without, the portable domain of the operations, together with the
naming and scope rules of the IR. The amount bounds of shifts and rotations are not in it: a
target can define a shift by `40` (Go does), so they are `Scope.rustAndWgsl`, which
`Scope.is` counts as Rust's own and as WGSL's own. `Expr.rustLegal` therefore includes them, and
so does `Expr.wgslLegal`.
-/

namespace Evidentc.Backend

open Evidentc Evidentc.Ir

/-- A target of the shared lowerings. -/
inductive Target where
  | rust
  | wgsl
  deriving DecidableEq, Repr

/-- Whose restriction a reason is: every target's (`ir`), Rust's and WGSL's but not every
target's (`rustAndWgsl`), Rust's alone or WGSL's alone. -/
inductive Scope where
  | ir
  | rust
  | wgsl
  | rustAndWgsl
  deriving DecidableEq, Repr

/-- `s.is s'`: a restriction of scope `s` is one of scope `s'`. That is the same scope, or
`rustAndWgsl` and either `rust` or `wgsl`: a restriction of both targets is each target's own.
A `Bool` that `simp` evaluates on constructors. -/
def Scope.is : Scope → Scope → Bool
  | .ir, .ir | .rust, .rust | .wgsl, .wgsl | .rustAndWgsl, .rustAndWgsl => true
  | .rustAndWgsl, .rust | .rustAndWgsl, .wgsl => true
  | _, _ => false

/-- A restriction of the IR check of `u32` programs, as a reason code. -/
inductive Reason where
  /-- A constant shift amount is `32` or more: rustc's `arithmetic_overflow` lint and naga
  reject it, and both ASTs' semantics give it no value. -/
  | shiftAmountRange
  /-- A rotation amount is `32` or more: the Rust AST gives `rotate_left` a value only below
  `32`, and the WGSL emulation shifts by `32 - k`. -/
  | rotationAmountRange
  /-- The divisor of a `/` or `%` is not shown to be non-zero (`Ir.Expr.nonZero`): Rust panics,
  WGSL gives `a` or `0` or rejects a constant `0`; neither AST gives it a value. -/
  | divisorNotNonZero
  /-- The amount of a shift by an expression is not shown to be below `32`
  (`Ir.Expr.below32`): Rust panics in a debug build, WGSL takes it modulo `32`. -/
  | shiftByAmountRange
  /-- A loop count is `2^32` or more: the count is printed as a `u32` literal. -/
  | loopCountRange
  /-- A parameter or declared name is not a lower snake case ASCII name. -/
  | nameNotLowerSnake
  /-- A name is read outside its scope or a non-variable is assigned (rustc E0425, E0384;
  naga: no definition in scope). -/
  | nameOutOfScope
  /-- The receiver of a method call (`wrapping_add`, `wrapping_sub`, `wrapping_mul`,
  `rotate_left`) reads no variable. The Rust AST gives such a call no value, after rustc's
  E0689 for a receiver of unknown type such as an unsuffixed literal; the printer writes every
  literal with the suffix `u32`, so for the printed code the rule is stricter than rustc
  (`Evidentc.Rust`). It is a restriction of the Rust AST's semantics, which its lowering
  theorem needs, rather than of rustc. -/
  | rustUntypedReceiver
  /-- A comparison `a < 0` or `0xFFFFFFFF < b`, always false: rustc's `unused_comparisons`
  lint, an error under `-D warnings`. -/
  | rustUselessComparison
  /-- A name is a strict, reserved or weak keyword of Rust. -/
  | rustKeyword
  /-- A declaration or assignment writes a value that nothing reads: rustc's
  `unused_variables`, `unused_assignments` and `self_assignment` lints. -/
  | rustUnusedValue
  /-- A `+`, `-`, `*` or `/` whose left operand reads no variable may be a const-expression,
  whose overflow is a shader-creation error; the WGSL AST gives it no value. -/
  | wgslConstArith
  /-- A shift or rotation whose left operand reads no variable may be a const-expression, whose
  shifted-out bits are a shader-creation error; the WGSL AST semantics does not model it. -/
  | wgslConstShift
  /-- A rotation by `0`: WGSL has no rotation, and its emulation `(a << k) ^ (a >> (32 - k))`
  is a shift by `32` for `k = 0`. -/
  | wgslRotationEmulation
  /-- A loop body declares the loop's counter, which the WGSL `for` declares with `var`. -/
  | wgslLoopRedeclaresCounter
  /-- A name is a keyword, reserved word or predeclared identifier of WGSL. -/
  | wgslReservedName
  /-- A name is declared twice, or with the name of a parameter (naga: redefinition). -/
  | wgslRedeclaration
  /-- A program of several result words has none: WGSL's array type needs at least one
  element (naga: array element count must be positive), and the WGSL AST of the array
  functions gives such a function no value. Rust's `[u32; 0]` is a type. -/
  | wgslEmptyArray
  /-- An update in place has not as many results as parameters: the words stored back are not
  the words read from the state array. -/
  | stateArity
  /-- The name of the state array is a parameter or is declared by the body, so a read or the
  store would not reach the array. -/
  | stateNameCaptured
  deriving DecidableEq, Repr

/-- Whose restriction the reason is. -/
def Reason.scope : Reason → Scope
  | .divisorNotNonZero | .loopCountRange | .nameNotLowerSnake | .nameOutOfScope | .stateArity
  | .stateNameCaptured => .ir
  | .shiftAmountRange | .rotationAmountRange | .shiftByAmountRange => .rustAndWgsl
  | .rustUntypedReceiver | .rustUselessComparison | .rustKeyword | .rustUnusedValue => .rust
  | .wgslConstArith | .wgslConstShift | .wgslRotationEmulation | .wgslLoopRedeclaresCounter
  | .wgslReservedName | .wgslRedeclaration | .wgslEmptyArray => .wgsl

/-- The lowering theorems of the `u32` family `Ir.Program` need the reason (the target AST's
semantics depends on it); `false` means that only the tool needs it for that family, so it is
tested on the emitted files, not proven. Whether a reason is needed depends on the family: the
lowering theorems of `Ir.ArrayProgram` also need `wgslRedeclaration`, which is `false` here
(`Reason.arraySemFor`). -/
def Reason.semantic : Reason → Bool
  | .shiftAmountRange | .rotationAmountRange | .divisorNotNonZero | .shiftByAmountRange
  | .loopCountRange | .rustUntypedReceiver | .wgslConstArith | .wgslRotationEmulation
  | .wgslLoopRedeclaresCounter | .wgslEmptyArray | .stateArity | .stateNameCaptured => true
  | .nameNotLowerSnake | .nameOutOfScope | .rustUselessComparison | .rustKeyword
  | .rustUnusedValue | .wgslConstShift | .wgslReservedName | .wgslRedeclaration => false

/-- The reason restricts programs for target `t`: it is every target's or `t`'s own (which
includes a restriction of both Rust and WGSL, `Scope.is`). -/
def Reason.appliesTo (r : Reason) : Target → Bool
  | .rust => r.scope.is .ir || r.scope.is .rust
  | .wgsl => r.scope.is .ir || r.scope.is .wgsl

/-- The reason applies to `t` and the lowering theorems of `t` need it. -/
def Reason.semFor (t : Target) (r : Reason) : Bool := r.appliesTo t && r.semantic

/-- An operation or a part of a program that an issue is about. -/
inductive Op where
  | xor | and | or | not | shl | shr | add | sub | mul | rotl | rem | div | shlBy | shrBy
  | select | loop
  /-- The parameter and declared names. -/
  | names
  /-- The declarations and assignments, as bindings. -/
  | bindings
  /-- The result words of a program of several results (`Ir.ArrayProgram`). -/
  | results
  /-- The state array of an update in place. -/
  | state
  deriving DecidableEq, Repr

/-- A restriction that a term does not meet: the operation and the reason. -/
structure Issue where
  op : Op
  reason : Reason
  deriving DecidableEq, Repr

/-- The issues `is` unless the condition `c` holds. -/
def need (c : Bool) (is : List Issue) : List Issue := if c then [] else is

/-- None of the issues has a reason that `P` selects. -/
def clearOf (P : Reason → Bool) (l : List Issue) : Bool := l.all fun i => !P i.reason

@[simp] theorem clearOf_nil (P : Reason → Bool) : clearOf P [] = true := rfl

@[simp] theorem clearOf_cons (P : Reason → Bool) (i : Issue) (l : List Issue) :
    clearOf P (i :: l) = (!P i.reason && clearOf P l) := rfl

@[simp] theorem clearOf_append (P : Reason → Bool) (l₁ l₂ : List Issue) :
    clearOf P (l₁ ++ l₂) = (clearOf P l₁ && clearOf P l₂) := List.all_append

@[simp] theorem clearOf_need (P : Reason → Bool) (c : Bool) (is : List Issue) :
    clearOf P (need c is) = (c || clearOf P is) := by
  cases c <;> rfl

theorem clearOf_iff (P : Reason → Bool) (l : List Issue) :
    clearOf P l = true ↔ ∀ i ∈ l, P i.reason = false := by
  simp [clearOf, List.all_eq_true]

/-- A list is clear of what `P` selects if it is clear of what `Q` selects and `Q` selects
everything that `P` does. -/
theorem clearOf_mono {P Q : Reason → Bool} (hPQ : ∀ r, P r = true → Q r = true)
    {l : List Issue} (h : clearOf Q l = true) : clearOf P l = true := by
  rw [clearOf_iff] at h ⊢
  intro i hi
  cases hp : P i.reason
  · rfl
  · have := h i hi
    rw [hPQ _ hp] at this
    cases this

@[simp] theorem need_eq_nil (c : Bool) (i : Issue) (is : List Issue) :
    need c (i :: is) = [] ↔ c = true := by
  cases c <;> simp [need]

/-- The empty list of issues is exactly the one clear of every scope. -/
theorem eq_nil_iff_clear (l : List Issue) :
    l = [] ↔ clearOf (·.scope.is .ir) l = true ∧ clearOf (·.scope.is .rust) l = true ∧
      clearOf (·.scope.is .wgsl) l = true := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro ⟨h₁, h₂, h₃⟩
    rw [clearOf_iff] at h₁ h₂ h₃
    match l, h₁, h₂, h₃ with
    | [], _, _, _ => rfl
    | i :: _, h₁, h₂, h₃ =>
      have a := h₁ i List.mem_cons_self
      have b := h₂ i List.mem_cons_self
      have c := h₃ i List.mem_cons_self
      cases hs : i.reason.scope <;> simp [hs, Scope.is] at a b c

/-! ## Expressions -/

/-- The issues of an expression, in the order of `Ir.Expr.checked`'s conjuncts. -/
def Expr.issues : Ir.Expr → List Issue
  | .var _ | .lit _ => []
  | .xor a b => Expr.issues a ++ Expr.issues b
  | .and a b => Expr.issues a ++ Expr.issues b
  | .or a b => Expr.issues a ++ Expr.issues b
  | .not a => Expr.issues a
  | .shl a k => need (decide (k < 32)) [⟨.shl, .shiftAmountRange⟩] ++
      need a.hasVar [⟨.shl, .wgslConstShift⟩] ++ Expr.issues a
  | .shr a k => need (decide (k < 32)) [⟨.shr, .shiftAmountRange⟩] ++
      need a.hasVar [⟨.shr, .wgslConstShift⟩] ++ Expr.issues a
  | .add a b => need a.hasVar [⟨.add, .rustUntypedReceiver⟩, ⟨.add, .wgslConstArith⟩] ++
      Expr.issues a ++ Expr.issues b
  | .sub a b => need a.hasVar [⟨.sub, .rustUntypedReceiver⟩, ⟨.sub, .wgslConstArith⟩] ++
      Expr.issues a ++ Expr.issues b
  | .mul a b => need a.hasVar [⟨.mul, .rustUntypedReceiver⟩, ⟨.mul, .wgslConstArith⟩] ++
      Expr.issues a ++ Expr.issues b
  | .rotl a k => need (decide (k < 32)) [⟨.rotl, .rotationAmountRange⟩] ++
      need (decide (0 < k)) [⟨.rotl, .wgslRotationEmulation⟩] ++
      need a.hasVar [⟨.rotl, .rustUntypedReceiver⟩, ⟨.rotl, .wgslConstShift⟩] ++ Expr.issues a
  | .rem a b => need b.nonZero [⟨.rem, .divisorNotNonZero⟩] ++ Expr.issues a ++ Expr.issues b
  | .div a b => need b.nonZero [⟨.div, .divisorNotNonZero⟩] ++
      need a.hasVar [⟨.div, .wgslConstArith⟩] ++ Expr.issues a ++ Expr.issues b
  | .shlBy a b => need b.below32 [⟨.shlBy, .shiftByAmountRange⟩] ++
      need a.hasVar [⟨.shlBy, .wgslConstShift⟩] ++ Expr.issues a ++ Expr.issues b
  | .shrBy a b => need b.below32 [⟨.shrBy, .shiftByAmountRange⟩] ++
      need a.hasVar [⟨.shrBy, .wgslConstShift⟩] ++ Expr.issues a ++ Expr.issues b
  | .select op a b t f =>
      need (!(op == .lt && (b == .lit 0 || a == .lit 0xFFFFFFFF)))
        [⟨.select, .rustUselessComparison⟩] ++
      Expr.issues a ++ Expr.issues b ++ Expr.issues t ++ Expr.issues f

/-- No issue of every target: the portable domain of the operations. -/
def Expr.irValid (e : Ir.Expr) : Bool := clearOf (·.scope.is .ir) (Expr.issues e)
/-- No issue of Rust's own (including those of Rust and WGSL). -/
def Expr.rustLegal (e : Ir.Expr) : Bool := clearOf (·.scope.is .rust) (Expr.issues e)
/-- No issue of WGSL's own (including those of Rust and WGSL). -/
def Expr.wgslLegal (e : Ir.Expr) : Bool := clearOf (·.scope.is .wgsl) (Expr.issues e)

/-- The existing check holds exactly when the expression has no issue. -/
theorem Expr.checked_iff_issues : ∀ e : Ir.Expr, e.checked = true ↔ Expr.issues e = []
  | .var _ | .lit _ => by simp [Ir.Expr.checked, Expr.issues]
  | .xor a b | .and a b | .or a b => by
    simp [Ir.Expr.checked, Expr.issues, Expr.checked_iff_issues a, Expr.checked_iff_issues b]
  | .not a => by simp [Ir.Expr.checked, Expr.issues, Expr.checked_iff_issues a]
  | .shl a k | .shr a k => by
    simp [Ir.Expr.checked, Expr.issues, Expr.checked_iff_issues a, and_assoc]
  | .add a b | .sub a b | .mul a b => by
    simp [Ir.Expr.checked, Expr.issues, Expr.checked_iff_issues a, Expr.checked_iff_issues b,
      and_assoc]
  | .rotl a k => by
    simp only [Ir.Expr.checked, Expr.issues, Expr.checked_iff_issues a, Bool.and_eq_true,
      decide_eq_true_eq, List.append_eq_nil_iff, need_eq_nil, and_assoc]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨h₂, h₁, h₃, h₄⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨h₂, h₁, h₃, h₄⟩
  | .rem a b | .div a b | .shlBy a b | .shrBy a b => by
    simp [Ir.Expr.checked, Expr.issues, Expr.checked_iff_issues a, Expr.checked_iff_issues b,
      and_assoc]
  | .select op a b t f => by
    simp only [Ir.Expr.checked, Expr.issues, Expr.checked_iff_issues a,
      Expr.checked_iff_issues b, Expr.checked_iff_issues t, Expr.checked_iff_issues f,
      Bool.and_eq_true, Bool.not_eq_true', List.append_eq_nil_iff, need_eq_nil,
      Bool.not_eq_true', and_assoc]
    constructor
    · rintro ⟨ha, hb, ht, hf, hc⟩
      exact ⟨hc, ha, hb, ht, hf⟩
    · rintro ⟨hc, ha, hb, ht, hf⟩
      exact ⟨ha, hb, ht, hf, hc⟩

/-- **H1 for expressions.** `Ir.Expr.checked` is the conjunction of the IR validity and the two
targets' legality. -/
theorem Expr.checked_iff_split (e : Ir.Expr) :
    e.checked = true ↔ Expr.irValid e = true ∧ Expr.rustLegal e = true ∧ Expr.wgslLegal e = true := by
  rw [Expr.checked_iff_issues, eq_nil_iff_clear]
  rfl

/-! ## Statements -/

mutual
/-- The issues of a statement: those of its expression; for a loop, its count, whether its
body declares the counter, and the issues of the body. -/
def Stmt.issues : Ir.Stmt → List Issue
  | .decl _ e | .assign _ e => Expr.issues e
  | .loop i n body => need (decide (n < 2 ^ 32)) [⟨.loop, .loopCountRange⟩] ++
      need (!(declNames body).contains i) [⟨.loop, .wgslLoopRedeclaresCounter⟩] ++
      stmtsIssues body

/-- The issues of the statements, in order. -/
def stmtsIssues : List Ir.Stmt → List Issue
  | [] => []
  | s :: ss => Stmt.issues s ++ stmtsIssues ss
end

mutual
theorem Stmt.checked_iff_issues : ∀ s : Ir.Stmt, s.checked = true ↔ Stmt.issues s = []
  | .decl _ e | .assign _ e => by
    simp only [Ir.Stmt.checked, Stmt.issues, Expr.checked_iff_issues]
  | .loop i n body => by
    simp only [Ir.Stmt.checked, Stmt.issues, stmtsChecked_iff_issues body, Bool.and_eq_true,
      List.append_eq_nil_iff, need_eq_nil, and_assoc]

theorem stmtsChecked_iff_issues : ∀ ss : List Ir.Stmt, stmtsChecked ss = true ↔ stmtsIssues ss = []
  | [] => by simp [stmtsChecked, stmtsIssues]
  | s :: ss => by
    simp only [stmtsChecked, stmtsIssues, Bool.and_eq_true, List.append_eq_nil_iff,
      Stmt.checked_iff_issues s, stmtsChecked_iff_issues ss]
end

/-! ## Names and programs -/

/-- Not a strict, reserved or weak keyword of Rust. -/
def rustNameFree (n : String) : Bool :=
  !Target.rustKeywords.contains n && !Target.rustWeakKeywords.contains n

/-- Not a keyword, reserved word or predeclared identifier of WGSL. -/
def wgslNameFree (n : String) : Bool :=
  !Target.wgslKeywords.contains n && !Target.wgslReserved.contains n &&
    !Wgsl.predeclared.contains n

/-- `Target.validName` is the conjunction of the IR's naming rule and each target's. -/
theorem validName_eq (n : String) :
    Target.validName n = (Target.isLowerSnake n && rustNameFree n && wgslNameFree n) := by
  simp only [Target.validName_eq, Target.isIdentifier, rustNameFree, wgslNameFree]
  cases Target.isLowerSnake n <;> cases Target.wgslKeywords.contains n <;>
    cases Target.wgslReserved.contains n <;> cases Target.rustKeywords.contains n <;>
    cases Target.rustWeakKeywords.contains n <;> cases Wgsl.predeclared.contains n <;> rfl

/-- The issues of a list of names. -/
def nameIssues (ns : List String) : List Issue :=
  need (ns.all Target.isLowerSnake) [⟨.names, .nameNotLowerSnake⟩] ++
    need (ns.all rustNameFree) [⟨.names, .rustKeyword⟩] ++
    need (ns.all wgslNameFree) [⟨.names, .wgslReservedName⟩]

theorem all_validName_iff (ns : List String) :
    ns.all Target.validName = true ↔ nameIssues ns = [] := by
  simp only [nameIssues, List.append_eq_nil_iff, need_eq_nil, List.all_eq_true, validName_eq,
    Bool.and_eq_true, and_assoc]
  constructor
  · intro h
    exact ⟨fun n hn => (h n hn).1, fun n hn => (h n hn).2.1, fun n hn => (h n hn).2.2⟩
  · intro ⟨h₁, h₂, h₃⟩ n hn
    exact ⟨h₁ n hn, h₂ n hn, h₃ n hn⟩

/-- The issues of a function name `name` that apply to `t`: those of `nameIssues [name]`. The
per-target lowerings print the name verbatim and refuse it with these issues. -/
def nameIssuesFor (t : Target) (name : String) : List Issue :=
  (nameIssues [name]).filter (·.reason.appliesTo t)

/-- A `Target.validName` name has no issue for any target. -/
theorem nameIssuesFor_of_validName {t : Target} {name : String}
    (h : Target.validName name = true) : nameIssuesFor t name = [] := by
  have hn : nameIssues [name] = [] := (all_validName_iff [name]).1 (by simp [h])
  simp only [nameIssuesFor, hn, List.filter_nil]

/-- A name without issue for Rust is lower snake case and not a keyword of Rust. -/
theorem nameIssuesFor_rust_iff (name : String) :
    nameIssuesFor .rust name = [] ↔ (Target.isLowerSnake name && rustNameFree name) = true := by
  simp only [nameIssuesFor, nameIssues, List.all_cons, List.all_nil, Bool.and_true]
  cases Target.isLowerSnake name <;> cases rustNameFree name <;> cases wgslNameFree name <;> decide

/-- A name without issue for WGSL is lower snake case and not a keyword, reserved word or
predeclared identifier of WGSL. -/
theorem nameIssuesFor_wgsl_iff (name : String) :
    nameIssuesFor .wgsl name = [] ↔ (Target.isLowerSnake name && wgslNameFree name) = true := by
  simp only [nameIssuesFor, nameIssues, List.all_cons, List.all_nil, Bool.and_true]
  cases Target.isLowerSnake name <;> cases rustNameFree name <;> cases wgslNameFree name <;> decide

/-- A name without issue for any target is lower snake case ASCII: `nameNotLowerSnake` is the
IR's reason, so it applies to every target. -/
theorem isLowerSnake_of_nameIssuesFor {t : Target} {name : String}
    (h : nameIssuesFor t name = []) : Target.isLowerSnake name = true := by
  cases t
  · exact (Bool.and_eq_true _ _ ▸ (nameIssuesFor_rust_iff name).1 h).1
  · exact (Bool.and_eq_true _ _ ▸ (nameIssuesFor_wgsl_iff name).1 h).1

/-- The issues of a program: of its statements and result, of its names, of the values its
bindings write (Rust's lints), of its declarations (WGSL's redeclaration rule) and of its scope. -/
def Program.issues (p : Ir.Program) : List Issue :=
  stmtsIssues p.body ++ Expr.issues p.result ++ nameIssues (p.params ++ declNames p.body) ++
    need p.valuesRead [⟨.bindings, .rustUnusedValue⟩] ++
    need (decide (declNames p.body).Nodup && (declNames p.body).all (!p.params.contains ·))
      [⟨.bindings, .wgslRedeclaration⟩] ++
    need (Ir.inScope p.params [] (fun vs => p.result.within vs) p.body)
      [⟨.names, .nameOutOfScope⟩]

/-- No issue of every target. -/
def Program.irValid (p : Ir.Program) : Bool := clearOf (·.scope.is .ir) (Program.issues p)
/-- No issue of Rust's own (including those of Rust and WGSL). -/
def Program.rustLegal (p : Ir.Program) : Bool := clearOf (·.scope.is .rust) (Program.issues p)
/-- No issue of WGSL's own (including those of Rust and WGSL). -/
def Program.wgslLegal (p : Ir.Program) : Bool := clearOf (·.scope.is .wgsl) (Program.issues p)

/-- The existing check holds exactly when the program has no issue. -/
theorem Program.checked_iff_issues (p : Ir.Program) : p.checked = true ↔ Program.issues p = [] := by
  simp only [Ir.Program.checked_eq, Program.issues, Bool.and_eq_true, List.append_eq_nil_iff,
    need_eq_nil, stmtsChecked_iff_issues, Expr.checked_iff_issues, all_validName_iff, and_assoc]

/-- **H1 for programs.** `Ir.Program.checked` is the conjunction of the IR validity and the two
targets' legality. -/
theorem Program.checked_iff_split (p : Ir.Program) :
    p.checked = true ↔
      Program.irValid p = true ∧ Program.rustLegal p = true ∧ Program.wgslLegal p = true := by
  rw [Program.checked_iff_issues, eq_nil_iff_clear]
  rfl

/-! ## Legality for one target -/

/-- No issue that applies to `t`: the IR validity and `t`'s legality. -/
def Program.legalFor (t : Target) (p : Ir.Program) : Bool := clearOf (·.appliesTo t) (Program.issues p)

theorem clearOf_appliesTo (t : Target) (l : List Issue) :
    clearOf (·.appliesTo t) l = true ↔
      clearOf (·.scope.is .ir) l = true ∧
        clearOf (·.scope.is (match t with | .rust => .rust | .wgsl => .wgsl)) l = true := by
  simp only [clearOf_iff]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> have := h i hi <;>
      cases t <;> cases hs : i.reason.scope <;> simp_all [Reason.appliesTo, Scope.is]
  · intro ⟨h₁, h₂⟩ i hi
    have a := h₁ i hi
    have b := h₂ i hi
    cases t <;> cases hs : i.reason.scope <;> simp_all [Reason.appliesTo, Scope.is]

theorem Program.legalFor_rust (p : Ir.Program) :
    Program.legalFor .rust p = true ↔ Program.irValid p = true ∧ Program.rustLegal p = true :=
  clearOf_appliesTo .rust _

theorem Program.legalFor_wgsl (p : Ir.Program) :
    Program.legalFor .wgsl p = true ↔ Program.irValid p = true ∧ Program.wgslLegal p = true :=
  clearOf_appliesTo .wgsl _

/-- A program legal for a target has no issue that the target's lowering theorems need. -/
theorem semReady_of_legalFor (t : Target) {l : List Issue} (h : clearOf (·.appliesTo t) l = true) :
    clearOf (Reason.semFor t) l = true :=
  clearOf_mono (fun r hr => by simp only [Reason.semFor, Bool.and_eq_true] at hr; exact hr.1) h

/-- The simp set that evaluates `clearOf (Reason.semFor t)` on the issue lists. -/
macro "issue_simp" : tactic =>
  `(tactic| simp only [clearOf_append, clearOf_need, clearOf_cons, clearOf_nil, Reason.semFor,
    Reason.appliesTo, Reason.scope, Reason.semantic, Scope.is, Bool.or_false, Bool.or_true,
    Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.not_true,
    Bool.not_false, Bool.true_or, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, and_assoc, and_true, true_and] at *)

end Evidentc.Backend
