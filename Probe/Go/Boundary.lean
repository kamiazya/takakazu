import Probe.Go.Models

/-!
# Model 3: division by a refined `nonzero` input, with and without a boundary check (H2)

The shared IR has no refined parameter: `Ir.Expr.nonZero` is a syntactic rule on the divisor
expression, and a parameter is never `nonZero`, so `a / d` with a parameter `d` is refused
(`divPlain_refused`, control 5). The refinement "`d ≠ 0`" is therefore stated here, outside the
IR, as a hypothesis on the arguments, and the Go code for model 3 is printed from this module
(not from `toGo`).

**The Go type.** The emitted Go type is `type NonZero struct { v uint32 }` with an unexported
field and a constructor `NewNonZero` that refuses `0`. In Go every type has a zero value
(specification, "The zero value"), and a composite literal may omit fields
(`NonZero{}`), so a value of type `NonZero` can hold `v = 0` without passing through
`NewNonZero`. That is modelled by `NonZeroVal`, a structure over every `BitVec 32`: the type does
not carry the refinement. This modelling is an assumption read from the specification; it is
tested by control 2 (`var d NonZero`, `NonZero{}` from another package).

**The two variants** (`DivFn.check`):

* with the boundary check, `func DivNZChecked(a uint32, d NonZero) (uint32, error)` returns
  the declared failure `ErrZeroDivisor` when `d.v == 0`, and `a / d.v` otherwise;
* without it, `func DivNZUnchecked(a uint32, d NonZero) uint32` returns `a / d.v`, whose
  division by zero is a run-time panic (`BinOp.apply .div`).

Proven: with the check the function never panics, refuses `d.v = 0` with the declared failure,
and otherwise returns what the IR's `a / d` returns (`checked_*`); without it, `d.v = 0` reaches
the division and panics, and otherwise it returns the IR's value (`unchecked_*`).
-/

namespace Probe.Go

open Evidentc

/-- A Go value of type `NonZero`: any `uint32` field, `0` included (the zero value). -/
structure NonZeroVal where
  v : BitVec 32
  deriving DecidableEq, Repr

/-- The outcome of a call: a value, the declared failure (a name), or a run-time panic. -/
inductive Outcome where
  | ok (v : BitVec 32)
  | fail (name : String)
  | panic
  deriving DecidableEq, Repr

structure DivFn where
  name : String
  check : Bool
  deriving DecidableEq, Repr

def zeroDivisorFailure : String := "ErrZeroDivisor"

/-- The division `a / d.v` in Go: a panic on a zero divisor (`BinOp.apply .div`). -/
def goDiv (a : BitVec 32) (d : NonZeroVal) : Outcome :=
  match BinOp.apply .div a d.v with
  | some v => .ok v
  | none => .panic

def DivFn.run (f : DivFn) (a : BitVec 32) (d : NonZeroVal) : Outcome :=
  if f.check && d.v == 0 then .fail zeroDivisorFailure else goDiv a d

theorem goDiv_zero (a : BitVec 32) : goDiv a ⟨0⟩ = .panic := by
  simp [goDiv, apply_div]

theorem goDiv_ne (a : BitVec 32) (d : NonZeroVal) (h : d.v ≠ 0) :
    goDiv a d = .ok (a / d.v) := by
  unfold goDiv; rw [apply_div, if_neg h]

/-- The IR's `a / d`, on a divisor that is not zero. -/
theorem divPlain_eval (a d : BitVec 32) : divPlain.eval [a, d] = some (a / d) := by
  simp [divPlain, Ir.Program.eval, Ir.execStmts, Ir.paramEnv, Ir.Expr.eval, Ir.Env.lookup]

/-! ## With the boundary check -/

theorem run_ne (f : DivFn) (a : BitVec 32) (d : NonZeroVal) (h : d.v ≠ 0) :
    f.run a d = .ok (a / d.v) := by
  have hb : (d.v == 0) = false := by simpa using h
  simp only [DivFn.run, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, goDiv_ne a d h]

theorem checked_never_panics (n : String) (a : BitVec 32) (d : NonZeroVal) :
    (DivFn.mk n true).run a d ≠ .panic := by
  by_cases h : d.v = 0
  · simp [DivFn.run, h]
  · rw [run_ne _ a d h]; exact Outcome.noConfusion

theorem checked_zero_refused (n : String) (a : BitVec 32) :
    (DivFn.mk n true).run a ⟨0⟩ = .fail zeroDivisorFailure := by
  simp [DivFn.run]

theorem checked_agrees (n : String) (a : BitVec 32) (d : NonZeroVal) (h : d.v ≠ 0) :
    ∃ v, divPlain.eval [a, d.v] = some v ∧ (DivFn.mk n true).run a d = .ok v :=
  ⟨a / d.v, divPlain_eval a d.v, run_ne _ a d h⟩

/-! ## Without the boundary check -/

/-- The zero value reaches the division, which panics. -/
theorem unchecked_zero_reaches_division (n : String) (a : BitVec 32) :
    (DivFn.mk n false).run a ⟨0⟩ = .panic := by
  simp only [DivFn.run, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact goDiv_zero a

theorem unchecked_agrees (n : String) (a : BitVec 32) (d : NonZeroVal) (h : d.v ≠ 0) :
    ∃ v, divPlain.eval [a, d.v] = some v ∧ (DivFn.mk n false).run a d = .ok v :=
  ⟨a / d.v, divPlain_eval a d.v, run_ne _ a d h⟩

/-! ## Printing -/

def nonZeroTypeText : String :=
  "// NonZero is a uint32 that the constructor NewNonZero refuses to make zero. Its zero value\n" ++
  "// (var d NonZero, NonZero{}) holds 0 all the same.\n" ++
  "type NonZero struct {\n\tv uint32\n}\n\n" ++
  "// " ++ zeroDivisorFailure ++ " is the declared failure of a zero divisor.\n" ++
  "var " ++ zeroDivisorFailure ++ " = errors.New(\"zero divisor\")\n\n" ++
  "func NewNonZero(v uint32) (NonZero, error) {\n\tif v == 0 {\n\t\treturn NonZero{}, " ++
  zeroDivisorFailure ++ "\n\t}\n\treturn NonZero{v: v}, nil\n}\n"

def DivFn.print (f : DivFn) : String :=
  if f.check then
    "func " ++ f.name ++ "(a uint32, d NonZero) (uint32, error) {\n\tif d.v == 0 {\n\t\treturn 0, " ++
      zeroDivisorFailure ++ "\n\t}\n\treturn a / d.v, nil\n}\n"
  else
    "func " ++ f.name ++ "(a uint32, d NonZero) uint32 {\n\treturn a / d.v\n}\n"

end Probe.Go
