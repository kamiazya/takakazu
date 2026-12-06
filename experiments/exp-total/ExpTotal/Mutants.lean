import ExpTotal.Program

/-!
# The negative controls (PREREGISTRATION.md, section 4)

Each mutant is `ExpTotal.program` with one change. The kernel evaluates each at the input named
in the pre-registration; `Main.lean` prints the Rust of each (`generate mutant NAME`) for the
exhaustive run of `exp_total_cpu.rs`, which must find it outside the claims. The real half of
control 2 (`e^x < T` at `0x42B17217`) is `ExpTotal.Bound.hLow_refuted`.

This module depends on Lean core and evidentc only.
-/

namespace ExpTotal.Mutants

open Evidentc Evidentc.Ir ExpTotal

/-- Replace the declaration `n` by `e`. -/
def setDecl (n : String) (e : FExpr) (p : F32Program) : F32Program :=
  { p with decls := p.decls.map fun d => if d.1 = n then (n, e) else d }

/-- Replace every literal `a` by `b`, in the declarations and the result. -/
def swapLit (a b : FExpr) : FExpr → FExpr
  | .selectLt c d t f => .selectLt (swapLit a b c) (swapLit a b d) (swapLit a b t) (swapLit a b f)
  | .add c d => .add (swapLit a b c) (swapLit a b d)
  | .sub c d => .sub (swapLit a b c) (swapLit a b d)
  | .mul c d => .mul (swapLit a b c) (swapLit a b d)
  | .div c d => .div (swapLit a b c) (swapLit a b d)
  | .neg c => .neg (swapLit a b c)
  | e => if e = a then b else e

def swapLitProgram (a b : FExpr) (p : F32Program) : F32Program :=
  { p with decls := p.decls.map (fun d => (d.1, swapLit a b d.2)), result := swapLit a b p.result }

/-- Control 1: no clamp, `tc := e_t`. -/
def noClamp : F32Program := setDecl "tc" (.var "e_t") program

/-- Control 2: `H` one ulp lower, `0x42B17217 = 88.72283172607421875`. -/
def hLow : F32Program := swapLitProgram hLit (.lit 8872283172607421875 17) program

/-- Control 3: no `+∞` branch: from `H` up the result is `sq`. -/
def noInf : F32Program := { program with
  result := .selectLt lMagLit (.var "nx") zeroLit
    (.selectLt (.var "x") pLit (.selectLt (.var "nx") pLit (.var "e") (.var "sq"))
      (.selectLt (.var "x") hLit (.var "sq") (.selectLt pLit (.var "x") (.var "sq") (.var "x")))) }

/-- Control 4: no flush: below `L` the result is `sq`. -/
def noFlush : F32Program := { program with
  result := .selectLt lMagLit (.var "nx") (.var "sq")
    (.selectLt (.var "x") pLit (.selectLt (.var "nx") pLit (.var "e") (.var "sq"))
      (.selectLt (.var "x") hLit (.var "sq") (.selectLt pLit (.var "x") (.var "inf") (.var "x")))) }

/-- Control 5: a NaN gives `+0` (the last `else` is `0.0`). -/
def nanZero : F32Program := { program with
  result := .selectLt lMagLit (.var "nx") zeroLit
    (.selectLt (.var "x") pLit (.selectLt (.var "nx") pLit (.var "e") (.var "sq"))
      (.selectLt (.var "x") hLit (.var "sq") (.selectLt pLit (.var "x") (.var "inf") zeroLit))) }

/-- Control 6: no halving: `a := x` and `sq := e`. -/
def noHalving : F32Program := setDecl "sq" (.var "e") (setDecl "a" (.var "x") program)

/-- Control 7: `P` replaced by `87`. -/
def p87 : F32Program := swapLitProgram pLit (.lit 870 1) program

/-- The mutants that `generate mutant NAME` prints (control 1 is not run in Rust: Rust's
`as u32` saturates, so the mutant has a value there; its control is the kernel's). -/
def all : List (String × F32Program) :=
  [("h-low", hLow), ("no-inf", noInf), ("no-flush", noFlush), ("nan-zero", nanZero),
    ("no-halving", noHalving)]

/-- Control 1: without the clamp, the program has no value at a NaN and at `+∞`, so H2 fails. -/
theorem noClamp_none : noClamp.eval [.inr 0x7FC00000] = none ∧ noClamp.eval [.inr 0x7F800000] = none := by
  decide +kernel

/-- Control 2: with `H` one ulp lower, `0x42B17217` gives `+∞`. -/
theorem hLow_inf : hLow.eval [.inr 0x42B17217] = some 0x7F800000 := by decide +kernel

/-- Control 3: without the `+∞` branch, `+∞` gives a NaN. -/
theorem noInf_nan : noInf.eval [.inr 0x7F800000] = some 0x7FC00000 := by decide +kernel

/-- Control 4: without the flush, `-∞` gives a NaN. -/
theorem noFlush_nan : noFlush.eval [.inr 0xFF800000] = some 0x7FC00000 := by decide +kernel

/-- Control 5: a NaN gives `+0`. -/
theorem nanZero_zero : nanZero.eval [.inr 0x7FC00000] = some 0x00000000 := by decide +kernel

/-- Control 6: the bits at `88.5` without the halving, about half of `e^88.5`, and those of the
program. -/
theorem noHalving_bits : noHalving.eval [.inr 0x42B10000] = some 0x7ECCDCC4 ∧
    program.eval [.inr 0x42B10000] = some 0x7F4CDCC3 := by decide +kernel

/-- Control 7: with `P = 87`, `87` takes the branch `sq`, whose bits differ from those of
`Exp.value` (and of the program), so H4 fails for the mutant at `87`. -/
theorem p87_bits : p87.eval [.inr 0x42AE0000] = some 0x7E36D80A ∧
    program.eval [.inr 0x42AE0000] = some 0x7E36D808 ∧
    Exp.value Binary32.rne 0x42AE0000 = some 0x7E36D808 := by decide +kernel

end ExpTotal.Mutants
