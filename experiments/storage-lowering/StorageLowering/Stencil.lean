import Evidentc.Ir.F32Indexed

/-!
# The five-point wave step as an `f32` indexed program

A copy, in this package, of the loop program of one step of the damped 2-D wave equation of
`experiments/wave-grid` (`WaveGrid.program` there), for the coefficients of its shipped
parameters (`C² = 1/4`, `β = 1/4`: `A = 0.2`, `B = 0.8`, `D = 0.6`) and any side `n`. That
experiment requires mathlib, so this package does not require it; the copy is the same
program, statement for statement, and `check.sh` compares the loop forms that both print
for the 8 × 8 grid (`same_as_wave_grid.py`, against the code shown in the README of
wave-grid). What the step computes (the five-point formula at every interior cell) is proven
there (`WaveGrid.program_runWith`), not here.

The cells are stored row by row. Two nested loops visit the interior cells
`k = (j + 1) * n + (i + 1)`; each iteration reads `cur` at `k`, `k - 1`, `k + 1`, `k - n`,
`k + n` and `prev` at `k`, and writes `prev` at `k`:

```
prev[k] = ((0.2 * ((w + e) + (no + s))) + (0.8 * c)) - (0.6 * p)
```

`k - 1` and `k - n` are the wrapping sums `k + (2^32 - 1)` and `k + (2^32 - n)`.
-/

namespace StorageLowering.Wave

open Evidentc

/-- An `n × n` grid. -/
structure Params where
  n : Nat
  deriving Repr, DecidableEq

/-- The largest grid side that the generator accepts. -/
def maxSide : Nat := 64

def Params.valid (P : Params) : Bool := decide (3 ≤ P.n) && decide (P.n ≤ maxSide)

/-- The shipped grid: 8 × 8 cells. -/
def defaultParams : Params := ⟨8⟩

/-- `a + k` as a `u32` expression. -/
def plus (a : Ir.Expr) (k : Nat) : Ir.Expr := .add a (.lit (BitVec.ofNat 32 k))

/-- The interior cell `k = (j + 1) * n + (i + 1)`. -/
def cellIndex (P : Params) : Ir.Expr :=
  .add (.mul (plus (.var "j") 1) (.lit (BitVec.ofNat 32 P.n))) (plus (.var "i") 1)

def curArray : Nat := 0
def prevArray : Nat := 1

/-- `((0.2 * ((w + e) + (no + s))) + (0.8 * c)) - (0.6 * p)`. -/
def cellExpr (w e no s c p : Ir.FExpr) : Ir.FExpr :=
  .sub (.add (.mul (.lit 2 1) (.add (.add w e) (.add no s))) (.mul (.lit 8 1) c)) (.mul (.lit 6 1) p)

/-- The body of the inner loop: one interior cell. -/
def cellBody (P : Params) : List Ir.FIStmt :=
  let k := cellIndex P
  [.load "centre" curArray k,
   .load "west" curArray (plus k (2 ^ 32 - 1)),
   .load "east" curArray (plus k 1),
   .load "north" curArray (plus k (2 ^ 32 - P.n)),
   .load "south" curArray (plus k P.n),
   .load "old" prevArray k,
   .store prevArray k (cellExpr (.var "west") (.var "east") (.var "north") (.var "south")
     (.var "centre") (.var "old"))]

/-- The step over the arrays `cur` (read only) and `prev` (replaced by the next field). -/
def program (P : Params) : Ir.F32IndexedProgram where
  len := P.n * P.n
  arrays := [("cur", false), ("prev", true)]
  body := [.loop "j" (P.n - 2) [.loop "i" (P.n - 2) (cellBody P)]]

end StorageLowering.Wave
