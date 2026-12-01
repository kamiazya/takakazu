import Evidentc.Ir.F32Indexed

/-!
# One step of the damped 2-D wave equation on a small grid of `f32` cells

The model is the explicit step of `∂²u/∂t² + γ ∂u/∂t = c² (∂²u/∂x² + ∂²u/∂y²)` on an `n × n`
grid, with central differences in time and space (the five-point Laplacian), with the
Courant number squared `C² = c² Δt² / Δx²` and the damping `β = γ Δt / 2`:

```
(u⁺ - 2u + u⁻) + β (u⁺ - u⁻) = C² (u[W] + u[E] + u[N] + u[S] - 4u)
```

where `u⁺`, `u` and `u⁻` are the next, current and previous fields at a cell, and `W`, `E`, `N`,
`S` its four neighbours. Solved for the next field:

```
u⁺ = A (u[W] + u[E] + u[N] + u[S]) + B u - D u⁻,
A = C² / (1 + β),  B = (2 - 4C²) / (1 + β),  D = (1 - β) / (1 + β).
```

The cells are stored row by row: cell `(r, c)` is element `r * n + c` of an array of `n²`
values. The border cells (the first and last row and column) are fixed: the step does not
write them.

## The program

`program P` is an `f32` indexed program of the IR (`Evidentc.Ir.F32IndexedProgram`) with two
arrays, `cur` (the current field, read only) and `prev` (the previous field, which the step
replaces by the next one). For each interior cell `k = (j + 1) * n + (i + 1)`, in two nested
loops over `j` and `i` from `0` to `n - 3`, it reads the five cells `k`, `k - 1`, `k + 1`,
`k - n` and `k + n` of `cur` and cell `k` of `prev`, and writes cell `k` of `prev`. Each
iteration reads `prev` only at its own cell, before writing it, so the update in place is
the step: the caller swaps the two arrays to take the next step. The neighbours `k - 1` and
`k - n` are written as the wrapping sums `k + (2^32 - 1)` and `k + (2^32 - n)`, which the
check of the IR proves in range from the lower end `n + 1` of `k` (`Evidentc.Ir.Expr.bound`).

The coefficients are the decimal literals nearest to `A`, `|B|` and `|D|` with 9 digits after
the point (exact for the shipped parameters: `0.2`, `0.8`, `0.6`), each rounded to `f32` once;
a negative `B` or `D` changes the sign of its term. The `f32` sum is evaluated as written:
`((A * ((w + e) + (n + s))) + (B * c)) - (D * p)`, each operation rounded once.

The rational parameters are pairs of natural numbers `(numerator, denominator)`, so `C² ≥ 0`
and `β ≥ 0`.
-/

namespace WaveGrid

open Evidentc

/-- An `n × n` grid, `C² = c2.1 / c2.2` and `β = beta.1 / beta.2`. -/
structure Params where
  n : Nat
  c2 : Nat × Nat
  beta : Nat × Nat
  deriving Repr, DecidableEq

/-- The largest grid side that the generator accepts. -/
def maxSide : Nat := 64

/-- The parameters are in the model: `3 ≤ n ≤ maxSide` (there is an interior cell, and the
arrays stay small) and both denominators are positive. -/
def Params.valid (P : Params) : Bool :=
  decide (3 ≤ P.n) && decide (P.n ≤ maxSide) && decide (0 < P.c2.2) && decide (0 < P.beta.2)

/-- The Courant condition of the five-point scheme, strict: `C² < 1/2` (`c Δt / Δx < 1/√2`).
Under it the energy bound of the exact step (`WaveEnergy.energy_bound`) bounds
`Σ (u⁺ - u)²` by the initial energy, with the factor `1 - 2C² > 0`; at `C² = 1/2` that factor
is `0` and the theorem bounds nothing about the fields. -/
def Params.courant (P : Params) : Bool := decide (2 * P.c2.1 < P.c2.2)

/-- A rational coefficient as an integer numerator and a positive denominator. -/
structure Coef where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

/-- `A = C² / (1 + β)`. -/
def coefA (P : Params) : Coef :=
  ⟨P.c2.1 * P.beta.2, P.c2.2 * (P.beta.2 + P.beta.1)⟩

/-- `B = (2 - 4C²) / (1 + β)`. -/
def coefB (P : Params) : Coef :=
  ⟨(2 * P.c2.2 - 4 * P.c2.1 : Int) * P.beta.2, P.c2.2 * (P.beta.2 + P.beta.1)⟩

/-- `D = (1 - β) / (1 + β)`. -/
def coefD (P : Params) : Coef :=
  ⟨(P.beta.2 - P.beta.1 : Int), P.beta.2 + P.beta.1⟩

/-- The number of digits after the decimal point of the coefficients, before trailing zeros
are removed. -/
def digits : Nat := 9

/-- Remove trailing zeros of the decimal `m / 10 ^ e`. -/
def trimDecimal : Nat → Nat → Nat × Nat
  | m, 0 => (m, 0)
  | m, e + 1 => if m % 10 = 0 ∧ m ≠ 0 then trimDecimal (m / 10) e else (m, e + 1)

/-- The decimal nearest to `|q|` with `digits` digits after the point (ties away from zero),
trailing zeros removed, as `(m, e)` for `m / 10 ^ e`. -/
def Coef.decimal (q : Coef) : Nat × Nat :=
  let a := q.num.natAbs * 10 ^ digits
  trimDecimal ((2 * a + q.den) / (2 * q.den)) digits

/-- The coefficient is negative. -/
def Coef.neg (q : Coef) : Bool := decide (q.num < 0)

/-- The coefficient as an `f32` literal of the IR. -/
def Coef.lit (q : Coef) : Ir.FExpr := .lit q.decimal.1 q.decimal.2

/-- `x + t` or `x - t`: a term with the sign of its coefficient. -/
def addTerm (x : Ir.FExpr) (neg : Bool) (t : Ir.FExpr) : Ir.FExpr :=
  if neg then .sub x t else .add x t

/-- The value of the next field at a cell, from its four neighbours `w`, `e`, `no`, `s`, the
cell `c` of the current field and the cell `p` of the previous one:
`((A * ((w + e) + (no + s))) ± (|B| * c)) ∓ (|D| * p)`. -/
def cellExpr (P : Params) (w e no s c p : Ir.FExpr) : Ir.FExpr :=
  addTerm
    (addTerm (.mul (coefA P).lit (.add (.add w e) (.add no s))) (coefB P).neg (.mul (coefB P).lit c))
    (!(coefD P).neg) (.mul (coefD P).lit p)

/-- `a + k` as a `u32` expression. -/
def plus (a : Ir.Expr) (k : Nat) : Ir.Expr := .add a (.lit (BitVec.ofNat 32 k))

/-- The interior cell `k = (j + 1) * n + (i + 1)`. -/
def cellIndex (P : Params) : Ir.Expr :=
  .add (.mul (plus (.var "j") 1) (.lit (BitVec.ofNat 32 P.n))) (plus (.var "i") 1)

/-- The index of the array `cur` and of the array `prev`. -/
def curArray : Nat := 0
def prevArray : Nat := 1

/-- The body of the inner loop: one interior cell. -/
def cellBody (P : Params) : List Ir.FIStmt :=
  let k := cellIndex P
  [.load "centre" curArray k,
   .load "west" curArray (plus k (2 ^ 32 - 1)),
   .load "east" curArray (plus k 1),
   .load "north" curArray (plus k (2 ^ 32 - P.n)),
   .load "south" curArray (plus k P.n),
   .load "old" prevArray k,
   .store prevArray k (cellExpr P (.var "west") (.var "east") (.var "north") (.var "south")
     (.var "centre") (.var "old"))]

/-- The step as an `f32` indexed program over the arrays `cur` (read only) and `prev`
(replaced by the next field). -/
def program (P : Params) : Ir.F32IndexedProgram where
  len := P.n * P.n
  arrays := [("cur", false), ("prev", true)]
  body := [.loop "j" (P.n - 2) [.loop "i" (P.n - 2) (cellBody P)]]

/-- The parameters of the shipped kernel: an `8 × 8` grid, `C² = 1/4`, `β = 1/4`, so
`A = 0.2`, `B = 0.8` and `D = 0.6`. -/
def defaultParams : Params := ⟨8, (1, 4), (1, 4)⟩

#guard (coefA defaultParams).decimal = (2, 1)
#guard (coefB defaultParams).decimal = (8, 1)
#guard (coefD defaultParams).decimal = (6, 1)
#guard (coefB ⟨8, (3, 4), (0, 1)⟩).neg
#guard (coefB ⟨8, (3, 4), (0, 1)⟩).decimal = (1, 0)

end WaveGrid
