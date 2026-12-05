import BatchFailures.Aggregate
import Evidentc.Ir.Indexed

/-!
# A batch lowered to one array of `u32` words

The second phase (PREREGISTRATION.md, addendum B). A batch of `N` pairs of `u32` words is
held, with its results and two aggregates, in one array of `4N + 2` words, and an indexed
program of the shared evidentc library (`Evidentc.Ir.IndexedProgram`) computes them in place:

| Words | Content |
|---|---|
| `0 .. N` | first operands `a` |
| `N .. 2N` | second operands `b` |
| `2N .. 3N` | status: `0` for success, `k + 1` for the identity at position `k` of `names` |
| `3N .. 4N` | value: the value of a success, the payload of a failure |
| `4N` | bit mask: `failureSet names` of the results |
| `4N + 1` | sentinel: `minSentinel N` of the results, `N` when nothing failed |

The scalar computation `elem lim` is `a + b` with two declared failures in this order of
precedence: `overflow` (the sum wraps; payload the wrapped sum), then `limit` (the sum exceeds
`lim`; payload the excess over `lim`). Its result is the `Outcome` of `Evidentc.Outcomes`, as
in the first phase.

The program (`program`) has one loop over the elements, which writes the status and value
words, and one loop that reads the status words back and folds them into the bit mask and the
minimum failing index, which are then stored. The second loop visits element `kExpr j` at its
iteration `j`; `forward` visits them in input order and `reverse` in reverse order, through a
clamp that the bound analysis of the IR accepts. The variants of the falsification controls
are the same program with another count of the second loop (`lost`), another sentinel
(`sentinelInRange`) or an aggregate that keeps the first failure it visits (`firstVisited`).

The proofs are in `BatchFailures.Lowering` and `BatchFailures.LoweringControls`.
-/

namespace BatchFailures.Layout

open Evidentc Evidentc.Outcomes BatchFailures

/-! ## The scalar computation and its encoding -/

/-- The declared failure identities, in order of precedence and of bit position. -/
def names : List String := ["overflow", "limit"]

/-- `a + b` with the failures `overflow` and then `limit`. -/
def elem (lim : BitVec 32) (p : BitVec 32 × BitVec 32) : Outcome (BitVec 32) (BitVec 32) :=
  if (p.1 + p.2).ult p.1 then .err "overflow" (p.1 + p.2)
  else if lim.ult (p.1 + p.2) then .err "limit" (p.1 + p.2 - lim)
  else .ok (p.1 + p.2)

/-- The status word of an outcome: `0` for a success, `k + 1` for a failure whose identity is
at position `k` of `names`; `0` for an identity that is not declared, which `elem` never
returns. -/
def statusOf : Outcome (BitVec 32) (BitVec 32) → BitVec 32
  | .ok _ => 0
  | .err n _ =>
    match pos names n with
    | some k => BitVec.ofNat 32 (k + 1)
    | none => 0

/-- The value word of an outcome: the value or the payload. -/
def valueOf : Outcome (BitVec 32) (BitVec 32) → BitVec 32
  | .ok v => v
  | .err _ e => e

/-- Reading a cell back from its status and value words. -/
def decodeCell (st v : BitVec 32) : Outcome (BitVec 32) (BitVec 32) :=
  if st = 0 then .ok v else .err ((names[st.toNat - 1]?).getD "") v

/-! ## The array -/

/-- Word `j` of an array, `0` past its end. -/
def cell (s : List (BitVec 32)) (j : Nat) : BitVec 32 := s.getD j 0

/-- The batch held in an array: the pairs of words `j` and `N + j`, for `j < N`. -/
def pairs (N : Nat) (s : List (BitVec 32)) : List (BitVec 32 × BitVec 32) :=
  (List.range N).map fun j => (cell s j, cell s (N + j))

/-- The cells of an array, read back from its status and value words. -/
def readCells (N : Nat) (s : List (BitVec 32)) : List (Outcome (BitVec 32) (BitVec 32)) :=
  (List.range N).map fun j => decodeCell (cell s (2 * N + j)) (cell s (3 * N + j))

/-- The words the program leaves, computed from the reference `reference (elem lim)` over the
batch held in `s`: word `j` is the operand `j` for `j < 2N`, then the status words and the value
words of the reference, then `failureSet names` and `minSentinel N` of the reference. -/
def expected (N : Nat) (lim : BitVec 32) (s : List (BitVec 32)) : List (BitVec 32) :=
  let rs := reference (elem lim) (pairs N s)
  (List.range (4 * N + 2)).map fun j =>
    if j < 2 * N then cell s j
    else if j < 3 * N then statusOf (rs.getD (j - 2 * N) (.ok 0))
    else if j < 4 * N then valueOf (rs.getD (j - 3 * N) (.ok 0))
    else if j = 4 * N then failureSet (w := 32) names rs
    else BitVec.ofNat 32 (minSentinel N rs)

/-! ## The program -/

/-- A constant. -/
def lit (k : Nat) : Ir.Expr := .lit (BitVec.ofNat 32 k)

/-- The status word, from the operand `a` and the sum `s`. -/
def statusExpr (lim : BitVec 32) : Ir.Expr :=
  .select .lt (.var "s") (.var "a") (lit 1) (.select .lt (.lit lim) (.var "s") (lit 2) (lit 0))

/-- The value word, from the operand `a` and the sum `s`. -/
def valueExpr (lim : BitVec 32) : Ir.Expr :=
  .select .lt (.var "s") (.var "a") (.var "s")
    (.select .lt (.lit lim) (.var "s") (.sub (.var "s") (.lit lim)) (.var "s"))

/-- One iteration of the loop over the elements: element `i`. -/
def elemBody (N : Nat) (lim : BitVec 32) : List Ir.IStmt :=
  [.load "a" (.var "i"),
   .load "b" (.add (.var "i") (lit N)),
   .stmt (.decl "s" (.add (.var "a") (.var "b"))),
   .store (.add (.var "i") (lit (2 * N))) (statusExpr lim),
   .store (.add (.var "i") (lit (3 * N))) (valueExpr lim)]

/-- The bit of a status word: bit `k` for status `k + 1`, for the two declared identities. -/
def bitExpr : Ir.Expr :=
  .select .eq (.var "st") (lit 1) (lit 1) (.select .eq (.var "st") (lit 2) (lit 2) (lit 0))

/-- The aggregate kept in the word `4N`. -/
inductive Agg where
  /-- The union of the bits of the identities (bitwise or). -/
  | union
  /-- The status of the first failing element visited (a control: not commutative). -/
  | firstVisited
  deriving DecidableEq, Repr

/-- The update of the word `4N` (variable `mask`) by the status `st` of one element. -/
def aggExpr : Agg → Ir.Expr
  | .union => .or (.var "mask") bitExpr
  | .firstVisited => .select .eq (.var "mask") (lit 0) (.var "st") (.var "mask")

/-- The order of visit of the aggregation loop. -/
inductive Order where
  | forward
  | reverse
  deriving DecidableEq, Repr

/-- The element visited at iteration `j`: `j`, or `N - 1 - j` written as `~j + N` and clamped
below `N` (the clamp never applies for `j < N`; it lets the bound analysis prove the index in
range). -/
def kExpr (N : Nat) : Order → Ir.Expr
  | .forward => .var "j"
  | .reverse =>
    let e := Ir.Expr.add (.not (.var "j")) (lit N)
    .select .lt e (lit N) e (lit (N - 1))

/-- One iteration of the aggregation loop: read the status of element `k` and fold it into the
aggregate `mask` and the minimum failing index `m`. -/
def aggBody (N : Nat) (o : Order) (g : Agg) : List Ir.IStmt :=
  [.stmt (.decl "k" (kExpr N o)),
   .load "st" (.add (.var "k") (lit (2 * N))),
   .stmt (.assign "mask" (aggExpr g)),
   .stmt (.assign "m" (.select .eq (.var "st") (lit 0) (.var "m")
     (.select .lt (.var "k") (.var "m") (.var "k") (.var "m"))))]

/-- A variant of the program: the order of visit, the aggregate, the count of the
aggregation loop and the sentinel. -/
structure Variant where
  order : Order := .forward
  agg : Agg := .union
  /-- How many elements fewer than `N` the aggregation loop visits. -/
  skip : Nat := 0
  /-- How much below `N` the sentinel is. -/
  sentinelBelow : Nat := 0
  deriving DecidableEq, Repr

/-- The program for `N` elements and the bound `lim`. -/
def program (N : Nat) (lim : BitVec 32) (v : Variant := {}) : Ir.IndexedProgram where
  len := 4 * N + 2
  body :=
    [.loop "i" N (elemBody N lim),
     .stmt (.decl "mask" (lit 0)),
     .stmt (.decl "m" (lit (N - v.sentinelBelow))),
     .loop "j" (N - v.skip) (aggBody N v.order v.agg),
     .store (lit (4 * N)) (.var "mask"),
     .store (lit (4 * N + 1)) (.var "m")]

/-- The variants that check.sh compiles and runs. -/
def batch : Variant := {}
def batchReverse : Variant := { order := .reverse }
def lost : Variant := { skip := 1 }
def sentinelInRange : Variant := { sentinelBelow := 1 }
def firstForward : Variant := { agg := .firstVisited }
def firstReverse : Variant := { agg := .firstVisited, order := .reverse }

/-- The variants with the names of their functions in the generated code. -/
def variants : List (String × Variant) :=
  [("batch", batch), ("batch_reverse", batchReverse), ("batch_lost", lost),
   ("batch_sentinel", sentinelInRange), ("first_forward", firstForward),
   ("first_reverse", firstReverse)]

/-- The batch size and the bound of the runs. -/
def defaultN : Nat := 8
def defaultLim : BitVec 32 := 1000

/-- The name of the array in both targets. -/
def stateName : String := "state"

end BatchFailures.Layout
