import Realizations.Sum
import Realizations.Bytes
import Realizations.Scale

/-!
# Positive and negative controls

Each control is a theorem closed by `decide` (the kernel evaluates the diagnosis on the stated
finite sample), so it is checked at build time. Every refusal is also `¬ Compatible` by
`diagnose_sound`, and for N1 to N5 a sample-free theorem of incompatibility is in the case
files.
-/

namespace Realizations.Controls

open Realizations Evidentc.Outcomes

abbrev K := RefusalKind

/-- Non-empty, and every diagnostic has kind `k`. -/
def kindsAre {α β : Type} (k : K) (ds : List (Diag α β)) : Bool :=
  !ds.isEmpty && ds.all (·.kind == k)

/-- `select` refused with diagnostics all of kind `k`. -/
def refusedAs {α β ε : Type} (k : K) : Except (List (Diag α β)) (Subst α β ε) → Bool
  | .error ds => kindsAre k ds
  | .ok _ => false

/-- `select` returned the entry whose destination is named `dst`. -/
def selected {α β ε : Type} (dst : String) : Except (List (Diag α β)) (Subst α β ε) → Bool
  | .ok s => s.dst.name == dst
  | .error _ => false

/-! ## Case (a): bytes, with a dispatch limit of 2 words in the samples -/

section Bytes
open Realizations.Bytes

def A : Nat := 10
def q : Quad := (1, 2, 3, 250)
def xsA : List (List Quad) := [[], [q], [q, q], [q, q, q], [(255, 0, 128, 7), q, q, q]]

/-- P1: the per-word form for the per-byte form, within the limit, is selected and passes. -/
theorem P1 : selected "perWord" (select (table A 2) "perByte" "perWord" "sat_add_stream/within_limit") ∧
    diagnose (needWithin A 2) (perWordR A 2) xsA (perWordR A 2).values = [] := by decide

/-- N3 (a): an added failure (dispatch limit) for a need over any length: `capability`. -/
theorem N3a : kindsAre .capability (diagnose (needAny A) (perWordR A 2) xsA (perWordR A 2).values) := by
  decide

/-- N1 (a): same claim id, narrower declared space: `precondition`. -/
theorem N1a : kindsAre .precondition
    (diagnose (needAny A) (perWordUnchecked A 2) xsA (perWordUnchecked A 2).values) := by decide

/-- The substitution is declared for the need within the limit only: for the need over any
length it is undeclared (`capability`), not reused. -/
theorem guardA : refusedAs .capability (select (table A 2) "perByte" "perWord" "sat_add_stream/any_length") := by
  decide

/-- G5: the existing static check of `Evidentc.Outcomes` compares failure signatures over the whole
declared space, so it reports the dispatch-limit failure as not allowed for the need within the
limit, where that failure never applies and the substitution is accepted under the prototype's
`Compatible` (`P1`). -/
theorem outcomesAllowed_ignores_req_space :
    unmet (needWithin A 2).req (perWordR A 2).decl = ["every declared failure is allowed"] := by
  decide

end Bytes

/-! ## Case (b): sums -/

section Sum
open Realizations.Sum

def xsB : List (List Int) := [[], [1], [1, 2, 3], [5, -7, 2, 9, 4], [-3, 3, -3, 3, 100, -100, 7]]
def xsW : List (List UInt32) := [[], [1], [4294967295, 1, 2], [2147483648, 2147483648, 5]]

/-- P2: pairwise for left-to-right, over `Int` and over wrapping words. -/
theorem P2 : selected "sumPairwise" (select (table intLaws) "sumLeft" "sumPairwise" "sum_exact/all") ∧
    diagnose needExact (pairwise Int) xsB (pairwise Int).values = [] ∧
    selected "sumPairwise" (select (table u32Laws) "sumLeft" "sumPairwise" "sum_exact/all") ∧
    diagnose needExact (pairwise UInt32) xsW (pairwise UInt32).values = [] := by decide

/-- N4: `sumRight` is correct (`sumRight_eq`) and compatible, and still refused: undeclared. -/
theorem N4 : refusedAs .capability (select (table intLaws) "sumLeft" "sumRight" "sum_exact/all") ∧
    diagnose needExact (right Int) xsB (right Int).values = [] := by decide

/-- N5 (b): the same algorithm with a tested claim, for a need of proven: `evidence`. -/
theorem N5b : kindsAre .evidence (diagnose needExact (pairwiseTested Int) xsB (pairwiseTested Int).values) := by
  decide

end Sum

/-! ## Case (c): scaling -/

section Scale
open Realizations.Scale

def xsC : List Nat := [0, 1, 9, 10, 32773, 65535, 65536, 613566756, 613566757, 4294967295]

/-- P3: the wrapping form below the overflow bound, the fixed-point form for `1.2` below `65536`,
and the checked form where `overflow` is allowed. -/
theorem P3 : selected "u32" (select table "exact" "u32" "no-overflow/0.9") ∧
    diagnose needNoOverflow9 u32 xsC u32.values = [] ∧
    selected "fixed" (select table "exact" "fixed" "small/1.2") ∧
    diagnose needSmall12 fixed xsC fixed.values = [] ∧
    selected "u32Checked" (select table "exact" "u32Checked" "all/0.9/overflow") ∧
    diagnose needAll9Overflow u32Checked xsC u32Checked.values = [] ∧
    diagnose needAll9 exact xsC exact.values = [] := by decide

/-- N1 (c): the same claim id, incompatible input range: `precondition`. -/
theorem N1c : kindsAre .precondition (diagnose needAll9 u32 xsC u32.values) := by decide

/-- N2: weaker accuracy: `capability`. -/
theorem N2 : kindsAre .capability (diagnose needSmall9 fixed xsC fixed.values) := by decide

/-- N3 (c): an added failure condition: `capability`. -/
theorem N3c : kindsAre .capability (diagnose needAll9 u32Checked xsC u32Checked.values) := by decide

/-- N5 (c): status too low: `evidence`. -/
theorem N5c : kindsAre .evidence (diagnose needNoOverflow9 u32Tested xsC u32Tested.values) := by decide

/-- N4 (c) and the guard: `u32` is declared for `no-overflow/0.9` only. Asked for `all/0.9` it is
undeclared; it is not reused under the wider need. -/
theorem guardC : refusedAs .capability (select table "exact" "u32" "all/0.9") := by decide

/-- `internal`: a table that declares the same entry twice. -/
theorem internalC : kindsAre .internal (tableDiagnostics (table ++ table.take 1)) ∧
    tableDiagnostics table = [] := by decide

end Scale

/-! ## The printed record (for the report) -/

def showKinds {α β : Type} (ds : List (Diag α β)) : String :=
  toString ((ds.map fun d => reprStr d.kind).eraseDups) ++ s!" ({ds.length} diagnostics)"

open Realizations.Bytes in
#eval showKinds (diagnose (needAny A) (perWordR A 2) xsA (perWordR A 2).values)
open Realizations.Scale in
#eval diagnose needAll9 u32 xsC u32.values
open Realizations.Scale in
#eval diagnose needSmall9 fixed xsC fixed.values
open Realizations.Scale in
#eval diagnose needAll9 u32Checked xsC u32Checked.values
open Realizations.Scale in
#eval diagnose needNoOverflow9 u32Tested xsC u32Tested.values
open Realizations.Sum in
#eval match select (table intLaws) "sumLeft" "sumRight" "sum_exact/all" with
  | .error ds => reprStr ds | .ok _ => "selected"

end Realizations.Controls
