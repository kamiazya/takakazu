import Evidentc.Ir.Storage.Kernel

/-!
# Lowering the loop nest of an `f32` indexed program to a kernel, and the per-cell check

An `f32` indexed program (`Evidentc.Ir.F32IndexedProgram`) whose body is a nest of one to
three loops, each the only statement of the body around it, with a straight-line body of
loads and stores inside (`nest`), becomes a `Kernel`: the counters of the loops are read
from `global_invocation_id`, and the innermost body runs once per invocation. The statements
are lowered by the lowering of the loop form (`Evidentc.Ir.FIStmt.toWgsl`).

## The per-cell check (`perCellChecked`)

Besides `F32IndexedProgram.checked`, the program must satisfy, decidably:

* the shape: one to three loops in a nest, counts below `2^32`, and a straight-line body
  inside with at least one store;
* **writes only at the invocation's own cell**: every store has the same index expression
  `e₀`, the index of the first store (`ownIndex`), syntactically;
* **reads of written arrays only at the own cell**: every load from an array that the body
  stores to has the index `e₀`; loads from other arrays may read any cell;
* **distinct own cells**: the values of `e₀` over the ids of the grid, in the order of the
  loops, are below the length and strictly increasing (`cellsOk`, computed by evaluating
  `e₀` at every id). This is a sufficient condition for distinct cells, which refuses some
  layouts whose cells are distinct in another order;
* every stored array is writable, and `gid`, the name of the parameter of the entry point,
  is not a name of the program.

The first two and the last condition say that no invocation writes a cell that another one
writes or reads: an invocation writes only cells `e₀(t)` of the stored arrays, and reads a
stored array only at `e₀(t)`, and `e₀` takes distinct values on distinct ids.
-/

namespace Evidentc.Ir.Storage

open Evidentc

/-- The body of a nest of loops `cs` (outer first) around `inner`. -/
def nestBody : List (String × Nat) → List Ir.FIStmt → List Ir.FIStmt
  | [], inner => inner
  | (c, n) :: cs, inner => [.loop c n (nestBody cs inner)]

/-- The loops of a body that is a single loop, recursively, and the body inside them, looking
at most `fuel` loops deep. -/
def nestUpTo : Nat → List Ir.FIStmt → List (String × Nat) × List Ir.FIStmt
  | fuel + 1, [.loop c n b] => ((c, n) :: (nestUpTo fuel b).1, (nestUpTo fuel b).2)
  | _, ss => ([], ss)

/-- The loops of a body that is a single loop, recursively, at most four deep (one more than
a kernel may have, so that a deeper nest is seen and refused), and the body inside them. -/
def nest (ss : List Ir.FIStmt) : List (String × Nat) × List Ir.FIStmt := nestUpTo 4 ss

theorem nestBody_nestUpTo : ∀ (fuel : Nat) (ss : List Ir.FIStmt),
    nestBody (nestUpTo fuel ss).1 (nestUpTo fuel ss).2 = ss
  | 0, ss => rfl
  | fuel + 1, [.loop c n b] => by simp only [nestUpTo, nestBody, nestBody_nestUpTo fuel b]
  | _ + 1, [] => rfl
  | _ + 1, [.load _ _ _] => rfl
  | _ + 1, [.store _ _ _] => rfl
  | _ + 1, _ :: _ :: _ => by simp [nestUpTo, nestBody]

theorem nestBody_nest (ss : List Ir.FIStmt) : nestBody (nest ss).1 (nest ss).2 = ss :=
  nestBody_nestUpTo 4 ss

/-- The index of the first store. -/
def ownIndex : List Ir.FIStmt → Option Ir.Expr
  | [] => none
  | .store _ e _ :: _ => some e
  | _ :: ss => ownIndex ss

/-- The arrays that the statements store to. -/
def irStored : List Ir.FIStmt → List Nat
  | [] => []
  | .store a _ _ :: ss => a :: irStored ss
  | _ :: ss => irStored ss

/-- Straight-line statements that store only to arrays of `W` at `e₀`, and load from an array
of `W` only at `e₀`. -/
def ownCellOnly (W : List Nat) (e₀ : Ir.Expr) : List Ir.FIStmt → Bool
  | [] => true
  | .load _ a e :: ss => (!W.contains a || e == e₀) && ownCellOnly W e₀ ss
  | .store a e _ :: ss => W.contains a && e == e₀ && ownCellOnly W e₀ ss
  | .loop .. :: _ => false

/-- The ids of a nest of loops, in the order in which the loops visit them, each the list of
the counters' values, outer first. -/
def lexIds : List (String × Nat) → List (List Nat)
  | [] => [[]]
  | (_, n) :: cs => (List.range n).flatMap fun k => (lexIds cs).map (k :: ·)

/-- The `global_invocation_id` of the values `g` of the counters, outer first: the innermost
is `x`. -/
def gidOf (g : List Nat) : Gid := Gid.ofComps (g.map (BitVec.ofNat 32)).reverse

/-- The ids of the invocations of the grid of the counters `cs`, in the order of the loops. -/
def gridIds (cs : List (String × Nat)) : List Gid := (lexIds cs).map gidOf

/-- The values of the counters `cs`, outer first, that an invocation reads from its id. -/
def counterValuesOf (cs : List (String × Nat)) (t : Gid) : List (BitVec 32) :=
  (t.comps.take cs.length).reverse

/-- The own cell of the invocation `t`: `e₀` with the counters bound as the invocation binds
them. -/
def cellOf (cs : List (String × Nat)) (e₀ : Ir.Expr) (t : Gid) : Option Nat :=
  (e₀.eval (bindCounters cs (counterValuesOf cs t) [])).map BitVec.toNat

/-- Each element is below the next, the first above `a`. -/
def increasingFrom (a : Nat) : List Nat → Bool
  | [] => true
  | b :: l => decide (a < b) && increasingFrom b l

/-- Each element is below the next. -/
def increasing : List Nat → Bool
  | [] => true
  | a :: l => increasingFrom a l

/-- The own cells of the grid exist, are below `len` and strictly increase in the order of
the loops. -/
def cellsOk (cs : List (String × Nat)) (e₀ : Ir.Expr) (len : Nat) : Bool :=
  match (gridIds cs).mapM (cellOf cs e₀) with
  | some l => increasing l && l.all (· < len)
  | none => false

namespace PerCell

variable (p : Ir.F32IndexedProgram)

def counters : List (String × Nat) := (nest p.body).1
def inner : List Ir.FIStmt := (nest p.body).2

end PerCell

/-- The per-cell check of the module documentation, with the own index `e₀`. -/
def perCellWith (p : Ir.F32IndexedProgram) (e₀ : Ir.Expr) : Bool :=
  let cs := PerCell.counters p
  let inner := PerCell.inner p
  p.checked && decide (1 ≤ cs.length) && decide (cs.length ≤ 3) && cs.all (fun c => decide (c.2 < 2 ^ 32)) &&
    ownCellOnly (irStored inner) e₀ inner && cellsOk cs e₀ p.len &&
    (irStored inner).all (fun a => (p.arrays.map (·.2))[a]? == some true) && !p.names.contains "gid"

/-- The per-cell check: there is a store, and the program passes `perCellWith` with the index
of the first store. -/
def perCellChecked (p : Ir.F32IndexedProgram) : Bool :=
  match ownIndex (PerCell.inner p) with
  | some e₀ => perCellWith p e₀
  | none => false

/-- The kernel of a program, with the bounds check. -/
def toKernel (name : String) (p : Ir.F32IndexedProgram) : Kernel where
  name := name
  arrays := p.arrays
  len := p.len
  counters := PerCell.counters p
  boundsCheck := true
  body := (PerCell.inner p).map Ir.FIStmt.toWgsl

/-- The name of the entry point is an identifier, not predeclared, and not the name of an
array (both are declared at module scope). -/
def entryNameOk (name : String) (p : Ir.F32IndexedProgram) : Bool :=
  Target.validName name && !(p.arrays.map (·.1)).contains name

def perCellMessage : String :=
  "the program is not checked (see F32IndexedProgram.uncheckedMessage), or its body is not a " ++
  "nest of one to three loops around straight-line loads and stores with at least one store, " ++
  "or a store's index differs from the index of the first store, or a load from a stored " ++
  "array has another index, or the cells of that index over the grid are not strictly " ++
  "increasing in the order of the loops and below the length, or a stored array is not " ++
  "writable, or a name of the program is gid, or the name of the entry point is not an " ++
  "identifier or is the name of an array"

/-- The checked lowering: refuses a program that does not pass `perCellChecked`. -/
def toKernel? (name : String) (p : Ir.F32IndexedProgram) : Except String Kernel :=
  if perCellChecked p && entryNameOk name p then .ok (toKernel name p) else .error perCellMessage


/-! ## Refused entry point names

The name of the entry point is printed verbatim, and `entryNameOk` requires it to be
`Target.validName`. Checked by the kernel, on a program that the lowering accepts with a valid
name: a name that would end the function and start another, the empty name, two keywords and a
name with upper case letters are refused. -/

namespace NameTest

/-- `b[i] = a[i] + a[i]` for `i < 3`. -/
private def double : Ir.F32IndexedProgram :=
  ⟨3, [("a", false), ("b", true)],
    [.loop "i" 3 [.load "x" 0 (.var "i"), .store 1 (.var "i") (.add (.var "x") (.var "x"))]]⟩

example : ["f(x: u32) -> u32 { 0 }\npub fn g", "", "fn", "loop", "CamelCase"].all (fun n =>
    !(toKernel? n double).toBool) = true := by
  decide +kernel
example : (toKernel? "double" double).toBool = true := by decide +kernel

end NameTest

end Evidentc.Ir.Storage
