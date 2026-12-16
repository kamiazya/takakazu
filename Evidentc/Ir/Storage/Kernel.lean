import Evidentc.Ir.F32IndexedLower

/-!
# A WGSL compute entry point over storage buffers, one cell per invocation

A `Kernel` is the WGSL text

```
@group(0) @binding(0) var<storage, read> cur: array<f32, N>;
@group(0) @binding(1) var<storage, read_write> prev: array<f32, N>;

@compute @workgroup_size(8, 8, 1)
fn NAME(@builtin(global_invocation_id) gid: vec3<u32>) {
    if (gid.x >= 6u) || (gid.y >= 6u) || (gid.z >= 1u) {
        return;
    }
    let j = gid.y;
    let i = gid.x;
    let x = cur[e];            -- Wgsl.FIStmt.load, from array 0
    prev[e] = v;               -- Wgsl.FIStmt.store, to array 1
}
```

with one storage binding per array (`read` or `read_write`), the counters `counters` (outer
first; the innermost one reads `gid.x`, the next `gid.y`, the next `gid.z`), a bounds check
(`boundsCheck`) and a straight-line body of the statements of `Evidentc.Wgsl.FIStmt` (the
ones of the loop form, `Evidentc.Target.WgslF32Indexed`), whose indices and values are the
same `Wgsl.Expr` ASTs and are printed by the same expression printer (`Wgsl.Expr.print`).

## Semantics (modelled, not proven against WGSL)

* `Kernel.invoke ops o k arrs t`: one invocation with `global_invocation_id = t`, on the
  contents `arrs` of the storage buffers. With the bounds check, an id past the grid (a
  counter component `≥` its count, or an unused component `≠ 0`) returns at once and changes
  nothing. Otherwise the counters are bound to the components of `t`, and the body runs as
  the body of a WGSL function of `Evidentc.Wgsl` does, over the binary32 interface `ops`,
  with `o` for an access out of range (§ 6.5.7), reading and writing the buffers in place.
* `Kernel.dispatch ops o k arrs ids`: the invocations of the ids `ids`, run one after the
  other, each to its end, in the order of the list. This is the modelled assumption about
  the GPU: WGSL runs the invocations of a dispatch concurrently, and the model says that the
  result is that of some sequential order of whole invocations. The theorem of
  `Evidentc.Ir.Storage.Theorem` holds for every order, and for the programs that the per-cell
  lowering accepts no invocation reads or writes a cell that another one writes, so every
  interleaving of their accesses has the same result as such an order; that a WGSL
  implementation behaves so (the memory model of WGSL for accesses without a data
  race) is assumed, not proven.
* A store to a `read` binding is a shader-creation error in WGSL; the model gives such a
  kernel no value (`Kernel.valid`), and so it does with names that are not distinct and a
  length of `0`.

This module depends on Lean core and the shared evidentc library only.
-/

namespace Evidentc.Ir.Storage

open Evidentc
open Evidentc.Template (fill)

/-- The components `(x, y, z)` of `global_invocation_id`. -/
abbrev Gid := BitVec 32 × BitVec 32 × BitVec 32

/-- `[x, y, z]`. -/
def Gid.comps (t : Gid) : List (BitVec 32) := [t.1, t.2.1, t.2.2]

/-- The id with the components `vs`, innermost first, and `0` for the components past them. -/
def Gid.ofComps : List (BitVec 32) → Gid
  | [] => (0, 0, 0)
  | [x] => (x, 0, 0)
  | [x, y] => (x, y, 0)
  | x :: y :: z :: _ => (x, y, z)

/-- The names of the components, as WGSL writes them. -/
def compNames : List String := ["x", "y", "z"]

/-- A compute entry point over storage buffers. -/
structure Kernel where
  name : String
  /-- Each binding: the name of the array and whether it is `read_write` (else `read`). -/
  arrays : List (String × Bool)
  len : Nat
  /-- The counters and their counts, outer first; the last one reads `gid.x`. -/
  counters : List (String × Nat)
  boundsCheck : Bool
  body : List Wgsl.FIStmt
  deriving Repr

/-- The values of the counters, outer first, from the id: the innermost counter takes `x`. -/
def Kernel.counterValues (k : Kernel) (t : Gid) : List (BitVec 32) :=
  (t.comps.take k.counters.length).reverse

/-- Bind the counters, outer first, as immutable `u32` values; the innermost ends first in
the environment, as in a nest of loops. -/
def bindCounters : List (String × Nat) → List (BitVec 32) → Ir.Env → Ir.Env
  | (c, _) :: cs, v :: vs, env => bindCounters cs vs ((c, false, v) :: env)
  | _, _, env => env

/-- The id is in the grid: every counter's component is below its count, and every unused
component is `0`. -/
def Kernel.inGrid (k : Kernel) (t : Gid) : Bool :=
  ((k.counters.zip (k.counterValues t)).all fun (c, v) => decide (v.toNat < c.2)) &&
    (t.comps.drop k.counters.length).all (· == 0)

/-- The arrays that `Wgsl.FIStmt.store` writes, in a straight-line body. -/
def storedArrays : List Wgsl.FIStmt → List Nat
  | [] => []
  | .store a _ _ :: ss => a :: storedArrays ss
  | _ :: ss => storedArrays ss

/-- The kernel is one that WGSL accepts as far as the model sees: a length of at least `1`,
one to three counters, distinct names (the bindings, the counters, `gid` and the
declarations of the body), and a store only to a `read_write` binding. -/
def Kernel.valid (k : Kernel) : Bool :=
  decide (0 < k.len) && decide (1 ≤ k.counters.length) && decide (k.counters.length ≤ 3) &&
    decide (k.arrays.map (·.1) ++ k.counters.map (·.1) ++ Wgsl.fDeclNames k.body ++ ["gid"]).Nodup &&
    (storedArrays k.body).all fun a => (k.arrays.map (·.2))[a]? == some true

section Semantics

variable {F : Type} (ops : Binary32Ops F)

/-- One invocation with `global_invocation_id = t`, on the contents `arrs` of the buffers. -/
def Kernel.invoke (o : OobOf F) (k : Kernel) (arrs : List (List F)) (t : Gid) :
    Option (List (List F)) :=
  if k.boundsCheck && !k.inGrid t then some arrs
  else (Wgsl.execFIStmts ops o (bindCounters k.counters (k.counterValues t) [], [], arrs) k.body).map
    (·.2.2)

/-- The invocations of `ids`, each to its end, in the order of the list, on buffers of one
array of `len` values per binding; `none` unless the kernel is `valid`. -/
def Kernel.dispatch (o : OobOf F) (k : Kernel) (arrs : List (List F)) (ids : List Gid) :
    Option (List (List F)) :=
  if arrs.length = k.arrays.length ∧ arrs.all (·.length == k.len) ∧ k.valid then
    ids.foldlM (k.invoke ops o) arrs
  else none

end Semantics

/-- The ids `(x, y, z)` with `x < nx`, `y < ny`, `z < nz`, `x` fastest: the ids of a dispatch
whose numbers of invocations along the three axes are `nx`, `ny`, `nz`. -/
def boxIds (nx ny nz : Nat) : List Gid :=
  (List.range nz).flatMap fun z => (List.range ny).flatMap fun y => (List.range nx).map fun x =>
    (BitVec.ofNat 32 x, BitVec.ofNat 32 y, BitVec.ofNat 32 z)

/-! ## Printer -/

def bindingTemplate : String :=
  "@group(0) @binding($binding) var<storage, $access> $name: $type;"
def entryTemplate : String :=
  "@compute @workgroup_size($size)\nfn $fn_name(@builtin(global_invocation_id) gid: vec3<u32>) {\n$body}"
def boundTemplate : String := "(gid.$comp >= $count)"
def boundSeparator : String := " || "
def boundsTemplate : String := "if $cond {"
def returnLine : String := "return;"
def counterTemplate : String := "let $var = gid.$comp;"
def storageLoadTemplate : String := "let $name = $state[$index];"
def storageStoreTemplate : String := "$state[$index] = $value;"
def accessRead : String := "read"
def accessReadWrite : String := "read_write"

/-- The fixed workgroup size for one, two or three counters. -/
def workgroupSize : Nat → List Nat
  | 1 => [64, 1, 1]
  | 2 => [8, 8, 1]
  | _ => [4, 4, 4]

/-- The line of a statement of the body; a loop has none (the body of a kernel is
straight-line). -/
def stmtLine (names : List String) : Wgsl.FIStmt → List String
  | .load n a e => [fill storageLoadTemplate [("name", n), ("state", names.getD a ""), ("index", e.print)]]
  | .store a e v =>
    [fill storageStoreTemplate [("state", names.getD a ""), ("index", e.print), ("value", v.print)]]
  | .forRange .. => []

/-- The counts of the components `x`, `y`, `z`: the counters innermost first, then `1`. -/
def Kernel.compCounts (k : Kernel) : List Nat :=
  (k.counters.map (·.2)).reverse ++ List.replicate (3 - k.counters.length) 1

def Kernel.print (k : Kernel) : String :=
  let line (s : String) : String := fill Wgsl.stmtLineTemplate [("stmt", s)] ++ "\n"
  let bindings := (k.arrays.zipIdx).map fun ((n, w), i) =>
    fill bindingTemplate [("binding", toString i), ("access", if w then accessReadWrite else accessRead),
      ("name", n), ("type", Wgsl.f32ArrayType k.len)] ++ "\n"
  let bounds := boundSeparator.intercalate ((compNames.zip k.compCounts).map fun (c, n) =>
    fill boundTemplate [("comp", c), ("count", (Wgsl.Expr.lit n).print)])
  let check := if k.boundsCheck then
      line (fill boundsTemplate [("cond", bounds)]) ++ line (fill Wgsl.stmtLineTemplate [("stmt", returnLine)]) ++
        line Wgsl.blockEndTemplate
    else ""
  let counters := (k.counters.reverse.zip compNames).reverse.map fun ((c, _), comp) =>
    line (fill counterTemplate [("var", c), ("comp", comp)])
  let body := (k.body.flatMap (stmtLine (k.arrays.map (·.1)))).map line
  String.join bindings ++ "\n" ++
    fill entryTemplate [("size", ", ".intercalate ((workgroupSize k.counters.length).map toString)),
      ("fn_name", k.name), ("body", check ++ String.join counters ++ String.join body)]

end Evidentc.Ir.Storage
