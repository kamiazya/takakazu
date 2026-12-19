import M8.Extract
/-!
# M8: the M1 kernel graph over every constant of an imported environment

Per constant: the M1 kernel view (`visit` on type and value, M1's tags and role) in a fresh
`MetaM` state, plus the tag `ir` when the compiler's IR has a declaration of that name, and `csimp=<g>` when a
`@[csimp]` theorem replaces the constant by `g` in compiled code (not an edge; reported separately).
The LCNF view of M1 is not computed here.

If the extraction of one constant throws (e.g. heartbeats), the constant is still written: its
edges are every constant of type and value, all as `runtime` (conservative for reachability),
and the error is kept in `notes`.

Closures (kernel+ur, as M1 `tools/closures.py`): for `f` with a constant `f._unsafe_rec`, use the
edges of `f._unsafe_rec` with every `g._unsafe_rec` renamed to `g`, plus `f`'s own type-only edges.
Views: `rt` follows edges with class `runtime`; `rtty` also follows `type` edges whose target is
not erased (theorem, `prop` or `proofvalued`).
-/

namespace M8
open Lean Meta

structure Node where
  edges : Array (Name × List String)
  erased : Bool

def extractOne (n : Name) (ci : ConstantInfo) : MetaM (List String × String × List (Name × List String) × Array String) := do
  let env ← getEnv
  let (tags, role) ← tagsOf n ci
  let tags := if (IR.findEnvDecl env n).isSome then tags ++ ["ir"] else tags
  let tags := match (Compiler.CSimp.ext.getState env).map.find? n with
    | some e => tags ++ [s!"csimp={e.toDeclName}"]
    | none => tags
  let ((), (tyUses, tyNotes)) ← (visit ci.type "type").run (#[], #[])
  let thm := ci matches .thmInfo _
  let replaced := isExtern env n || (Compiler.getImplementedBy? env n).isSome
  let valPos := if thm then "proof" else if replaced then "reference" else "runtime"
  let (valUses, valNotes) ← match ci.value? (allowOpaque := true) with
    | some v => do let ((), r) ← (visit v valPos).run (#[], #[]); pure r
    | none => pure (#[], #[])
  let tyUses := if thm then tyUses.map (fun (t, _) => (t, "proof")) else tyUses
  let mut uses := tyUses ++ valUses
  if let some impl := Compiler.getImplementedBy? env n then uses := uses.push (impl, "runtime")
  if let some f := getInitFnNameFor? env n then uses := uses.push (f, "runtime")
  let merged := mergeUses env uses
  return (tags, role, merged.toList, tyNotes ++ valNotes)

def fallback (env : Environment) (ci : ConstantInfo) : List (Name × List String) :=
  let cs := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
  let m := mergeUses env (cs.map (·, "runtime"))
  m.toList

def ur : String := "_unsafe_rec"

def strip (n : Name) : Name := match n with
  | .str p s => if s == ur then p else n
  | _ => n

def edgesUr (g : Std.HashMap Name Node) (n : Name) : Array (Name × List String) :=
  let own := (g.get? n).map (·.edges) |>.getD #[]
  match g.get? (.str n ur) with
  | some u =>
    let rec' := u.edges.map fun (d, cs) => (strip d, cs)
    rec' ++ own.filter fun (_, cs) => cs.contains "type" && !cs.contains "runtime"
  | none => own

def follows (g : Std.HashMap Name Node) (view : String) (d : Name) (cs : List String) : Bool :=
  cs.contains "runtime" ||
    (view == "rtty" && cs.contains "type" && !((g.get? d).map (·.erased) |>.getD true))

def closure (g : Std.HashMap Name Node) (view : String) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots.toArray
  while stack.size > 0 do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n || !g.contains n then continue
    seen := seen.insert n
    for (d, cs) in edgesUr g n do
      if follows g view d cs && !seen.contains d then stack := stack.push d
  return seen

end M8
