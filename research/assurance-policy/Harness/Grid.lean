import Harness.Fixture
import Harness.Cases
import Std.Data.HashMap

/-!
# The grid harness

`run P args` evaluates the path `P` (the product, the zero copy or a mutant):

* `grid`: one JSON line per cell of section 3, in its order;
* `subset`: the number of cells whose two `D` records differ, the stride `k` (Amendment 0) and
  the number of subset cells, then one JSON line per subset cell, with the claims reversed;
* `cases`: the single cases E1 to E13 on `P` (`Harness.Cases`), one line each.

The printer runs as compiled code (`lean_exe`), never in the kernel.
-/

namespace AssurancePolicyTrial.Harness

/-- The cells in the order of section 3: `(index, policy index, D-list, R kind)`. -/
def cells : List (Nat × Nat × (Nat × Nat) × Nat) := Id.run do
  let mut out := #[]
  let mut i := 0
  for pi in List.range policies.length do
    for d in dLists do
      for r in List.range rKinds do
        out := out.push (i, pi, d, r)
        i := i + 1
  return out.toList

/-- The reverse-order subset (section 3, Amendment 0): the number `n` of cells whose `D`-list
has two different records, the stride `k`, and every `k`-th of them from the first, up to
1,000. -/
def subset : Nat × Nat × List (Nat × Nat × (Nat × Nat) × Nat) :=
  let eligible := cells.filter fun (_, _, d, _) => d.1 != d.2 && d.1 != absent && d.2 != absent
  let n := eligible.length
  let k := Id.run do
    let mut k := n / 1000
    while Nat.gcd k 6 != 1 do k := k + 1
    return k
  let chosen := ((List.range eligible.length).filter (· % k == 0)).filterMap (eligible[·]?)
  (n, k, chosen.take 1000)

/-- One cell, with the strict results taken from `cache` or computed and stored there. -/
def cellLine (P : PathOps) (cache : IO.Ref (Std.HashMap String (String × String)))
    (i pi : Nat) (d : Nat × Nat) (r : Nat) (reversed : Bool) : IO String := do
  let spec := policySpecs.getD pi (.proven, [], none)
  let pol := policy spec.1 spec.2.1 spec.2.2
  let cs := if reversed then (cellClaims d r).reverse else cellClaims d r
  let req := P.request pol
  let v0 := v0Request spec
  let key := s!"{jrequest req}|{jrequest v0}|{d.1},{d.2},{r},{reversed}"
  let strict ← match (← cache.get)[key]? with
    | some v => pure v
    | none => do
      let v := strictJson P req v0 cs
      cache.modify (·.insert key v)
      pure v
  return cellJson P i pi d r reversed pol cs strict (jrequest v0)

/-- The words of a line, separated by spaces. -/
def words (s : String) : List String :=
  let go := fun (c : Char) (acc : List (List Char)) => match acc with
    | [] => if c == ' ' || c == '\n' then [[]] else [[c]]
    | w :: ws => if c == ' ' || c == '\n' then [] :: w :: ws else (c :: w) :: ws
  (s.toList.foldr go []).filterMap fun w => if w.isEmpty then none else some (String.ofList w)

/-- `grid [shard shards]`: the cells `i` with `i % shards = shard`, in order (all by default);
`serve`: chunks of cells on request; `subset`; `cases`. -/
def run (P : PathOps) (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let cache ← IO.mkRef ({} : Std.HashMap String (String × String))
  match args with
  | ["grid"] | ["grid", _, _] =>
    let (shard, shards) := match args with
      | [_, a, b] => (a.toNat!, b.toNat!)
      | _ => (0, 1)
    for (i, pi, d, r) in cells do
      if i % shards == shard then
        out.putStrLn (← cellLine P cache i pi d r false)
    return 0
  | ["serve"] =>
    -- Requests on standard input: `<first> <end> <file>`; the cells `first ≤ i < end` are
    -- written to `file`, then `done` is printed. One process keeps its cache across requests.
    let inp ← IO.getStdin
    let arr := cells.toArray
    repeat
      let line ← inp.getLine
      if line.isEmpty then break
      match words line with
      | [a, b, f] =>
        IO.FS.withFile (System.FilePath.mk f) .write fun h => do
          for j in [a.toNat! : b.toNat!] do
            match arr[j]? with
            | some (i, pi, d, r) => h.putStrLn (← cellLine P cache i pi d r false)
            | none => pure ()
        out.putStrLn "done"
        out.flush
      | _ => break
    return 0
  | ["subset"] =>
    let (n, k, chosen) := subset
    out.putStrLn s!"cells with two different D records: {n}"
    out.putStrLn s!"stride k: {k}"
    out.putStrLn s!"subset cells: {chosen.length}"
    for (i, pi, d, r) in chosen do
      out.putStrLn (← cellLine P cache i pi d r true)
    return 0
  | ["cases"] =>
    for (name, c) in cases do
      out.putStrLn s!"{name} {if c P then "pass" else "FAIL"}"
    return 0
  | _ =>
    IO.eprintln "usage: grid-<path> grid [shard shards]|subset|cases"
    return 2

end AssurancePolicyTrial.Harness
