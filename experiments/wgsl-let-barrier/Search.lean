import WgslLetBarrier.LetSplit
import WgslLetBarrier.Functions

/-!
The visible set V (PREREGISTRATION.md, section 5.2), outside the kernel, and the Lean values on
it (`F32Program.eval`, the tree's value). V (i): the inputs of wgsl-reassociation's search
(`../wgsl-reassociation/records/control-search.json`): C1's `r` for F2 and F3, C2's `(l, a, b)`
for F4, C5's `(a, b)` for `fast_two_sum_err`. V (ii): for each decision function, the first 64
draws on which the tree and the searched order differ under `Evidentc.Binary32`: xorshift32
(13, 17, 5) from the seed `0x2545F491`, restarted for each function, each parameter in `[1, 2)`
drawn in the order of declaration, at most `2^20` draws.

`lake exe search` prints the record (`records/search.json`), one JSON object per function;
`lake exe search text` prints V as lines `NAME LEAN X1 ... XK` (hex words) for the Rust checks.
-/

open Evidentc Evidentc.Binary32 Evidentc.Ir WgslLetBarrier

def seed : UInt32 := 0x2545F491
def count : Nat := 2 ^ 20
def found : Nat := 64

def next (s : UInt32) : UInt32 :=
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 17); s ^^^ (s <<< 5)

def unitBits (w : UInt32) : BitVec 32 := BitVec.ofNat 32 (0x3F800000 ||| (w.toNat &&& 0x7FFFFF))

def hexRaw (x : BitVec 32) : String :=
  let s := String.mk (Nat.toDigits 16 x.toNat)
  "0x" ++ "".pushn '0' (8 - s.length) ++ s

def hex (x : BitVec 32) : String := "\"" ++ hexRaw x ++ "\""

/-- The tree's value: the Lean value of the program (`none` printed as `null`). -/
def lean (p : F32Program) (xs : List (BitVec 32)) : Option (BitVec 32) := p.eval (xs.map .inr)

def leanHex (p : F32Program) (xs : List (BitVec 32)) : String :=
  match lean p xs with | some v => hex v | none => "null"

/-- The searched orders of section 5.2 (ii). -/
def order : String → List (BitVec 32) → BitVec 32
  | "cube_lit_diff", [rl, rm] =>
    let k1 := ofDecimal 40767416621 10; let k2 := ofDecimal 33077115913 10
    sub (mul (mul rl (mul rl k1)) rl) (mul (mul rm (mul rm k2)) rm)
  | "cube", [r] => mul r (mul r r)
  | "cube_tenth", [r] => mul (mul r (mul r (ofDecimal 1 1))) r
  | "sum_lit", [l, a, b] => add l (add (mul a (ofDecimal 1 1)) (mul b (ofDecimal 3 1)))
  | _, _ => 0

/-- The first `found` of `count` draws whose tree and order differ, with the last draw. -/
def search (n : String) (p : F32Program) : List (List (BitVec 32)) × Nat := Id.run do
  let mut s := seed
  let mut acc : Array (List (BitVec 32)) := #[]
  let mut last := 0
  for i in [1:count + 1] do
    if acc.size < found then
      let mut xs := []
      for _ in [0:p.params.length] do
        s := next s
        xs := xs ++ [unitBits s]
      if lean p xs != some (order n xs) then
        acc := acc.push xs; last := i
  return (acc.toList, last)

/-- V (i), from wgsl-reassociation's record. -/
def visibleI : String → List (List (BitVec 32))
  | "cube" | "cube_tenth" => [[0x3f974626]]
  | "sum_lit" => [[0x3f974626, 0x3fadbbaf, 0x3fd75123]]
  | "fast_two_sum_err" => [[0x3fa4b63a, 0x3f9a74ab]]
  | _ => []

def list (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def visible : List (String × F32Program) := decisions ++ [("fast_two_sum_err", TwoSum.fastProgram)]

def entry (n : String) (p : F32Program) (draws : List (List (BitVec 32)) × Nat) : String :=
  let vi := visibleI n
  let base := s!"\"function\": \"{n}\", \"visible_i\": {list (vi.map fun xs => list (xs.map hex))}, " ++
    s!"\"lean_i\": {list (vi.map (leanHex p))}"
  if decisions.any (·.1 == n) then
    let (xs, last) := draws
    "{" ++ base ++ s!", \"order_i\": {list (vi.map fun x => hex (order n x))}, " ++
      s!"\"found\": {xs.length}, \"last_draw\": {last}, \"inputs\": {list (xs.map fun x => list (x.map hex))}, " ++
      s!"\"lean\": {list (xs.map (leanHex p))}, \"order\": {list (xs.map fun x => hex (order n x))}" ++ "}"
  else "{" ++ base ++ "}"

def main (args : List String) : IO UInt32 := do
  let text := args == ["text"]
  if !text && !args.isEmpty then IO.eprintln "usage: search [text]"; return 2
  if !text then
    IO.println ("{\"tool\": \"lake exe search (Search.lean), Evidentc.Binary32 and F32Program.eval\", " ++
      s!"\"generator\": \"xorshift32 (13, 17, 5)\", \"seed\": {hex (BitVec.ofNat 32 seed.toNat)}, " ++
      s!"\"max_draws\": {count}, \"wanted\": {found}, \"input_range\": \"[1, 2)\"" ++ "}")
  for (n, p) in visible do
    let draws := if decisions.any (·.1 == n) then search n p else ([], 0)
    if text then
      for xs in visibleI n ++ draws.1 do
        let l := match lean p xs with | some v => hexRaw v | none => "none"
        IO.println (" ".intercalate (n :: l :: xs.map hexRaw))
    else IO.println (entry n p draws)
  return 0
