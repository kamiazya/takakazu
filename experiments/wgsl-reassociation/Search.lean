import Evidentc.Target.Binary32

/-!
The search, outside the kernel, for the inputs of the controls C1, C2, C5 and C6 (H4), on the
model's own bit-level semantics (`Evidentc.Binary32`, round-to-nearest-even). Inputs are drawn
with xorshift32 from a fixed seed, each in `[1, 2)` (exponent of `1`, the 23 low bits of the
word); the search stops at the first input whose two values differ, and at most `2^20` inputs
are tried per control. C6 has its inputs fixed by the pre-registration and is only evaluated.
Prints one JSON object; `Controls.lean` decides the found inputs in the kernel.
-/

open Evidentc.Binary32

def seed : UInt32 := 0x2545F491
def count : Nat := 2 ^ 20

def next (s : UInt32) : UInt32 :=
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 17); s ^^^ (s <<< 5)

def unitBits (w : UInt32) : BitVec 32 := BitVec.ofNat 32 (0x3F800000 ||| (w.toNat &&& 0x7FFFFF))

def hex (x : BitVec 32) : String :=
  let s := String.mk (Nat.toDigits 16 x.toNat)
  "\"0x" ++ "".pushn '0' (8 - s.length) ++ s ++ "\""

/-- The first of `count` draws of `k` inputs whose two values differ, with its index. -/
def find (k : Nat) (vals : List (BitVec 32) → BitVec 32 × BitVec 32) :
    Option (Nat × List (BitVec 32)) := Id.run do
  let mut s := seed
  for i in [1:count + 1] do
    let mut xs := []
    for _ in [0:k] do
      s := next s
      xs := xs ++ [unitBits s]
    let (t, a) := vals xs
    if t != a then return some (i, xs)
  return none

def k1 := ofDecimal 1 1
def k2 := ofDecimal 3 1
def c1 : List (BitVec 32) → BitVec 32 × BitVec 32
  | [r] => (mul (mul (mul r r) r) k1, mul (mul r (mul r k1)) r)
  | _ => (0, 0)
def c2 : List (BitVec 32) → BitVec 32 × BitVec 32
  | [l, a, b] => (add (add l (mul a k1)) (mul b k2), add l (add (mul a k1) (mul b k2)))
  | _ => (0, 0)
def c5 : List (BitVec 32) → BitVec 32 × BitVec 32
  | [a, b] => (sub (add a b) a, b)
  | _ => (0, 0)

def entry (name : String) (k : Nat) (vals : List (BitVec 32) → BitVec 32 × BitVec 32) : String :=
  match find k vals with
  | some (i, xs) =>
    let (t, a) := vals xs
    s!"\"{name}\": \{\"found\": true, \"draw\": {i}, \"inputs\": [{", ".intercalate (xs.map hex)}], \"values\": [{hex t}, {hex a}]}"
  | none => s!"\"{name}\": \{\"found\": false, \"draws\": {count}}"

def main : IO Unit := do
  let (t6, a6) := (add (add 0x3F800000 0x33800000) 0x33800000, add 0x3F800000 (add 0x33800000 0x33800000))
  IO.println ("{\"tool\": \"lake exe search (Search.lean), Evidentc.Binary32\", \"generator\": \"xorshift32 (13, 17, 5)\", " ++
    s!"\"seed\": {hex (BitVec.ofNat 32 seed.toNat)}, \"max_draws\": {count}, \"input_range\": \"[1, 2)\", " ++
    entry "C1" 1 c1 ++ ", " ++ entry "C2" 3 c2 ++ ", " ++ entry "C5" 2 c5 ++ ", " ++
    s!"\"C6\": \{\"found\": {t6 != a6}, \"draw\": null, \"inputs\": [\"0x3f800000\", \"0x33800000\", \"0x33800000\"], \"values\": [{hex t6}, {hex a6}]}}")
