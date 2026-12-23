import Lean
import Evidentc.Realization.Examples

/-! P1c calibration (research/offer-interface-trial-7/p1c/PROBLEMS.md). Imports `main` only.
Nothing here is a declaration of F, and every problem is an `example`. -/

set_option Elab.async false

open Lean Elab Command

/-- `#cal id in cmd`: elaborate `cmd` and print its heartbeats, wall time in ms, whether it
had an error, and the first line of its first error (PROBLEMS.md 4.1). -/
syntax (name := calCmd) "#cal " ident " in " command : command

@[command_elab calCmd] def elabCal : CommandElab := fun stx => do
  let id := stx[1].getId
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  elabCommand stx[3]
  let t1 ← IO.monoNanosNow
  let h1 ← IO.getNumHeartbeats
  let msgs := (← get).messages
  let errs := msgs.toList.filter (·.severity == .error)
  let first ← match errs with
    | [] => pure ""
    | m :: _ => do
      let s ← m.data.toString
      pure ((s.splitOn "\n").headD "")
  modify fun s => { s with messages := before ++ msgs }
  logInfo m!"CAL {id} heartbeats={h1 - h0} ms={(t1 - t0) / 1000000} ok={errs.isEmpty} err={first}"

namespace Cal
open Evident.Verification Evidentc Evidentc.Realization Evidentc.Realization.Examples

/-- Each interval of `r` inside the one of `d` at its position, and as many (PROBLEMS.md R1). -/
def sub (r d : List Assurance.Interval) : Bool :=
  r.length == d.length && (r.zip d).all (fun p => p.1.sub p.2)

inductive Reason | domain | accuracy | site
  deriving DecidableEq

inductive Decision | fits | unknown (r : Reason) | unfit (r : Reason)
  deriving DecidableEq

/-- `fits` when all three hold, else the first failing in the order domain, accuracy, site. -/
def decideF (a b s : Bool) : Decision :=
  if !a then .unknown .domain else if !b then .unfit .accuracy else if !s then .unfit .site
  else .fits

/-- `decideF` with `accuracy` in place of `domain` in one arm. -/
def decideF' (a b s : Bool) : Decision :=
  if !a then .unknown .accuracy else if !b then .unfit .accuracy else if !s then .unfit .site
  else .fits

inductive Acc | exact | within (t : Nat)
  deriving DecidableEq

def bound : Acc → Nat
  | .exact => 0
  | .within t => t

def bound' : Acc → Nat
  | .exact => 1
  | .within t => t

def Acc.le (a b : Acc) : Bool := decide (bound a ≤ bound b)
def Acc.le' (a b : Acc) : Bool := decide (bound' a ≤ bound' b)

def accs : List Acc := [.exact, .within 0, .within 1, .within 2]

/-- The lexicographic order of keys, a proper prefix first. -/
def lex : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then lex as bs else false

def least (ks : List (List Nat)) : Option (List Nat) :=
  match ks with
  | [] => none
  | a :: l => some (l.foldl (fun x y => if lex x y then x else y) a)

def least' (ks : List (List Nat)) : Option (List Nat) :=
  match ks with
  | [] => none
  | a :: l => some (l.foldl (fun x y => if lex x y then y else x) a)

inductive Site | a | b
  deriving DecidableEq

def encode (s : Site) (k : List Nat) : List Nat :=
  (match s with | .a => 0 | .b => 1) :: k

def insertStr (s : String) : List String → List String
  | [] => [s]
  | t :: ts => if decide (s < t) then s :: t :: ts else t :: insertStr s ts

def sortStr (ls : List String) : List String := ls.foldr insertStr []

def insertKey (k : List Nat) : List (List Nat) → List (List Nat)
  | [] => [k]
  | j :: js => if lex k j then k :: j :: js else j :: insertKey k js

/-- Each key that occurs more than once, with the sorted labels of all its offers; the keys
sorted by `lex`. -/
def collisions (os : List (List Nat × String)) : List (List Nat × List String) :=
  let keys := ((os.map (·.1)).eraseDups).foldr insertKey []
  keys.filterMap fun k =>
    let ls := (os.filter (·.1 == k)).map (·.2)
    if ls.length > 1 then some (k, sortStr ls) else none

end Cal

open Evident.Verification Evidentc Evidentc.Realization Evidentc.Realization.Examples

#cal R1_equal_n1_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n1_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n1_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n1_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n1_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n1_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n1_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n1_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n1_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n1_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n1_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n1_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n1_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n1_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n1_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n1_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n1_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n1_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n1_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n1_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n1_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n1_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_disjoint_n1_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n1_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n1_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n1_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n1_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n1_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n1_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n1_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n1_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n1_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n1_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_equal_n2_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n2_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n2_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n2_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n2_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n2_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n2_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n2_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n2_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n2_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n2_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n2_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n2_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n2_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n2_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n2_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n2_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n2_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n2_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n2_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n2_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n2_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_disjoint_n2_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n2_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n2_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n2_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n2_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n2_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n2_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n2_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n2_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n2_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n2_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_equal_n4_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n4_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n4_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n4_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n4_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n4_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n4_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n4_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n4_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n4_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n4_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n4_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n4_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n4_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n4_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n4_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n4_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n4_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n4_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n4_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n4_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n4_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_disjoint_n4_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n4_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n4_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n4_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n4_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n4_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n4_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n4_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n4_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n4_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n4_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_equal_n8_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n8_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n8_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n8_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n8_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n8_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n8_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n8_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n8_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n8_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_equal_n8_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n8_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n8_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n8_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n8_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n8_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n8_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n8_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n8_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n8_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n8_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_nested_n8_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩] = true :=
  by decide

#cal R1_disjoint_n8_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n8_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n8_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n8_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n8_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n8_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n8_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n8_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n8_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n8_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R1_disjoint_n8_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Cal.sub ([⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨10, 65535⟩, ⟨613566756, 4294967295⟩] : List Assurance.Interval) [⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨9, 65536⟩, ⟨0, 613566756⟩, ⟨0, 4294967295⟩, ⟨0, 4294967295⟩] = false :=
  by decide

#cal R2_sub_c1_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c1_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c1_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c1_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c1_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c1_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c1_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c1_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c1_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c1_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c1_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_same_c1_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c1_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c1_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c1_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c1_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c1_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c1_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c1_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c1_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c1_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c1_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_sub_c2_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c2_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c2_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c2_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c2_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c2_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c2_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c2_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c2_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c2_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c2_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_same_c2_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c2_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c2_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c2_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c2_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c2_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c2_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c2_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c2_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c2_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c2_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_sub_c4_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩), ("z", ⟨10, 65535⟩), ("w", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c4_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩), ("z", ⟨10, 65535⟩), ("w", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c4_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩), ("z", ⟨10, 65535⟩), ("w", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c4_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩), ("z", ⟨10, 65535⟩), ("w", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c4_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩), ("z", ⟨10, 65535⟩), ("w", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c4_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩), ("z", ⟨10, 65535⟩), ("w", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c4_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩), ("z", ⟨10, 65535⟩), ("w", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c4_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩), ("z", ⟨10, 65535⟩), ("w", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c4_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩), ("z", ⟨10, 65535⟩), ("w", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c4_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩), ("z", ⟨10, 65535⟩), ("w", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_sub_c4_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.sub (⟨[("x", ⟨10, 65535⟩), ("y", ⟨10, 65535⟩), ("z", ⟨10, 65535⟩), ("w", ⟨10, 65535⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ = true :=
  by decide

#cal R2_same_c4_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c4_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c4_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c4_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c4_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c4_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c4_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c4_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c4_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c4_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R2_same_c4_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.Domain.same (⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 4294967295⟩)]⟩ : Assurance.Domain) ⟨[("x", ⟨0, 4294967295⟩), ("y", ⟨0, 4294967295⟩), ("z", ⟨0, 4294967295⟩), ("w", ⟨0, 613566756⟩)]⟩ = false :=
  by decide

#cal R3_fits_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s) :=
  by decide

#cal R3_fits_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : ∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s) :=
  by decide

#cal R3_fits_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : ∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s) :=
  by decide

#cal R3_fits_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : ∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s) :=
  by decide

#cal R3_fits_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : ∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s) :=
  by decide

#cal R3_fits_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : ∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s) :=
  by decide

#cal R3_fits_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : ∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s) :=
  by decide

#cal R3_fits_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : ∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s) :=
  by decide

#cal R3_fits_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : ∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s) :=
  by decide

#cal R3_fits_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : ∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s) :=
  by decide

#cal R3_fits_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ∀ a b s : Bool, (Cal.decideF a b s == .fits) = (a && b && s) :=
  by decide

#cal R3_neg_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s :=
  by decide

#cal R3_neg_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : ¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s :=
  by decide

#cal R3_neg_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : ¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s :=
  by decide

#cal R3_neg_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : ¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s :=
  by decide

#cal R3_neg_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : ¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s :=
  by decide

#cal R3_neg_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : ¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s :=
  by decide

#cal R3_neg_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : ¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s :=
  by decide

#cal R3_neg_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : ¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s :=
  by decide

#cal R3_neg_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : ¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s :=
  by decide

#cal R3_neg_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : ¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s :=
  by decide

#cal R3_neg_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ¬ ∀ a b s : Bool, Cal.decideF' a b s = Cal.decideF a b s :=
  by decide

#cal R4_le_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_le_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_le_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_le_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_le_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_le_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_le_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_le_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_le_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_le_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_le_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_neg_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_neg_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : ¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_neg_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : ¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_neg_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : ¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_neg_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : ¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_neg_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : ¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_neg_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : ¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_neg_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : ¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_neg_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : ¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_neg_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : ¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide

#cal R4_neg_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ¬ ∀ a ∈ Cal.accs, ∀ b ∈ Cal.accs, Cal.Acc.le' a b = decide (Cal.bound a ≤ Cal.bound b) :=
  by decide
