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

#cal S1_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  by intro cs a b; simp only [Assurance.failing, List.filter_append]

#cal S1_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : ∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  by intro cs a b; simp only [Assurance.failing, List.filter_append]

#cal S1_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : ∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  by intro cs a b; simp only [Assurance.failing, List.filter_append]

#cal S1_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : ∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  by intro cs a b; simp only [Assurance.failing, List.filter_append]

#cal S1_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : ∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  by intro cs a b; simp only [Assurance.failing, List.filter_append]

#cal S1_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : ∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  by intro cs a b; simp only [Assurance.failing, List.filter_append]

#cal S1_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : ∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  by intro cs a b; simp only [Assurance.failing, List.filter_append]

#cal S1_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : ∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  by intro cs a b; simp only [Assurance.failing, List.filter_append]

#cal S1_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : ∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  by intro cs a b; simp only [Assurance.failing, List.filter_append]

#cal S1_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : ∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  by intro cs a b; simp only [Assurance.failing, List.filter_append]

#cal S1_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ∀ (cs : List Assurance.Claim) (a b : Assurance.Profile), Assurance.failing cs (a ++ b) = Assurance.failing cs a ++ Assurance.failing cs b :=
  by intro cs a b; simp only [Assurance.failing, List.filter_append]

#cal S2_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f) :=
  by intro f g a b; simp only [List.map_map, List.map_append]

#cal S2_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : ∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f) :=
  by intro f g a b; simp only [List.map_map, List.map_append]

#cal S2_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : ∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f) :=
  by intro f g a b; simp only [List.map_map, List.map_append]

#cal S2_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : ∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f) :=
  by intro f g a b; simp only [List.map_map, List.map_append]

#cal S2_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : ∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f) :=
  by intro f g a b; simp only [List.map_map, List.map_append]

#cal S2_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : ∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f) :=
  by intro f g a b; simp only [List.map_map, List.map_append]

#cal S2_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : ∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f) :=
  by intro f g a b; simp only [List.map_map, List.map_append]

#cal S2_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : ∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f) :=
  by intro f g a b; simp only [List.map_map, List.map_append]

#cal S2_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : ∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f) :=
  by intro f g a b; simp only [List.map_map, List.map_append]

#cal S2_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : ∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f) :=
  by intro f g a b; simp only [List.map_map, List.map_append]

#cal S2_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : ∀ (f g : Assurance.Requirement → Assurance.Requirement) (a b : Assurance.Profile), ((a ++ b).map f).map g = a.map (g ∘ f) ++ b.map (g ∘ f) :=
  by intro f g a b; simp only [List.map_map, List.map_append]

#cal S3_n3_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n3_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n3_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n3_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n3_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n3_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n3_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n3_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n3_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n3_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n3_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n12_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-4" .rust splitRust 0 65535,
    provenAbout "further-cal-5" .rust splitRust 0 65535,
    provenAbout "further-cal-6" .rust splitRust 0 65535,
    provenAbout "further-cal-7" .rust splitRust 0 65535,
    provenAbout "further-cal-8" .rust splitRust 0 65535,
    provenAbout "further-cal-9" .rust splitRust 0 65535,
    provenAbout "further-cal-10" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-4", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-5", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-6", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-7", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-8", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-9", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-10", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n12_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-4" .rust splitRust 0 65535,
    provenAbout "further-cal-5" .rust splitRust 0 65535,
    provenAbout "further-cal-6" .rust splitRust 0 65535,
    provenAbout "further-cal-7" .rust splitRust 0 65535,
    provenAbout "further-cal-8" .rust splitRust 0 65535,
    provenAbout "further-cal-9" .rust splitRust 0 65535,
    provenAbout "further-cal-10" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-4", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-5", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-6", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-7", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-8", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-9", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-10", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n12_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-4" .rust splitRust 0 65535,
    provenAbout "further-cal-5" .rust splitRust 0 65535,
    provenAbout "further-cal-6" .rust splitRust 0 65535,
    provenAbout "further-cal-7" .rust splitRust 0 65535,
    provenAbout "further-cal-8" .rust splitRust 0 65535,
    provenAbout "further-cal-9" .rust splitRust 0 65535,
    provenAbout "further-cal-10" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-4", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-5", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-6", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-7", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-8", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-9", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-10", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n12_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-4" .rust splitRust 0 65535,
    provenAbout "further-cal-5" .rust splitRust 0 65535,
    provenAbout "further-cal-6" .rust splitRust 0 65535,
    provenAbout "further-cal-7" .rust splitRust 0 65535,
    provenAbout "further-cal-8" .rust splitRust 0 65535,
    provenAbout "further-cal-9" .rust splitRust 0 65535,
    provenAbout "further-cal-10" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-4", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-5", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-6", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-7", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-8", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-9", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-10", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n12_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-4" .rust splitRust 0 65535,
    provenAbout "further-cal-5" .rust splitRust 0 65535,
    provenAbout "further-cal-6" .rust splitRust 0 65535,
    provenAbout "further-cal-7" .rust splitRust 0 65535,
    provenAbout "further-cal-8" .rust splitRust 0 65535,
    provenAbout "further-cal-9" .rust splitRust 0 65535,
    provenAbout "further-cal-10" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-4", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-5", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-6", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-7", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-8", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-9", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-10", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n12_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-4" .rust splitRust 0 65535,
    provenAbout "further-cal-5" .rust splitRust 0 65535,
    provenAbout "further-cal-6" .rust splitRust 0 65535,
    provenAbout "further-cal-7" .rust splitRust 0 65535,
    provenAbout "further-cal-8" .rust splitRust 0 65535,
    provenAbout "further-cal-9" .rust splitRust 0 65535,
    provenAbout "further-cal-10" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-4", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-5", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-6", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-7", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-8", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-9", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-10", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n12_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-4" .rust splitRust 0 65535,
    provenAbout "further-cal-5" .rust splitRust 0 65535,
    provenAbout "further-cal-6" .rust splitRust 0 65535,
    provenAbout "further-cal-7" .rust splitRust 0 65535,
    provenAbout "further-cal-8" .rust splitRust 0 65535,
    provenAbout "further-cal-9" .rust splitRust 0 65535,
    provenAbout "further-cal-10" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-4", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-5", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-6", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-7", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-8", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-9", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-10", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n12_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-4" .rust splitRust 0 65535,
    provenAbout "further-cal-5" .rust splitRust 0 65535,
    provenAbout "further-cal-6" .rust splitRust 0 65535,
    provenAbout "further-cal-7" .rust splitRust 0 65535,
    provenAbout "further-cal-8" .rust splitRust 0 65535,
    provenAbout "further-cal-9" .rust splitRust 0 65535,
    provenAbout "further-cal-10" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-4", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-5", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-6", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-7", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-8", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-9", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-10", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n12_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-4" .rust splitRust 0 65535,
    provenAbout "further-cal-5" .rust splitRust 0 65535,
    provenAbout "further-cal-6" .rust splitRust 0 65535,
    provenAbout "further-cal-7" .rust splitRust 0 65535,
    provenAbout "further-cal-8" .rust splitRust 0 65535,
    provenAbout "further-cal-9" .rust splitRust 0 65535,
    provenAbout "further-cal-10" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-4", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-5", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-6", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-7", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-8", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-9", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-10", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n12_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-4" .rust splitRust 0 65535,
    provenAbout "further-cal-5" .rust splitRust 0 65535,
    provenAbout "further-cal-6" .rust splitRust 0 65535,
    provenAbout "further-cal-7" .rust splitRust 0 65535,
    provenAbout "further-cal-8" .rust splitRust 0 65535,
    provenAbout "further-cal-9" .rust splitRust 0 65535,
    provenAbout "further-cal-10" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-4", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-5", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-6", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-7", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-8", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-9", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-10", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S3_n12_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : Assurance.check (([provenAbout "code-link-cal" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-4" .rust splitRust 0 65535,
    provenAbout "further-cal-5" .rust splitRust 0 65535,
    provenAbout "further-cal-6" .rust splitRust 0 65535,
    provenAbout "further-cal-7" .rust splitRust 0 65535,
    provenAbout "further-cal-8" .rust splitRust 0 65535,
    provenAbout "further-cal-9" .rust splitRust 0 65535,
    provenAbout "further-cal-10" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal" .rust splitRust 613566756 4294967295]) : List Assurance.Claim)
    [{ claim := "code-link-cal", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-4", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-5", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-6", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-7", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-8", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-9", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-10", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }] = .met :=
  by simp only [Assurance.check, Assurance.failing, List.filter_cons, List.filter_nil]; decide

#cal S4_k3_hb in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : (([[{ claim := "code-link-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }]]) : List Assurance.Profile).all
    (fun p => Assurance.check ([provenAbout "code-link-cal-1" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "code-link-cal-2" .rust splitRust 0 65535,
    provenAbout "entry-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "code-link-cal-3" .rust splitRust 0 65535,
    provenAbout "entry-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal-1" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal-1" .rust splitRust 613566756 4294967295]) p == .met) = true :=
  by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide

#cal S4_k3_r512 in set_option maxRecDepth 512 in set_option maxHeartbeats 0 in
example : (([[{ claim := "code-link-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }]]) : List Assurance.Profile).all
    (fun p => Assurance.check ([provenAbout "code-link-cal-1" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "code-link-cal-2" .rust splitRust 0 65535,
    provenAbout "entry-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "code-link-cal-3" .rust splitRust 0 65535,
    provenAbout "entry-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal-1" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal-1" .rust splitRust 613566756 4294967295]) p == .met) = true :=
  by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide

#cal S4_k3_r1024 in set_option maxRecDepth 1024 in set_option maxHeartbeats 0 in
example : (([[{ claim := "code-link-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }]]) : List Assurance.Profile).all
    (fun p => Assurance.check ([provenAbout "code-link-cal-1" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "code-link-cal-2" .rust splitRust 0 65535,
    provenAbout "entry-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "code-link-cal-3" .rust splitRust 0 65535,
    provenAbout "entry-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal-1" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal-1" .rust splitRust 613566756 4294967295]) p == .met) = true :=
  by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide

#cal S4_k3_r2048 in set_option maxRecDepth 2048 in set_option maxHeartbeats 0 in
example : (([[{ claim := "code-link-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }]]) : List Assurance.Profile).all
    (fun p => Assurance.check ([provenAbout "code-link-cal-1" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "code-link-cal-2" .rust splitRust 0 65535,
    provenAbout "entry-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "code-link-cal-3" .rust splitRust 0 65535,
    provenAbout "entry-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal-1" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal-1" .rust splitRust 613566756 4294967295]) p == .met) = true :=
  by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide

#cal S4_k3_r4096 in set_option maxRecDepth 4096 in set_option maxHeartbeats 0 in
example : (([[{ claim := "code-link-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }]]) : List Assurance.Profile).all
    (fun p => Assurance.check ([provenAbout "code-link-cal-1" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "code-link-cal-2" .rust splitRust 0 65535,
    provenAbout "entry-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "code-link-cal-3" .rust splitRust 0 65535,
    provenAbout "entry-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal-1" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal-1" .rust splitRust 613566756 4294967295]) p == .met) = true :=
  by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide

#cal S4_k3_r8192 in set_option maxRecDepth 8192 in set_option maxHeartbeats 0 in
example : (([[{ claim := "code-link-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }]]) : List Assurance.Profile).all
    (fun p => Assurance.check ([provenAbout "code-link-cal-1" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "code-link-cal-2" .rust splitRust 0 65535,
    provenAbout "entry-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "code-link-cal-3" .rust splitRust 0 65535,
    provenAbout "entry-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal-1" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal-1" .rust splitRust 613566756 4294967295]) p == .met) = true :=
  by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide

#cal S4_k3_r16384 in set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
example : (([[{ claim := "code-link-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }]]) : List Assurance.Profile).all
    (fun p => Assurance.check ([provenAbout "code-link-cal-1" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "code-link-cal-2" .rust splitRust 0 65535,
    provenAbout "entry-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "code-link-cal-3" .rust splitRust 0 65535,
    provenAbout "entry-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal-1" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal-1" .rust splitRust 613566756 4294967295]) p == .met) = true :=
  by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide

#cal S4_k3_r32768 in set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
example : (([[{ claim := "code-link-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }]]) : List Assurance.Profile).all
    (fun p => Assurance.check ([provenAbout "code-link-cal-1" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "code-link-cal-2" .rust splitRust 0 65535,
    provenAbout "entry-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "code-link-cal-3" .rust splitRust 0 65535,
    provenAbout "entry-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal-1" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal-1" .rust splitRust 613566756 4294967295]) p == .met) = true :=
  by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide

#cal S4_k3_r65536 in set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in
example : (([[{ claim := "code-link-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }]]) : List Assurance.Profile).all
    (fun p => Assurance.check ([provenAbout "code-link-cal-1" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "code-link-cal-2" .rust splitRust 0 65535,
    provenAbout "entry-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "code-link-cal-3" .rust splitRust 0 65535,
    provenAbout "entry-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal-1" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal-1" .rust splitRust 613566756 4294967295]) p == .met) = true :=
  by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide

#cal S4_k3_r131072 in set_option maxRecDepth 131072 in set_option maxHeartbeats 0 in
example : (([[{ claim := "code-link-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }]]) : List Assurance.Profile).all
    (fun p => Assurance.check ([provenAbout "code-link-cal-1" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "code-link-cal-2" .rust splitRust 0 65535,
    provenAbout "entry-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "code-link-cal-3" .rust splitRust 0 65535,
    provenAbout "entry-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal-1" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal-1" .rust splitRust 613566756 4294967295]) p == .met) = true :=
  by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide

#cal S4_k3_r262144 in set_option maxRecDepth 262144 in set_option maxHeartbeats 0 in
example : (([[{ claim := "code-link-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-1", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-2", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }],
    [{ claim := "code-link-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "entry-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) },
    { claim := "further-cal-3", required := .proven, subject := some (subject .rust splitRust), domain := some (inputs 0 65535) }]]) : List Assurance.Profile).all
    (fun p => Assurance.check ([provenAbout "code-link-cal-1" .rust splitRust 0 65535,
    provenAbout "entry-cal-1" .rust splitRust 0 65535,
    provenAbout "further-cal-1" .rust splitRust 0 65535,
    provenAbout "code-link-cal-2" .rust splitRust 0 65535,
    provenAbout "entry-cal-2" .rust splitRust 0 65535,
    provenAbout "further-cal-2" .rust splitRust 0 65535,
    provenAbout "code-link-cal-3" .rust splitRust 0 65535,
    provenAbout "entry-cal-3" .rust splitRust 0 65535,
    provenAbout "further-cal-3" .rust splitRust 0 65535,
    provenAbout "other-cal" .rust splitRust 0 65535,
    provenAbout "code-link-cal-1" .wgsl splitRust 0 65535,
    provenAbout "code-link-cal-1" .rust splitRust 613566756 4294967295]) p == .met) = true :=
  by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide
