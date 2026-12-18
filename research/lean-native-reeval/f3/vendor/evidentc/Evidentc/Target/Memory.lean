import Evidentc.StringEq

/-!
# Reading and writing one word of a fixed-size array, and what happens out of range

The indexed programs of the IR (`Evidentc.Ir.IndexedProgram`) and the functions that the
target ASTs lower them to (`Evidentc.Rust.IndexedFnDef`, `Evidentc.Wgsl.IndexedFnDef`) read
and write single words of one array of `u32` words through an index computed at run time.
This module holds what the three semantics share, so that the lowering proofs compare the
same functions:

* `Oob` is a behavior for an access whose index is out of range, that is, not below the
  length of the array: what a read returns and what a write leaves in the array, or `none`
  when the access stops the program. The behaviors are a parameter, because the targets do
  not agree on them. In Rust, indexing an array out of range panics (`Oob.trap`). In WGSL,
  an out-of-range index into an array behind a pointer forms an invalid memory reference,
  and an access through it is an out-of-bounds access, a dynamic error, whose outcomes
  include, but are not limited to, a trap, a load that returns the zero value or a value
  from any location of the originating variable, and a store to any location of the
  originating variable or none at all (WGSL Candidate Recommendation Draft,
  28 November 2026, § 8.5.3 Array Access Expression and § 6.5.7 Out-of-Bounds Access). An
  `Oob` that depends on the array, the index and the stored value models the outcomes
  listed there, one access at a time; it does not model every outcome the specification
  allows.
* `Oob.load o a k` and `Oob.store o a k v` are a read and a write of word `k` of `a`: in
  range they are the word and the array with that word replaced, whatever `o` is
  (`Oob.load_of_lt`, `Oob.store_of_lt`); out of range they are what `o` says.

A program whose every access is in range therefore has the same result under every `Oob`;
`Evidentc.Ir.IndexedProgram.runWith_eq_run` proves this for every checked indexed program.

`OobOf α` is the same for arrays of values of any type `α`, for the arrays of `f32` values of
`Evidentc.Ir.F32IndexedProgram`, whose values are those of a binary32 interface
(`Evidentc.Binary32Ops`): `OobOf.load`, `OobOf.store` and their theorems are those of `Oob`.
For `α = BitVec 32` the two have the same functions; `Oob` is kept for the `u32` programs.

This module depends on Lean core only.
-/

namespace Evidentc

/-- What an access out of range does: `read a k` is the value a read of word `k` of `a`
returns, and `write a k v` the array that a write of `v` to word `k` leaves; `none` stops the
program. Only consulted when `k` is not below the length of `a`. -/
structure Oob where
  read : List (BitVec 32) → Nat → Option (BitVec 32)
  write : List (BitVec 32) → Nat → BitVec 32 → Option (List (BitVec 32))

/-- Every access out of range stops the program: Rust's panic, and WGSL's trap. -/
def Oob.trap : Oob := ⟨fun _ _ => none, fun _ _ _ => none⟩

/-- A read out of range returns `0` and a write out of range is not executed: one of the
outcomes that WGSL allows (§ 6.5.7). -/
def Oob.zeroSkip : Oob := ⟨fun _ _ => some 0, fun a _ _ => some a⟩

/-- Word `k` of `a`, or what `o` says when `k` is out of range. -/
def Oob.load (o : Oob) (a : List (BitVec 32)) (k : BitVec 32) : Option (BitVec 32) :=
  if k.toNat < a.length then a[k.toNat]? else o.read a k.toNat

/-- `a` with word `k` replaced by `v`, or what `o` says when `k` is out of range. -/
def Oob.store (o : Oob) (a : List (BitVec 32)) (k v : BitVec 32) : Option (List (BitVec 32)) :=
  if k.toNat < a.length then some (a.set k.toNat v) else o.write a k.toNat v

/-- In range, a read does not depend on the behavior out of range. -/
theorem Oob.load_of_lt (o o' : Oob) {a : List (BitVec 32)} {k : BitVec 32}
    (h : k.toNat < a.length) : o.load a k = o'.load a k := by
  simp only [Oob.load, if_pos h]

/-- In range, a write does not depend on the behavior out of range. -/
theorem Oob.store_of_lt (o o' : Oob) {a : List (BitVec 32)} {k v : BitVec 32}
    (h : k.toNat < a.length) : o.store a k v = o'.store a k v := by
  simp only [Oob.store, if_pos h]

/-- In range, a read returns the word. -/
theorem Oob.load_eq (o : Oob) {a : List (BitVec 32)} {k : BitVec 32} (h : k.toNat < a.length) :
    o.load a k = some a[k.toNat] := by
  simp only [Oob.load, if_pos h, List.getElem?_eq_getElem h]

/-- In range, a write replaces the word. -/
theorem Oob.store_eq (o : Oob) {a : List (BitVec 32)} {k v : BitVec 32}
    (h : k.toNat < a.length) : o.store a k v = some (a.set k.toNat v) := by
  simp only [Oob.store, if_pos h]

/-- What an access out of range does, for an array of values of type `α`: as `Oob`. -/
structure OobOf (α : Type) where
  read : List α → Nat → Option α
  write : List α → Nat → α → Option (List α)

/-- Every access out of range stops the program. -/
def OobOf.trap {α : Type} : OobOf α := ⟨fun _ _ => none, fun _ _ _ => none⟩

/-- Element `k` of `a`, or what `o` says when `k` is out of range. -/
def OobOf.load {α : Type} (o : OobOf α) (a : List α) (k : BitVec 32) : Option α :=
  if k.toNat < a.length then a[k.toNat]? else o.read a k.toNat

/-- `a` with element `k` replaced by `v`, or what `o` says when `k` is out of range. -/
def OobOf.store {α : Type} (o : OobOf α) (a : List α) (k : BitVec 32) (v : α) : Option (List α) :=
  if k.toNat < a.length then some (a.set k.toNat v) else o.write a k.toNat v

theorem OobOf.load_of_lt {α : Type} (o o' : OobOf α) {a : List α} {k : BitVec 32}
    (h : k.toNat < a.length) : o.load a k = o'.load a k := by
  simp only [OobOf.load, if_pos h]

theorem OobOf.store_of_lt {α : Type} (o o' : OobOf α) {a : List α} {k : BitVec 32} {v : α}
    (h : k.toNat < a.length) : o.store a k v = o'.store a k v := by
  simp only [OobOf.store, if_pos h]

theorem OobOf.load_eq {α : Type} (o : OobOf α) {a : List α} {k : BitVec 32} (h : k.toNat < a.length) :
    o.load a k = some a[k.toNat] := by
  simp only [OobOf.load, if_pos h, List.getElem?_eq_getElem h]

theorem OobOf.store_eq {α : Type} (o : OobOf α) {a : List α} {k : BitVec 32} {v : α}
    (h : k.toNat < a.length) : o.store a k v = some (a.set k.toNat v) := by
  simp only [OobOf.store, if_pos h]

#guard Oob.trap.load [1, 2] 1 = some 2
#guard Oob.trap.load [1, 2] 2 = none
#guard Oob.zeroSkip.load [1, 2] 2 = some 0
#guard Oob.trap.store [1, 2] 0 7 = some [7, 2]
#guard Oob.trap.store [1, 2] 2 7 = none
#guard Oob.zeroSkip.store [1, 2] 2 7 = some [1, 2]
#guard (OobOf.trap : OobOf Nat).load [1, 2] 2 = none
#guard (OobOf.trap : OobOf Nat).store [1, 2] 1 7 = some [1, 7]

end Evidentc
