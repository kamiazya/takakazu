/-!
# Laws of the failure aggregations, and schedule independence under them

An aggregation folds a summary of every element with a binary operation from an identity. The
laws are stated with the classes of Lean core (`Std.Associative`, `Std.LawfulIdentity`,
`Std.Commutative`, `Std.IdempotentOp`). The summary of a group (`summary`, its fold from the
identity) and the two lemmas the grouping theorem needs (`op_foldl`, `op_summary`) are proven
here; this module imports nothing.

Generic theorems, each under the laws it actually uses:

* `foldl_perm` (associative, commutative): the fold over any permutation is the same. This is
  what a schedule that completes the elements in any order needs.
* `foldl_groups` (associative, with an identity): the fold of the summaries of groups is the
  fold of the concatenated groups (from `op_summary`).
  This is what a reduction by groups (workgroups, then the dispatch) needs.
* `schedule_independent`: with the three laws, every grouping of every permutation of the
  elements gives the sequential fold.
* `foldl_append_dup` (associative, commutative, idempotent): processing elements again that
  were already processed does not change the fold. Without idempotence it may (the saturating
  count, `satAdd_not_idempotent`), so duplicate processing is not a legal reassociation.

Operations, with the laws proven or refuted:

| operation | carrier | identity | assoc | comm | idempotent |
|---|---|---|---|---|---|
| `orOp` (any error) | `Bool` | `false` | yes | yes | yes |
| `unionOp` (union of identities) | `BitVec w` | `0` | yes | yes | yes |
| `satAdd cap` (saturating count) | `Fin (cap + 1)` | `0` | yes | yes | no for `cap ≥ 2` |
| `minOpt` (minimum failing index) | `Option Nat` | `none` | yes | yes | yes |
| `firstOp` (first by completion) | `Option X` | `none` | yes | no | yes |
-/

namespace Evidentc.Outcomes.Batch

section Generic

variable {A : Type} (op : A → A → A)

/-- The summary of a group: its fold from `e`. -/
def summary (e : A) (b : List A) : A := b.foldl op e

/-- With associativity, `op s` moves into the start of a fold. -/
theorem op_foldl [Std.Associative op] (s t : A) (xs : List A) :
    op s (xs.foldl op t) = xs.foldl op (op s t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, ih, Std.Associative.assoc (op := op)]

/-- With associativity and a right identity `e`, a state combined with the summary of a group
is the fold of the group from that state. -/
theorem op_summary (e : A) [Std.Associative op] [Std.LawfulRightIdentity op e] (s : A)
    (b : List A) : op s (summary op e b) = b.foldl op s := by
  rw [summary, op_foldl op, Std.LawfulRightIdentity.right_id (op := op) s]

/-- With associativity and commutativity, the fold over a permutation is the same. -/
theorem foldl_perm [Std.Associative op] [Std.Commutative op] {l l' : List A} (h : l.Perm l')
    (s : A) : l.foldl op s = l'.foldl op s :=
  h.foldl_eq' (fun x _ y _ z => by
    rw [Std.Associative.assoc (op := op), Std.Commutative.comm (op := op) x y,
      ← Std.Associative.assoc (op := op)]) s

/-- With associativity and an identity, the fold of the summaries of groups is the fold of the
concatenated groups (from `op_summary`). -/
theorem foldl_groups (e : A) [Std.Associative op] [Std.LawfulIdentity op e]
    (gs : List (List A)) (s : A) :
    (gs.map (summary op e)).foldl op s = gs.flatten.foldl op s := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.flatten_cons, List.foldl_append,
      op_summary op e]

/-- Schedule independence: for every grouping `gs` of every permutation of the sequence `seq`,
the fold of the group summaries is the sequential fold. -/
theorem schedule_independent {X : Type} (e : A) [Std.Associative op] [Std.Commutative op]
    [Std.LawfulIdentity op e] (m : X → A) (seq : List X) (gs : List (List X))
    (h : gs.flatten.Perm seq) :
    (gs.map fun g => summary op e (g.map m)).foldl op e = (seq.map m).foldl op e := by
  have hg := foldl_groups op e (gs.map (·.map m)) e
  rw [List.map_map] at hg
  have hc : (fun g : List X => summary op e (g.map m)) =
      (summary op e ∘ fun g : List X => g.map m) := rfl
  rw [hc, hg, ← List.map_flatten]
  exact foldl_perm op (h.map m) e

/-- With associativity, commutativity and idempotence, elements processed again do not change
the fold. -/
theorem foldl_append_dup [DecidableEq A] [Std.Associative op] [Std.Commutative op]
    [Std.IdempotentOp op] (l d : List A) (hd : ∀ x, x ∈ d → x ∈ l) (s : A) :
    (l ++ d).foldl op s = l.foldl op s := by
  induction d generalizing l with
  | nil => simp
  | cons y d ih =>
    have hy : y ∈ l := hd y (List.mem_cons_self ..)
    rw [show l ++ y :: d = (l ++ [y]) ++ d by simp,
      ih (l ++ [y]) fun x hx => List.mem_append_left _ (hd x (List.mem_cons_of_mem _ hx))]
    have p1 : (l ++ [y]).Perm (y :: y :: l.erase y) :=
      (List.perm_append_singleton y l).trans ((List.perm_cons_erase hy).cons y)
    rw [foldl_perm op p1, foldl_perm op (List.perm_cons_erase hy) s]
    simp only [List.foldl_cons, Std.Associative.assoc (op := op),
      Std.IdempotentOp.idempotent (op := op)]

end Generic

/-! ## Any error -/

/-- Any error: Boolean or. -/
def orOp (a b : Bool) : Bool := a || b

instance orOp_assoc : Std.Associative orOp := ⟨Bool.or_assoc⟩
instance orOp_comm : Std.Commutative orOp := ⟨Bool.or_comm⟩
instance orOp_idempotent : Std.IdempotentOp orOp := ⟨Bool.or_self⟩
instance orOp_identity : Std.LawfulIdentity orOp false where
  left_id := Bool.false_or
  right_id := Bool.or_false

/-! ## Union of failure identities -/

/-- Union of identity sets as bit sets. -/
def unionOp {w : Nat} (a b : BitVec w) : BitVec w := a ||| b

instance unionOp_assoc {w : Nat} : Std.Associative (unionOp (w := w)) := ⟨BitVec.or_assoc⟩
instance unionOp_comm {w : Nat} : Std.Commutative (unionOp (w := w)) := ⟨BitVec.or_comm⟩
instance unionOp_idempotent {w : Nat} : Std.IdempotentOp (unionOp (w := w)) :=
  ⟨fun _ => BitVec.or_self⟩
instance unionOp_identity {w : Nat} : Std.LawfulIdentity (unionOp (w := w)) 0#w where
  left_id _ := BitVec.zero_or
  right_id _ := BitVec.or_zero

/-! ## Saturating count -/

/-- Addition saturating at `cap`, on `0..cap`. The value `cap` means "at least `cap`". -/
def satAdd (cap : Nat) (a b : Fin (cap + 1)) : Fin (cap + 1) :=
  ⟨min (a.val + b.val) cap, by omega⟩

instance satAdd_assoc (cap : Nat) : Std.Associative (satAdd cap) :=
  ⟨fun a b c => by apply Fin.ext; simp only [satAdd]; omega⟩
instance satAdd_comm (cap : Nat) : Std.Commutative (satAdd cap) :=
  ⟨fun a b => by apply Fin.ext; simp only [satAdd]; omega⟩
instance satAdd_identity (cap : Nat) : Std.LawfulIdentity (satAdd cap) 0 where
  left_id a := by apply Fin.ext; simp only [satAdd, Fin.val_zero]; omega
  right_id a := by apply Fin.ext; simp only [satAdd, Fin.val_zero]; omega

/-- The saturating count is not idempotent once it can count two: one failure processed twice
counts two. -/
theorem satAdd_not_idempotent (cap : Nat) (h : 2 ≤ cap) : ¬ Std.IdempotentOp (satAdd cap) := by
  intro hi
  have := congrArg Fin.val (hi.idempotent ⟨1, by omega⟩)
  simp only [satAdd] at this
  omega

/-! ## Minimum failing index -/

/-- Minimum of optional indices; `none` (no failure) is the identity, outside the indices. -/
def minOpt : Option Nat → Option Nat → Option Nat
  | none, b => b
  | some a, none => some a
  | some a, some b => some (min a b)

instance minOpt_assoc : Std.Associative minOpt :=
  ⟨fun a b c => by cases a <;> cases b <;> cases c <;> simp [minOpt, Nat.min_assoc]⟩
instance minOpt_comm : Std.Commutative minOpt :=
  ⟨fun a b => by cases a <;> cases b <;> simp [minOpt, Nat.min_comm]⟩
instance minOpt_idempotent : Std.IdempotentOp minOpt := ⟨fun a => by cases a <;> simp [minOpt]⟩
instance minOpt_identity : Std.LawfulIdentity minOpt none where
  left_id a := by cases a <;> rfl
  right_id a := by cases a <;> rfl

/-! ## First by completion order -/

/-- The first of two optional failures, in the order they are combined. -/
def firstOp {X : Type} : Option X → Option X → Option X
  | some a, _ => some a
  | none, b => b

instance firstOp_assoc {X : Type} : Std.Associative (firstOp (X := X)) :=
  ⟨fun a b c => by cases a <;> cases b <;> rfl⟩
instance firstOp_idempotent {X : Type} : Std.IdempotentOp (firstOp (X := X)) :=
  ⟨fun a => by cases a <;> rfl⟩
instance firstOp_identity {X : Type} : Std.LawfulIdentity (firstOp (X := X)) none where
  left_id _ := rfl
  right_id a := by cases a <;> rfl

/-- First by completion order is not commutative: which failure is reported depends on which
completes first. -/
theorem firstOp_not_comm : ¬ Std.Commutative (firstOp (X := Nat)) := by
  intro h
  have := h.comm (some 0) (some 1)
  simp [firstOp] at this

end Evidentc.Outcomes.Batch
