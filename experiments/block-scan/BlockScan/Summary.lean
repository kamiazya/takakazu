import BlockScan.Reference

/-!
# The summary of a block, and why blocks can be combined in any grouping

The outgoing state of a block depends on the incoming state only through one bit: the block
flips the state when it holds an odd number of quotes, and leaves it as it is otherwise
(`blockRef_inQuote`). That bit, `summary`, is computed from the masks of the block alone, from
the state `false`. Summaries combine by `xor` (`combine`): the summary of two blocks in order is
the `combine` of their summaries, and its action on a state is the action of the first, then
the second (`act_combine`). With the unit `false` (the summary of a block without quotes),
`combine` is a monoid: it is associative and `false` is a left and right identity
(`combine_assoc`, `false_combine`, `combine_false`; as instances of Lean core's
`Std.Associative` and `Std.LawfulIdentity`). This package depends on Lean core only, so it does
not use mathlib's `Monoid`; the laws are the ones of `Monoid` (`mul_assoc`, `one_mul`,
`mul_one`), and the monoid is the additive group `ZMod 2`.

`scanBlocks` is the sequential scan of a list of blocks, each from the outgoing state of the
one before. `scanBlocks_eq` states the parallel form: block `j` is scanned from the incoming
state acted on by the fold of the summaries of blocks `0` to `j - 1`, and the outgoing state is
the incoming state acted on by the fold of all summaries. So every block can compute its
summary on its own, the summaries can be combined, and every block can then be scanned on its
own. `Tree.reduce_eq` makes "in any grouping" precise: a binary tree whose leaves, in order,
are the summaries gives the fold of the list, whatever its shape (`fold_append`, from
associativity and identity), so `scanBlocks_tree` holds for every such tree.

Every proof here is by induction and rewriting; none uses `bv_decide`. This module depends on
Lean core and `PrefixXor.Reference` only.
-/

namespace BlockScan

open PrefixXor (prefixXor getLsbD_prefixXor parity_eq_xor)

/-- The combination of two summaries, the first block's first: `a ^^ b`. -/
def combine (a b : Bool) : Bool := a ^^ b

/-- The action of a summary on a state: the state after a block whose summary is `f`, entered
in the state `s`. -/
def act (f s : Bool) : Bool := s ^^ f

theorem combine_assoc (a b c : Bool) : combine (combine a b) c = combine a (combine b c) :=
  Bool.xor_assoc a b c

theorem false_combine (a : Bool) : combine false a = a := Bool.false_xor a

theorem combine_false (a : Bool) : combine a false = a := Bool.xor_false a

instance : Std.Associative combine := ⟨combine_assoc⟩

instance : Std.LawfulIdentity combine false where
  left_id := false_combine
  right_id := combine_false

/-- The action respects the combination: the summary of two blocks in order acts as the
first, then the second. -/
theorem act_combine (a b s : Bool) : act (combine a b) s = act b (act a s) := by
  simp [act, combine, Bool.xor_assoc]

theorem act_false (s : Bool) : act false s = s := Bool.xor_false s

/-- A block of `n` positions: the masks of its quotes, separators and line breaks. -/
structure Block (n : Nat) where
  q : BitVec n
  sep : BitVec n
  nl : BitVec n
  deriving DecidableEq, Repr

/-- The reference scan of a block from the state `s`. -/
def Block.scan {n : Nat} (b : Block n) (s : Bool) : Scan n := blockRef b.q b.sep b.nl s

/-- The summary of a block: its outgoing state from the state `false`. -/
def Block.summary {n : Nat} (b : Block n) : Bool := (b.scan false).inQuote

/-- The outgoing state of a block is its summary acting on the incoming state. -/
theorem Block.scan_inQuote {n : Nat} (b : Block n) (s : Bool) :
    (b.scan s).inQuote = act b.summary s := by
  simp only [Block.summary, Block.scan, blockRef_eq, (getLsbD_prefixXor _ _).2, act]
  rw [parity_eq_xor b.q s n]

/-- The sequential scan of a list of blocks from the state `s`: each block from the outgoing
state of the one before. Returns the scans of the blocks and the outgoing state. -/
def scanBlocks {n : Nat} : List (Block n) → Bool → List (Scan n) × Bool
  | [], s => ([], s)
  | b :: bs, s =>
    let r := b.scan s
    let t := scanBlocks bs r.inQuote
    (r :: t.1, t.2)

/-- The fold of a list of summaries with the unit `false` (`foldr`; by associativity, the same
as `foldl` and as every other grouping, `Tree.reduce_eq`). -/
def fold (l : List Bool) : Bool := l.foldr combine false

theorem fold_append (l₁ l₂ : List Bool) : fold (l₁ ++ l₂) = combine (fold l₁) (fold l₂) := by
  induction l₁ with
  | nil => simp [fold, false_combine]
  | cons a l ih =>
    simp only [fold, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, combine_assoc]

/-- The parallel form of the sequential scan: block `j` is scanned from the incoming state
acted on by the fold of the summaries of the blocks before it, and the outgoing state is the
incoming state acted on by the fold of all summaries. -/
theorem scanBlocks_eq {n : Nat} (bs : List (Block n)) (s : Bool) :
    scanBlocks bs s =
      (bs.mapIdx fun j b => b.scan (act (fold ((bs.take j).map Block.summary)) s),
        act (fold (bs.map Block.summary)) s) := by
  induction bs generalizing s with
  | nil => simp [scanBlocks, fold, act_false]
  | cons b bs ih =>
    simp only [scanBlocks, ih, List.mapIdx_cons, List.take_zero, List.map_nil, List.take_succ_cons,
      List.map_cons, Block.scan_inQuote]
    simp only [fold, List.foldr_nil, List.foldr_cons, act_false, act_combine]

/-- A binary tree, the shape in which a list of summaries is combined: each node combines the
results of its two subtrees, the left one first. It is the free magma on `α` (mathlib's
`FreeMagma`, with `Tree.reduce` as `FreeMagma.lift`), defined here to keep the experiment free
of mathlib. -/
inductive Tree (α : Type) where
  | leaf (a : α)
  | node (l r : Tree α)

/-- The leaves of a tree, from the left. -/
def Tree.leaves {α : Type} : Tree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

/-- The combination of the summaries `f a` of the leaves `a`, in the shape of the tree. -/
def Tree.reduce {α : Type} (f : α → Bool) : Tree α → Bool
  | .leaf a => f a
  | .node l r => combine (l.reduce f) (r.reduce f)

/-- In any grouping: a tree combines the summaries of its leaves as the fold of the list of
them, whatever its shape. -/
theorem Tree.reduce_eq {α : Type} (f : α → Bool) (t : Tree α) :
    t.reduce f = fold (t.leaves.map f) := by
  induction t with
  | leaf a => simp [Tree.reduce, Tree.leaves, fold, combine_false]
  | node l r ihl ihr => rw [Tree.reduce, Tree.leaves, List.map_append, fold_append, ihl, ihr]

/-- The sequential scan in terms of any grouping: for every tree whose leaves are the blocks,
the outgoing state is the incoming state acted on by the tree's combination of their summaries;
and for every block `j` and every tree whose leaves are the blocks before `j`, scan `j` is the
block scanned from the incoming state acted on by that tree's combination. A tree has at
least one leaf, so the second part says nothing for `j = 0`; `scanBlocks_eq` covers that block
(it is scanned from `s`). -/
theorem scanBlocks_tree {n : Nat} (bs : List (Block n)) (s : Bool) :
    (∀ t : Tree (Block n), t.leaves = bs → (scanBlocks bs s).2 = act (t.reduce Block.summary) s) ∧
      ∀ (j : Nat) (hj : j < bs.length) (t : Tree (Block n)), t.leaves = bs.take j →
        (scanBlocks bs s).1[j]'(by rw [scanBlocks_eq, List.length_mapIdx]; exact hj) =
          bs[j].scan (act (t.reduce Block.summary) s) := by
  refine ⟨fun t ht => ?_, fun j hj t ht => ?_⟩
  · rw [scanBlocks_eq, Tree.reduce_eq, ht]
  · simp only [scanBlocks_eq, List.getElem_mapIdx, Tree.reduce_eq, ht]

end BlockScan
