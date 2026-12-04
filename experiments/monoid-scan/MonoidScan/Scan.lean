/-!
# A scan over an abstract operation, sequential and in blocks

`scan op s xs` is the sequential scan: from the incoming state `s`, every element is combined
into the state with `op`, on the right; it returns the state after each element and the
outgoing state. `scanBlocked op e s bs` is the blocked form of the same computation on a list
of blocks: every block is scanned on its own from an incoming state that depends on the blocks
before it only through their summaries (`summary`, the fold of the block from `e`), and the
incoming state of the next block is `op` of this block's incoming state and its summary. The
summaries can therefore be computed for all blocks independently, combined in one pass over the
blocks, and each block scanned independently after that.

`scanBlocked_eq_scan` proves that the blocked form equals the sequential scan of the
concatenated blocks, for every type, every operation that is associative and every `e` that is
a right identity of it. It is proven once, from the two hypotheses; the left identity is not
used. `scanBlocked_eq_scan_of_lawful` is the same statement for the classes of Lean core
(`Std.Associative`, `Std.LawfulIdentity`), which are the laws of mathlib's `Monoid`
(`mul_assoc`, `one_mul`, `mul_one`). This module depends on Lean core only, so it does not use
mathlib's `Monoid`; Lean core at this version has no `List.scanl` (it has `List.foldl`, which
`scan_snd` relates the outgoing state to).

Every proof here is by induction and rewriting. This module imports nothing.
-/

namespace MonoidScan

variable {α : Type}

/-- The sequential scan from the state `s`: the state after each element, and the outgoing
state. -/
def scan (op : α → α → α) : α → List α → List α × α
  | s, [] => ([], s)
  | s, x :: xs =>
    let r := scan op (op s x) xs
    (op s x :: r.1, r.2)

/-- The summary of a block: its fold from `e`. -/
def summary (op : α → α → α) (e : α) (b : List α) : α := b.foldl op e

/-- The blocked form: each block is scanned from its incoming state, and the incoming state of
the next block is `op` of this one's and the summary of this block. Returns the states after
each element of every block, in order, and the outgoing state. -/
def scanBlocked (op : α → α → α) (e : α) : α → List (List α) → List α × α
  | s, [] => ([], s)
  | s, b :: bs =>
    let r := scanBlocked op e (op s (summary op e b)) bs
    ((scan op s b).1 ++ r.1, r.2)

/-- The outgoing state of the sequential scan is the left fold. -/
theorem scan_snd (op : α → α → α) (s : α) (xs : List α) : (scan op s xs).2 = xs.foldl op s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [scan, List.foldl_cons, ih]

/-- The sequential scan returns one state for each element. -/
theorem length_scan (op : α → α → α) (s : α) (xs : List α) : (scan op s xs).1.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [scan, List.length_cons, ih]

/-- The sequential scan of two lists in a row: the second from the outgoing state of the
first. No law is needed. -/
theorem scan_append (op : α → α → α) (s : α) (xs ys : List α) :
    scan op s (xs ++ ys) =
      ((scan op s xs).1 ++ (scan op (scan op s xs).2 ys).1, (scan op (scan op s xs).2 ys).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, scan, ih, List.cons_append]

/-- With associativity, `op s` moves into the start of a fold. -/
theorem op_foldl (op : α → α → α) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (s t : α) (xs : List α) : op s (xs.foldl op t) = xs.foldl op (op s t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, ih, assoc]

/-- With associativity and a right identity `e`, a state combined with the summary of a block
is the outgoing state of the block scanned from that state. -/
theorem op_summary (op : α → α → α) (e : α) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (right_id : ∀ a, op a e = a) (s : α) (b : List α) :
    op s (summary op e b) = (scan op s b).2 := by
  rw [summary, op_foldl op assoc, right_id, scan_snd]

/-- The blocked form equals the sequential scan of the concatenated blocks, for every
operation that is associative and has the right identity `e`, every incoming state and every
list of blocks (of any lengths, empty blocks included). -/
theorem scanBlocked_eq_scan (op : α → α → α) (e : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (right_id : ∀ a, op a e = a)
    (s : α) (bs : List (List α)) : scanBlocked op e s bs = scan op s bs.flatten := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [scanBlocked, List.flatten_cons, scan_append, ih, op_summary op e assoc right_id]

/-- `scanBlocked_eq_scan` for the classes of Lean core: every lawful monoid. -/
theorem scanBlocked_eq_scan_of_lawful (op : α → α → α) (e : α) [Std.Associative op]
    [Std.LawfulIdentity op e] (s : α) (bs : List (List α)) :
    scanBlocked op e s bs = scan op s bs.flatten :=
  scanBlocked_eq_scan op e Std.Associative.assoc Std.LawfulRightIdentity.right_id s bs

end MonoidScan
