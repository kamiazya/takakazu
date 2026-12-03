import PrefixXor.Reference

/-!
# A block of a quoted, separated text: the toggle rule and its byte-by-byte reference

A tokenizer for a separated text (CSV, TSV and the like) looks at a block of `n` positions
(bytes) at a time. Three classes of bytes matter: the quote, the separator and the line break.
For each class, a mask has bit `i` set when the byte at position `i` is of that class. The
block step takes the three masks and an incoming state, and returns the masks of the
structural separators and line breaks and the outgoing state.

## The toggle rule

The state is one bit, `inQuote`. The rule, applied to the bytes in order:

* a quote flips `inQuote`;
* a separator or a line break is structural exactly when `inQuote` is `false` after the byte;
* every other byte leaves `inQuote` as it is and is not structural.

The rule has one quote character and no escape: it does not look at the byte before or after a
quote. So a quote in the middle of an unquoted field opens a quoted region like any other quote,
and the separators and line breaks after it are not structural until the next quote. A doubled
quote `""` flips the state twice, so after the pair the state is what it was before it, and no
byte lies between the two quotes: inside a quoted field, `""` leaves the structural positions
as RFC 4180's escaped quote does. How the rule relates to RFC 4180, for input that conforms
and input that does not, is stated and proven in `BlockScan.Rfc4180`.

A position that is in two classes (the masks need not be disjoint) is handled by the same
order: the quote flips the state first, and then the separator or line break is structural
when the new state is `false`. Masks built from bytes with three distinct characters
(`classMask`) are disjoint, and there the order does not matter.

## The reference

`scanWith isQ isSep isNl s k` is the byte-by-byte loop over the first `k` positions, from the
incoming state `s`, with the class of position `i` given by the predicates. `blockRef q sep nl s`
is the loop over all `n` positions of the masks, and `scanBytes n d b s` the loop over the
bytes `b 0`, ..., `b (n - 1)` with the characters of the dialect `d`. `scanBytes_eq_blockRef`:
the loop over bytes is the loop over their class masks.

`blockRef_eq` characterizes the reference: the mask of structural separators is
`sep &&& ~~~p` and that of line breaks `nl &&& ~~~p`, where `p` is the prefix XOR of the quote
mask from the incoming state (`PrefixXor.prefixXor`), and the outgoing state is the outgoing
state of the prefix XOR. `blockRef_append` is the composition: two blocks scanned in order,
the second from the outgoing state of the first, give the scan of their concatenation.

Every proof here is by induction and rewriting or by evaluation in the kernel (`decide`); none
uses `bv_decide`, so none trusts the compiler (`Lean.ofReduceBool`). This module depends on
Lean core and `PrefixXor.Reference` only.
-/

namespace BlockScan

open PrefixXor (parity prefixXor parity_append_lo getLsbD_prefixXor prefixXor_append)

/-- The result of scanning a block of `n` positions: the masks of the structural separators
and line breaks, and the state after the block (`true` inside a quoted region). -/
@[ext] structure Scan (n : Nat) where
  sep : BitVec n
  nl : BitVec n
  inQuote : Bool
  deriving DecidableEq, Repr

/-- The byte-by-byte loop of the toggle rule over the first `k` positions, from the incoming
state `s`. Position `i` is a quote, a separator or a line break when `isQ i`, `isSep i` or
`isNl i` holds. -/
def scanWith {n : Nat} (isQ isSep isNl : Nat → Bool) (s : Bool) : Nat → Scan n
  | 0 => ⟨0, 0, s⟩
  | k + 1 =>
    let r := scanWith isQ isSep isNl s k
    let inQ := r.inQuote ^^ isQ k
    ⟨if isSep k && !inQ then r.sep ||| BitVec.twoPow n k else r.sep,
      if isNl k && !inQ then r.nl ||| BitVec.twoPow n k else r.nl, inQ⟩

/-- The reference block step on masks: the loop over all `n` positions, with the classes read
from the bits of `q` (quotes), `sep` (separators) and `nl` (line breaks). -/
def blockRef {n : Nat} (q sep nl : BitVec n) (s : Bool) : Scan n :=
  scanWith q.getLsbD sep.getLsbD nl.getLsbD s n

/-- The three characters of a dialect: the quote, the separator and the line break. -/
structure Dialect where
  quote : BitVec 8
  sep : BitVec 8
  nl : BitVec 8
  deriving DecidableEq, Repr

/-- The characters of a dialect are pairwise distinct. -/
def Dialect.distinct (d : Dialect) : Prop := d.quote ≠ d.sep ∧ d.quote ≠ d.nl ∧ d.sep ≠ d.nl

/-- RFC 4180's characters, with the line break as the single byte LF: `"`, `,` and `\n`. -/
def Dialect.csv : Dialect := ⟨0x22, 0x2C, 0x0A⟩

/-- The reference block step on bytes: the loop over the bytes `b 0`, ..., `b (n - 1)`, each
compared with the characters of the dialect `d`. -/
def scanBytes (n : Nat) (d : Dialect) (b : Nat → BitVec 8) (s : Bool) : Scan n :=
  scanWith (fun k => b k == d.quote) (fun k => b k == d.sep) (fun k => b k == d.nl) s n

/-- The class mask of the bytes `b 0`, ..., `b (n - 1)`: bit `i` is set when `b i = c`. -/
def classMask (b : Nat → BitVec 8) (c : BitVec 8) : (n : Nat) → BitVec n
  | 0 => 0
  | n + 1 => BitVec.cons (b n == c) (classMask b c n)

theorem getLsbD_classMask (b : Nat → BitVec 8) (c : BitVec 8) (n i : Nat) :
    (classMask b c n).getLsbD i = (decide (i < n) && (b i == c)) := by
  induction n with
  | zero => simp [classMask]
  | succ n ih =>
    rw [classMask, BitVec.getLsbD_cons]
    by_cases h : i = n
    · subst h; simp
    · rw [if_neg h, ih]
      have : (i < n + 1) = (i < n) := propext ⟨fun _ => by omega, fun _ => by omega⟩
      simp [this]

/-- The loop reads the classes of the first `k` positions only. -/
theorem scanWith_congr {n : Nat} (isQ isSep isNl isQ' isSep' isNl' : Nat → Bool) (s : Bool) (k : Nat)
    (h : ∀ i, i < k → isQ i = isQ' i ∧ isSep i = isSep' i ∧ isNl i = isNl' i) :
    scanWith (n := n) isQ isSep isNl s k = scanWith isQ' isSep' isNl' s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scanWith, scanWith, ih (fun i hi => h i (by omega))]
    obtain ⟨h1, h2, h3⟩ := h k (by omega)
    rw [h1, h2, h3]

/-- The loop over the bytes is the loop over their class masks. -/
theorem scanBytes_eq_blockRef (n : Nat) (d : Dialect) (b : Nat → BitVec 8) (s : Bool) :
    scanBytes n d b s = blockRef (classMask b d.quote n) (classMask b d.sep n) (classMask b d.nl n) s := by
  apply scanWith_congr
  intro i hi
  refine ⟨?_, ?_, ?_⟩ <;> rw [getLsbD_classMask, decide_eq_true hi, Bool.true_and]

/-! ## The characterization -/

/-- The state of the loop after `k` positions is the parity of the quotes among them, xor `s`. -/
theorem scanWith_inQuote {n : Nat} (q : BitVec n) (isSep isNl : Nat → Bool) (s : Bool) (k : Nat) :
    (scanWith (n := n) q.getLsbD isSep isNl s k).inQuote = parity q s k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [scanWith, parity, ih]

/-- One bit of a mask that the loop builds: after the step at position `k`, bit `i` is set
exactly when it was set before, or `i = k < n` and the condition of the step holds. -/
theorem getLsbD_step {n : Nat} (m : BitVec n) (c : Bool) (k i : Nat) :
    (if c then m ||| BitVec.twoPow n k else m).getLsbD i =
      (m.getLsbD i || (c && decide (k < n) && decide (k = i))) := by
  cases c <;> simp [BitVec.getLsbD_twoPow]

/-- Bit `i` of the separator mask after `k` positions is set exactly when `i < k`, `i < n`,
position `i` is a separator and the state after position `i` is `false`. -/
theorem getLsbD_scanWith_sep {n : Nat} (q : BitVec n) (isSep isNl : Nat → Bool) (s : Bool)
    (k i : Nat) : (scanWith (n := n) q.getLsbD isSep isNl s k).sep.getLsbD i =
      (decide (i < k) && decide (i < n) && isSep i && !parity q s (i + 1)) := by
  induction k with
  | zero => simp [scanWith]
  | succ k ih =>
    rw [scanWith]
    simp only
    rw [getLsbD_step, ih, scanWith_inQuote]
    by_cases hik : i = k
    · subst hik
      simp only [parity, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_or, decide_true,
        Bool.and_true, Nat.lt_succ_self, Bool.true_and]
      cases isSep i <;> cases decide (i < n) <;> simp
    · have hlt : (i < k + 1) = (i < k) := propext ⟨fun _ => by omega, fun _ => by omega⟩
      simp [hlt, Ne.symm hik]

/-- Bit `i` of the line-break mask after `k` positions, as `getLsbD_scanWith_sep`. -/
theorem getLsbD_scanWith_nl {n : Nat} (q : BitVec n) (isSep isNl : Nat → Bool) (s : Bool)
    (k i : Nat) : (scanWith (n := n) q.getLsbD isSep isNl s k).nl.getLsbD i =
      (decide (i < k) && decide (i < n) && isNl i && !parity q s (i + 1)) := by
  induction k with
  | zero => simp [scanWith]
  | succ k ih =>
    rw [scanWith]
    simp only
    rw [getLsbD_step, ih, scanWith_inQuote]
    by_cases hik : i = k
    · subst hik
      simp only [parity, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_or, decide_true,
        Bool.and_true, Nat.lt_succ_self, Bool.true_and]
      cases isNl i <;> cases decide (i < n) <;> simp
    · have hlt : (i < k + 1) = (i < k) := propext ⟨fun _ => by omega, fun _ => by omega⟩
      simp [hlt, Ne.symm hik]

/-- A mask of the class `c` kept where the prefix XOR `p` is clear. -/
theorem getLsbD_and_not {n : Nat} (c : BitVec n) (q : BitVec n) (s : Bool) (i : Nat) (hi : i < n) :
    (c &&& ~~~(prefixXor q s).1).getLsbD i = (c.getLsbD i && !parity q s (i + 1)) := by
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, (getLsbD_prefixXor q s).1 i hi]
  simp [hi]

/-- The reference block step is the prefix XOR of the quotes, then a mask: the structural
separators are `sep &&& ~~~p` and the structural line breaks `nl &&& ~~~p`, where `p` is the
prefix XOR of `q` from `s`, and the outgoing state is the outgoing state of the prefix XOR. -/
theorem blockRef_eq {n : Nat} (q sep nl : BitVec n) (s : Bool) :
    blockRef q sep nl s =
      ⟨sep &&& ~~~(prefixXor q s).1, nl &&& ~~~(prefixXor q s).1, (prefixXor q s).2⟩ := by
  apply Scan.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [blockRef, getLsbD_scanWith_sep]
    show _ = (sep &&& ~~~(prefixXor q s).1).getLsbD i
    rw [getLsbD_and_not sep q s i hi, decide_eq_true hi]
    simp
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [blockRef, getLsbD_scanWith_nl]
    show _ = (nl &&& ~~~(prefixXor q s).1).getLsbD i
    rw [getLsbD_and_not nl q s i hi, decide_eq_true hi]
    simp
  · rw [blockRef, scanWith_inQuote, (getLsbD_prefixXor q s).2]

/-! ## Composition -/

/-- Two scans in order: the first from `s`, the second from the outgoing state of the first;
the masks of the second above those of the first, and the outgoing state of the second. -/
def Scan.chain {a b : Nat} (lo : Scan a) (hi : Scan b) : Scan (b + a) :=
  ⟨hi.sep ++ lo.sep, hi.nl ++ lo.nl, hi.inQuote⟩

/-- The composition: the reference over the concatenated masks (`lo` the lower positions) from
`s` is the reference over `lo` from `s`, chained with the reference over `hi` from the outgoing
state of `lo`. It holds for all widths. -/
theorem blockRef_append {a b : Nat} (qh sh nh : BitVec b) (ql sl nl : BitVec a) (s : Bool) :
    blockRef (qh ++ ql) (sh ++ sl) (nh ++ nl) s =
      (blockRef ql sl nl s).chain (blockRef qh sh nh (blockRef ql sl nl s).inQuote) := by
  rw [blockRef_eq, blockRef_eq ql, blockRef_eq qh, prefixXor_append]
  simp only [Scan.chain, BitVec.not_append, BitVec.and_append]

/-- The class mask of `n + m` bytes is the class mask of the `m` bytes after the first `n`,
above the class mask of the first `n`. -/
theorem classMask_add (b : Nat → BitVec 8) (c : BitVec 8) (n m : Nat) :
    classMask b c (m + n) = classMask (fun k => b (k + n)) c m ++ classMask b c n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, getLsbD_classMask]
  by_cases h : i < n
  · rw [if_pos h, decide_eq_true h, decide_eq_true hi]
  · rw [if_neg h, decide_eq_true hi, decide_eq_true (show i - n < m by omega),
      show i - n + n = i by omega]

/-- The composition on bytes: the scan of `m + n` bytes is the scan of the first `n` bytes,
chained with the scan of the next `m` from its outgoing state. -/
theorem scanBytes_add (n m : Nat) (d : Dialect) (b : Nat → BitVec 8) (s : Bool) :
    scanBytes (m + n) d b s =
      (scanBytes n d b s).chain (scanBytes m d (fun k => b (k + n)) (scanBytes n d b s).inQuote) := by
  simp only [scanBytes_eq_blockRef]
  rw [classMask_add, classMask_add, classMask_add, blockRef_append]

/-- The composition on two blocks of `32` bytes: the scan of `64` bytes is the scan of the
first `32` bytes, chained with the scan of the next `32` from its outgoing state. -/
theorem scanBytes_64 (d : Dialect) (b : Nat → BitVec 8) (s : Bool) :
    scanBytes 64 d b s =
      (scanBytes 32 d b s).chain (scanBytes 32 d (fun k => b (k + 32)) (scanBytes 32 d b s).inQuote) :=
  scanBytes_add 32 32 d b s

/-! ## Known values -/

/-- The bytes of a list, and the byte `0` past its end. -/
def ofList (l : List (BitVec 8)) : Nat → BitVec 8 := fun k => l.getD k 0

/-- Known values, by evaluation in the kernel, with the masks written lowest position first
as bits `0`, `1`, ...: a separator and a line break outside quotes (`a,b\n`), a separator inside
a quoted field (`"a,b",c`), a quoted line break (`"a\nb"\n`), and a separator from an
incoming state inside quotes (`a,b"c,`). -/
theorem reference_vectors :
    scanBytes 4 .csv (ofList [0x61, 0x2C, 0x62, 0x0A]) false = ⟨0b0010, 0b1000, false⟩ ∧
      scanBytes 7 .csv (ofList [0x22, 0x61, 0x2C, 0x62, 0x22, 0x2C, 0x63]) false =
        ⟨0b0100000, 0, false⟩ ∧
      scanBytes 6 .csv (ofList [0x22, 0x61, 0x0A, 0x62, 0x22, 0x0A]) false = ⟨0, 0b100000, false⟩ ∧
      scanBytes 6 .csv (ofList [0x61, 0x2C, 0x62, 0x22, 0x63, 0x2C]) true = ⟨0b100000, 0, false⟩ := by
  decide

end BlockScan
