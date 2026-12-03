import BlockScan.Reference

/-!
# The toggle rule and RFC 4180

RFC 4180 (§ 2, rules 5 to 7) lets a field be enclosed in double quotes; an enclosed field may
contain separators, line breaks and double quotes, and a double quote inside it is written as
two double quotes. A field that is not enclosed may not contain a double quote. `step` is a
byte-by-byte recognizer of those quoting rules, with four states:

* `fieldStart`: at the start of a field;
* `unquoted`: inside a field that is not enclosed;
* `quoted`: inside an enclosed field;
* `quoteInQuoted`: just after a double quote inside an enclosed field, which either closes the
  field or, followed by a second double quote, stands for one literal double quote.

A separator or line break is structural when the recognizer reads it in `fieldStart`,
`unquoted` or `quoteInQuoted` (it ends the field); in `quoted` it is part of the field. A byte
that RFC 4180 does not allow gives no state (`none`), and then the input does not conform:
a double quote in a field that is not enclosed (`unquoted`), and any byte other than a double
quote, a separator or a line break right after the closing double quote (`quoteInQuoted`).
`scan` runs the recognizer over the bytes; once it has no state, it stays without one.

Where `step` departs from RFC 4180: the line break is one byte (RFC 4180 has CRLF; CR and CRLF
are not handled here), the three characters are those of any dialect with distinct characters
(RFC 4180 has `"`, `,` and CRLF), the range of the other bytes (`TEXTDATA`, `%x20-21 / %x23-2B /
%x2D-7E`) is not checked, and the header line and the equal number of fields per record are
not checked. That `step` encodes rules 5 to 7 is an assumption of this model, not a theorem.

## Conforming input

`toggle_eq_rfc`: on every input that conforms over the first `k` bytes (the recognizer still
has a state), the toggle rule (`BlockScan.scanWith` over the bytes) marks the same separators
and line breaks as structural as the recognizer does, and its state is `true` exactly when the
recognizer is in `quoted`. The proof is by induction over the bytes with that invariant. In
particular a doubled quote inside an enclosed field, RFC 4180's escaped double quote, flips the
toggle state twice (`quoted` to `quoteInQuoted` to `quoted`), and the structural positions are
those of RFC 4180. The toggle rule is not a recognizer: it does not tell the escaped quote from
two quotes, it only gives the same structural positions.

## Input that does not conform

On such input RFC 4180 defines no structural positions, and the recognizer has no state from
the first byte that breaks the rules on. The toggle rule still returns masks, by its own
statement in `BlockScan.Reference`; `stray_quote`, `text_after_closing_quote` and
`unterminated_quote` give its values on three such inputs, by evaluation in the kernel: a
double quote in the middle of a field that is not enclosed opens a quoted region, so the
separators and line breaks after it are not structural until the next quote; text after a
closing quote is read as unquoted text; and an enclosed field that is never closed leaves the
outgoing state `true`, so a scan that ends there ends inside quotes (the recognizer also ends
in `quoted`, which RFC 4180 does not allow at the end of the input).

Every proof here is by induction and case analysis or by evaluation in the kernel (`decide`);
none uses `bv_decide`. This module depends on Lean core and `PrefixXor.Reference` only.
-/

namespace BlockScan.Rfc4180

open BlockScan

/-- The states of the recognizer. -/
inductive St where
  | fieldStart
  | unquoted
  | quoted
  | quoteInQuoted
  deriving DecidableEq, Repr

/-- The state of the toggle rule that corresponds to a state of the recognizer: inside quotes
exactly in `quoted`. -/
def St.inQuote : St → Bool
  | .quoted => true
  | _ => false

/-- One byte `c` read in the state `st`: the next state, and whether `c` is a structural
separator and a structural line break; `none` if RFC 4180 does not allow `c` here. -/
def step (d : Dialect) (st : St) (c : BitVec 8) : Option (St × Bool × Bool) :=
  match st with
  | .fieldStart =>
    if c = d.quote then some (.quoted, false, false)
    else if c = d.sep then some (.fieldStart, true, false)
    else if c = d.nl then some (.fieldStart, false, true)
    else some (.unquoted, false, false)
  | .unquoted =>
    if c = d.quote then none
    else if c = d.sep then some (.fieldStart, true, false)
    else if c = d.nl then some (.fieldStart, false, true)
    else some (.unquoted, false, false)
  | .quoted =>
    if c = d.quote then some (.quoteInQuoted, false, false)
    else some (.quoted, false, false)
  | .quoteInQuoted =>
    if c = d.quote then some (.quoted, false, false)
    else if c = d.sep then some (.fieldStart, true, false)
    else if c = d.nl then some (.fieldStart, false, true)
    else none

/-- The recognizer over the first `k` bytes of `b`, from the state `st`: the masks of the
structural separators and line breaks, and the state, `none` once a byte does not conform. -/
def scan {n : Nat} (d : Dialect) (b : Nat → BitVec 8) (st : St) : Nat → BitVec n × BitVec n × Option St
  | 0 => (0, 0, some st)
  | k + 1 =>
    let r := scan d b st k
    match r.2.2 with
    | none => (r.1, r.2.1, none)
    | some st' =>
      match step d st' (b k) with
      | none => (r.1, r.2.1, none)
      | some (st'', isSep, isNl) =>
        (if isSep then r.1 ||| BitVec.twoPow n k else r.1,
          if isNl then r.2.1 ||| BitVec.twoPow n k else r.2.1, some st'')

/-- One step of the invariant: if the toggle state is `st.inQuote` and the recognizer reads
`c` in `st` to `st'`, then the toggle rule on `c` gives the same structural bits and the state
`st'.inQuote`. -/
theorem step_toggle (d : Dialect) (hd : d.distinct) (st st' : St) (c : BitVec 8) (s l : Bool)
    (h : step d st c = some (st', s, l)) :
    (st.inQuote ^^ (c == d.quote)) = st'.inQuote ∧
      ((c == d.sep) && !(st.inQuote ^^ (c == d.quote))) = s ∧
      ((c == d.nl) && !(st.inQuote ^^ (c == d.quote))) = l := by
  obtain ⟨hqs, hqn, hsn⟩ := hd
  have hsq := Ne.symm hqs
  have hnq := Ne.symm hqn
  have hns := Ne.symm hsn
  cases st <;> by_cases hq : c = d.quote <;> by_cases hs : c = d.sep <;> by_cases hn : c = d.nl <;>
    simp_all [step]
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp_all [St.inQuote]

/-- On input that conforms over the first `k` bytes, the toggle rule and the recognizer mark
the same structural separators and line breaks, and the toggle state is `true` exactly when the
recognizer is in `quoted`. -/
theorem toggle_eq_rfc {n : Nat} (d : Dialect) (hd : d.distinct) (b : Nat → BitVec 8) (st : St)
    (k : Nat) (st' : St) (h : (scan (n := n) d b st k).2.2 = some st') :
    (scanWith (n := n) (fun i => b i == d.quote) (fun i => b i == d.sep) (fun i => b i == d.nl)
        st.inQuote k) = ⟨(scan (n := n) d b st k).1, (scan (n := n) d b st k).2.1, st'.inQuote⟩ := by
  induction k generalizing st' with
  | zero =>
    simp only [scan, Option.some.injEq] at h
    subst h
    rfl
  | succ k ih =>
    simp only [scan] at h ⊢
    cases hr : (scan (n := n) d b st k).2.2 with
    | none => simp [hr] at h
    | some st₀ =>
      rw [hr] at h
      simp only at h ⊢
      cases hs : step d st₀ (b k) with
      | none => simp [hs] at h
      | some x =>
        obtain ⟨st₁, s, l⟩ := x
        rw [hs] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2, h3⟩ := step_toggle d hd st₀ st₁ (b k) s l hs
        rw [scanWith, ih st₀ hr]
        simp only [hr, hs]
        rw [h1] at h2 h3 ⊢
        rw [h2, h3]

/-- The recognizer, once without a state, stays without one. -/
theorem scan_none {n : Nat} (d : Dialect) (b : Nat → BitVec 8) (st : St) (k : Nat)
    (h : (scan (n := n) d b st k).2.2 = none) : (scan (n := n) d b st (k + 1)).2.2 = none := by
  simp only [scan, h]

/-- The block step on bytes agrees with RFC 4180 on every block of `n` bytes that conforms,
entered in any state of the recognizer: same structural positions, and the outgoing toggle
state is `true` exactly when the recognizer ends in `quoted`. -/
theorem scanBytes_eq_rfc (n : Nat) (d : Dialect) (hd : d.distinct) (b : Nat → BitVec 8) (st st' : St)
    (h : (scan (n := n) d b st n).2.2 = some st') :
    scanBytes n d b st.inQuote = ⟨(scan (n := n) d b st n).1, (scan (n := n) d b st n).2.1, st'.inQuote⟩ :=
  toggle_eq_rfc d hd b st n st' h

/-! ## Known values -/

theorem csv_distinct : Dialect.csv.distinct := by
  unfold Dialect.distinct
  decide

/-- A doubled quote inside an enclosed field, `"a""b",c` followed by a line break: the input
conforms, and the toggle rule and the recognizer mark the separator at position `6` and the
line break at position `8`; the toggle state flips at positions `0`, `2`, `3` and `5`. -/
theorem doubled_quote :
    let b := ofList [0x22, 0x61, 0x22, 0x22, 0x62, 0x22, 0x2C, 0x63, 0x0A]
    scan (n := 9) .csv b .fieldStart 9 = (0b001000000, 0b100000000, some .fieldStart) ∧
      scanBytes 9 .csv b false = ⟨0b001000000, 0b100000000, false⟩ := by
  decide

/-- An empty enclosed field, `"",x`: the input conforms, and both mark the separator at
position `2`. -/
theorem empty_quoted :
    let b := ofList [0x22, 0x22, 0x2C, 0x78]
    scan (n := 4) .csv b .fieldStart 4 = (0b0100, 0, some .unquoted) ∧
      scanBytes 4 .csv b false = ⟨0b0100, 0, false⟩ := by
  decide

/-- A double quote in the middle of a field that is not enclosed, `a"b,c` followed by a line
break and `d"`: the input does not conform (the recognizer has no state). The toggle rule
opens a quoted region at position `1`, so the separator at `3` and the line break at `5` are
not structural; the quote at `7` closes it. -/
theorem stray_quote :
    let b := ofList [0x61, 0x22, 0x62, 0x2C, 0x63, 0x0A, 0x64, 0x22]
    (scan (n := 8) .csv b .fieldStart 8).2.2 = none ∧
      scanBytes 8 .csv b false = ⟨0, 0, false⟩ := by
  decide

/-- Text after a closing quote, `"a"b,c`: the input does not conform. The toggle rule leaves
the quoted region at position `2` and marks the separator at position `4`. -/
theorem text_after_closing_quote :
    let b := ofList [0x22, 0x61, 0x22, 0x62, 0x2C, 0x63]
    (scan (n := 6) .csv b .fieldStart 6).2.2 = none ∧
      scanBytes 6 .csv b false = ⟨0b010000, 0, false⟩ := by
  decide

/-- An enclosed field that is not closed, `"a,b` followed by a line break: the recognizer ends
in `quoted`, and the toggle rule marks nothing and ends inside quotes. -/
theorem unterminated_quote :
    let b := ofList [0x22, 0x61, 0x2C, 0x62, 0x0A]
    scan (n := 5) .csv b .fieldStart 5 = (0, 0, some .quoted) ∧
      scanBytes 5 .csv b false = ⟨0, 0, true⟩ := by
  decide

end BlockScan.Rfc4180
