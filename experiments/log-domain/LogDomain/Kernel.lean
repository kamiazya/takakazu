import LogDomain.Defs
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The word encoding, and the product and the quotient as programs of the evidentc IR

A result is held in one `u32` word (`Res.toWord`):

* zero is the word `0`;
* `±2^(e/64)` with `|e| ≤ 32767` is `sign · 2^16 + (e + 32768)`: the biased exponent, from `1`
  to `65535`, in the low 16 bits, and the sign in bit 16;
* the exceptional cases are `0x80000000` (overflow), `0x80000001` (underflow) and `0x80000002`
  (division by zero), the only encodings with bit 31 set.

`Res.ofWord` reads a word back, and `ofWord_toWord` proves that it returns the encoded result,
so the encoding is injective on valid results (`toWord_injective`). Other words encode
nothing: bits 17 to 30 set, a sign with a zero exponent field, or bit 31 set in a word other
than the three reports (`0x80000003`, `0x80010000`). The programs do not reject them, and
return a word with bit 31 set unchanged, as they return a report.

`lns_mul` and `lns_div` are programs of the IR over two words. An exceptional operand is
returned as it is, the first operand's first (`Res.bind₂`). Otherwise the exponent fields are
added (`lns_mul`) or subtracted (`lns_div`, as the wrapping sum `a + ~b + 65537`, which is
`a - b + 65536`), the range is tested on that sum, and the signs are combined by exclusive
or. `lnsMul_spec` and `lnsDiv_spec` prove that, on the words of every two valid results, each
program returns the word of the model's result. The lowering theorems of evidentc carry the
statements to the Rust and WGSL ASTs (`rust_eval`, `wgsl_eval`).

The sum has no program here: it reads a table of 484 entries, and the scalar IR has no
constant table (see the README).

This module depends on Lean core and the shared evidentc library only.
-/

namespace LogDomain

open Evidentc Evidentc.Ir

/-- The word of a value. -/
def Val.toWord : Val → BitVec 32
  | .zero => 0
  | .nz s e => BitVec.ofNat 32 ((if s then 65536 else 0) + (e + 32768).toNat)

/-- The word of a result. -/
def Res.toWord : Res → BitVec 32
  | .ok v => v.toWord
  | .overflow => 0x80000000
  | .underflow => 0x80000001
  | .divByZero => 0x80000002

/-- A result is valid when its value, if it has one, is. -/
def Res.Valid : Res → Prop
  | .ok v => v.Valid
  | _ => True

/-- The result that a word encodes, for the words that `Res.toWord` produces. -/
def Res.ofWord (w : BitVec 32) : Res :=
  if w = 0x80000000 then .overflow
  else if w = 0x80000001 then .underflow
  else if w = 0x80000002 then .divByZero
  else if w = 0 then .ok .zero
  else .ok (.nz (decide (w.toNat / 65536 % 2 = 1)) ((w.toNat % 65536 : Nat) - 32768))

theorem toWord_nz {s : Bool} {e : Int} (h : (Val.nz s e).Valid) :
    (Val.nz s e).toWord.toNat = (if s then 65536 else 0) + (e + 32768).toNat := by
  simp only [Val.Valid, eMax] at h
  rw [Val.toWord, BitVec.toNat_ofNat]
  split <;> omega

/-- Reading back the word of a valid result returns the result. -/
theorem ofWord_toWord (x : Res) (hx : x.Valid) : Res.ofWord x.toWord = x := by
  cases x with
  | overflow => decide
  | underflow => decide
  | divByZero => decide
  | ok v =>
    cases v with
    | zero => decide
    | nz s e =>
      have hx : (Val.nz s e).Valid := hx
      have hn := toWord_nz hx
      simp only [Val.Valid, eMax] at hx
      have h1 : (Val.nz s e).toWord ≠ 0x80000000 := fun h => by
        rw [h] at hn; revert hn; cases s <;> simp <;> omega
      have h2 : (Val.nz s e).toWord ≠ 0x80000001 := fun h => by
        rw [h] at hn; revert hn; cases s <;> simp <;> omega
      have h3 : (Val.nz s e).toWord ≠ 0x80000002 := fun h => by
        rw [h] at hn; revert hn; cases s <;> simp <;> omega
      have h4 : (Val.nz s e).toWord ≠ 0 := fun h => by
        rw [h] at hn; revert hn; cases s <;> simp <;> omega
      simp only [Res.toWord, Res.ofWord, if_neg h1, if_neg h2, if_neg h3, if_neg h4, hn]
      cases s
      · have : ¬ ((0 + (e + 32768).toNat) / 65536 % 2 = 1) := by omega
        simp only [Bool.false_eq_true, if_false, this, decide_false]
        congr 2; omega
      · have : (65536 + (e + 32768).toNat) / 65536 % 2 = 1 := by omega
        simp only [if_true, this, decide_true]
        congr 2; omega

/-- The encoding is injective on valid results. -/
theorem toWord_injective {x y : Res} (hx : x.Valid) (hy : y.Valid) (h : x.toWord = y.toWord) :
    x = y := by
  rw [← ofWord_toWord x hx, ← ofWord_toWord y hy, h]

/-! ## The programs -/

/-- The exponent field of a word. -/
def expOf (x : Expr) : Expr := .and x (.lit 0xFFFF)

/-- The exclusive or of the signs of `a` and `b`. -/
def signXor : Expr := .xor (.shr (.var "a") 16) (.shr (.var "b") 16)

/-- `a` if it is exceptional, else `b` if it is, else `r`. -/
def guarded (r : Expr) : Expr :=
  .select .lt (.lit 0x7FFFFFFF) (.var "a") (.var "a")
    (.select .lt (.lit 0x7FFFFFFF) (.var "b") (.var "b") r)

/-- The non-zero result from the sum `t` of the exponent fields (the result's field plus
`32768`) and the sign `s`: underflow below `32769`, overflow above `98303`. -/
def fitExpr : Expr :=
  .select .lt (.var "t") (.lit 32769) (.lit 0x80000001)
    (.select .lt (.lit 98303) (.var "t") (.lit 0x80000000)
      (.add (.add (.var "t") (.lit 0xFFFF8000)) (.var "s")))

/-- `lns_mul`: the product. -/
def lnsMul : Program where
  params := ["a", "b"]
  body := [
    .decl "t" (.add (expOf (.var "a")) (expOf (.var "b"))),
    .decl "s" (.shl signXor 16)]
  result := guarded
    (.select .eq (.var "a") (.lit 0) (.lit 0)
      (.select .eq (.var "b") (.lit 0) (.lit 0) fitExpr))

/-- `lns_div`: the quotient. -/
def lnsDiv : Program where
  params := ["a", "b"]
  body := [
    .decl "t" (.add (.add (expOf (.var "a")) (.not (expOf (.var "b")))) (.lit 65537)),
    .decl "s" (.shl signXor 16)]
  result := guarded
    (.select .eq (.var "b") (.lit 0) (.lit 0x80000002)
      (.select .eq (.var "a") (.lit 0) (.lit 0) fitExpr))

theorem programs_checked : lnsMul.checked = true ∧ lnsDiv.checked = true := by decide

/-- What `fitExpr` computes from the words `t` and `s`. -/
def fitWord (t s : BitVec 32) : BitVec 32 :=
  if t.ult 32769 then 0x80000001
  else if (98303 : BitVec 32).ult t then 0x80000000
  else t + 0xFFFF8000 + s

/-- The sign word of two words: the exclusive or of their bits from 16 up, at bit 16. -/
def signWord (a b : BitVec 32) : BitVec 32 := ((a >>> 16) ^^^ (b >>> 16)) <<< 16

/-- What `lns_mul` computes on two words. -/
def mulWord (a b : BitVec 32) : BitVec 32 :=
  if (0x7FFFFFFF : BitVec 32).ult a then a
  else if (0x7FFFFFFF : BitVec 32).ult b then b
  else if a == 0 then 0
  else if b == 0 then 0
  else fitWord ((a &&& 0xFFFF) + (b &&& 0xFFFF)) (signWord a b)

/-- What `lns_div` computes on two words. -/
def divWord (a b : BitVec 32) : BitVec 32 :=
  if (0x7FFFFFFF : BitVec 32).ult a then a
  else if (0x7FFFFFFF : BitVec 32).ult b then b
  else if b == 0 then 0x80000002
  else if a == 0 then 0
  else fitWord ((a &&& 0xFFFF) + ~~~(b &&& 0xFFFF) + 65537) (signWord a b)

theorem lnsMul_eval (a b : BitVec 32) : lnsMul.eval [a, b] = some (mulWord a b) := by
  simp [Program.eval, lnsMul, guarded, fitExpr, expOf, signXor, execStmts, Stmt.exec, Expr.eval,
    paramEnv, Env.lookup, mulWord, fitWord, signWord, CmpOp.apply]
  rfl

theorem lnsDiv_eval (a b : BitVec 32) : lnsDiv.eval [a, b] = some (divWord a b) := by
  simp [Program.eval, lnsDiv, guarded, fitExpr, expOf, signXor, execStmts, Stmt.exec, Expr.eval,
    paramEnv, Env.lookup, divWord, fitWord, signWord, CmpOp.apply]
  rfl

/-! ## The words compute the model -/

theorem and_ffff (w : BitVec 32) : (w &&& (0xFFFF : BitVec 32)).toNat = w.toNat % 65536 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod w.toNat 16

/-- The fields of the word of a valid non-zero value. -/
theorem nz_fields {s : Bool} {e : Int} (h : (Val.nz s e).Valid) :
    ((Val.nz s e).toWord &&& 0xFFFF).toNat = (e + 32768).toNat ∧
      (Val.nz s e).toWord >>> 16 = (if s then 1 else 0) ∧
      ¬ (0x7FFFFFFF : BitVec 32).ult (Val.nz s e).toWord ∧ (Val.nz s e).toWord ≠ 0 := by
  have hn := toWord_nz h
  simp only [Val.Valid, eMax] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [and_ffff, hn]; split <;> omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hn]
    cases s <;> simp <;> omega
  · simp only [BitVec.ult, hn, decide_eq_true_eq]
    cases s <;> simp <;> omega
  · intro h0
    rw [h0] at hn; revert hn; cases s <;> simp <;> omega

/-- The sign word of two valid non-zero values is the sign of the result, at bit 16. -/
theorem signWord_nz {sa sb : Bool} {ea eb : Int} (ha : (Val.nz sa ea).Valid)
    (hb : (Val.nz sb eb).Valid) :
    signWord (Val.nz sa ea).toWord (Val.nz sb eb).toWord = if (sa != sb) then 65536 else 0 := by
  rw [signWord, (nz_fields ha).2.1, (nz_fields hb).2.1]
  cases sa <;> cases sb <;> rfl

theorem signWord_toNat {sa sb : Bool} {ea eb : Int} (ha : (Val.nz sa ea).Valid)
    (hb : (Val.nz sb eb).Valid) :
    (signWord (Val.nz sa ea).toWord (Val.nz sb eb).toWord).toNat =
      if (sa != sb) then 65536 else 0 := by
  rw [signWord_nz ha hb]
  cases sa <;> cases sb <;> rfl

/-- `fitWord` on the biased sum `t = e + 65536` and the sign word is the word of `fit`. -/
theorem fitWord_spec (t sw : BitVec 32) (s : Bool) (e : Int) (he : -65534 ≤ e ∧ e ≤ 65534)
    (ht : t.toNat = (e + 65536).toNat) (hs : sw.toNat = if s then 65536 else 0) :
    fitWord t sw = (fit s e).toWord := by
  have c1 : (0xFFFF8000 : BitVec 32).toNat = 4294934528 := rfl
  have c2 : (32769 : BitVec 32).toNat = 32769 := rfl
  have c3 : (98303 : BitVec 32).toNat = 98303 := rfl
  have c4 : (2 : Nat) ^ 32 = 4294967296 := rfl
  have hE : eMax = 32767 := rfl
  unfold fitWord fit
  rw [hE]
  simp only [BitVec.ult, c2, c3, decide_eq_true_eq]
  by_cases h1 : e < -32767
  · rw [if_pos (by omega), if_neg (by omega), if_pos h1]
    simp only [Res.toWord]
  · rw [if_neg (by omega)]
    by_cases h2 : 32767 < e
    · rw [if_pos (by omega), if_pos h2]
      simp only [Res.toWord]
    · rw [if_neg (by omega), if_neg h2, if_neg h1]
      apply BitVec.eq_of_toNat_eq
      have hv : (Val.nz s e).Valid := by simp only [Val.Valid, eMax]; omega
      rw [Res.toWord, toWord_nz hv, BitVec.toNat_add, BitVec.toNat_add, ht, hs, c1, c4]
      have : (e + 65536).toNat = (e + 32768).toNat + 32768 := by omega
      rw [this]
      cases s
      · simp only [Bool.false_eq_true, if_false]; omega
      · simp only [if_true]; omega

theorem valid_not_exceptional {v : Val} (h : v.Valid) :
    ¬ (0x7FFFFFFF : BitVec 32).ult v.toWord := by
  cases v with
  | zero => decide
  | nz s e => exact (nz_fields h).2.2.1

/-- `mulWord` on the words of two valid results is the word of the model's product. -/
theorem mulWord_spec (x y : Res) (hx : x.Valid) (hy : y.Valid) :
    mulWord x.toWord y.toWord = (Res.bind₂ mul x y).toWord := by
  cases x with
  | overflow => simp [mulWord, Res.toWord, Res.bind₂, BitVec.ult]
  | underflow => simp [mulWord, Res.toWord, Res.bind₂, BitVec.ult]
  | divByZero => simp [mulWord, Res.toWord, Res.bind₂, BitVec.ult]
  | ok a =>
    have hx : a.Valid := hx
    have ha := valid_not_exceptional hx
    have ha' : ¬ 2147483647 < a.toWord.toNat := by simpa [BitVec.ult] using ha
    cases y with
    | overflow => simp [mulWord, Res.toWord, Res.bind₂, ha', BitVec.ult]
    | underflow => simp [mulWord, Res.toWord, Res.bind₂, ha', BitVec.ult]
    | divByZero => simp [mulWord, Res.toWord, Res.bind₂, ha', BitVec.ult]
    | ok b =>
      have hy : b.Valid := hy
      have hb := valid_not_exceptional hy
      show mulWord a.toWord b.toWord = (mul a b).toWord
      rw [mulWord, if_neg ha, if_neg hb]
      cases a with
      | zero => cases b <;> simp [Val.toWord, mul, Res.toWord]
      | nz sa ea =>
        have fa := nz_fields hx
        rw [if_neg (by simpa using fa.2.2.2)]
        cases b with
        | zero => simp [Val.toWord, mul, Res.toWord]
        | nz sb eb =>
          have fb := nz_fields hy
          rw [if_neg (by simpa using fb.2.2.2)]
          have hs := signWord_toNat hx hy
          simp only [Val.Valid, eMax] at hx hy
          exact fitWord_spec _ _ _ _ (by omega) (by
            rw [BitVec.toNat_add, fa.1, fb.1]; omega) hs

/-- `divWord` on the words of two valid results is the word of the model's quotient. -/
theorem divWord_spec (x y : Res) (hx : x.Valid) (hy : y.Valid) :
    divWord x.toWord y.toWord = (Res.bind₂ div x y).toWord := by
  cases x with
  | overflow => simp [divWord, Res.toWord, Res.bind₂, BitVec.ult]
  | underflow => simp [divWord, Res.toWord, Res.bind₂, BitVec.ult]
  | divByZero => simp [divWord, Res.toWord, Res.bind₂, BitVec.ult]
  | ok a =>
    have hx : a.Valid := hx
    have ha := valid_not_exceptional hx
    have ha' : ¬ 2147483647 < a.toWord.toNat := by simpa [BitVec.ult] using ha
    cases y with
    | overflow => simp [divWord, Res.toWord, Res.bind₂, ha', BitVec.ult]
    | underflow => simp [divWord, Res.toWord, Res.bind₂, ha', BitVec.ult]
    | divByZero => simp [divWord, Res.toWord, Res.bind₂, ha', BitVec.ult]
    | ok b =>
      have hy : b.Valid := hy
      have hb := valid_not_exceptional hy
      show divWord a.toWord b.toWord = (div a b).toWord
      rw [divWord, if_neg ha, if_neg hb]
      cases b with
      | zero => cases a <;> simp [Val.toWord, div, Res.toWord]
      | nz sb eb =>
        have fb := nz_fields hy
        rw [if_neg (by simpa using fb.2.2.2)]
        cases a with
        | zero => simp [Val.toWord, div, Res.toWord]
        | nz sa ea =>
          have fa := nz_fields hx
          rw [if_neg (by simpa using fa.2.2.2)]
          have hs := signWord_toNat hx hy
          simp only [Val.Valid, eMax] at hx hy
          have c : (65537 : BitVec 32).toNat = 65537 := rfl
          have c4 : (2 : Nat) ^ 32 = 4294967296 := rfl
          exact fitWord_spec _ _ _ _ (by omega) (by
            rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_not, fa.1, fb.1, c, c4]
            omega) hs

/-- On the words of two valid results, `lns_mul` returns the word of the model's product:
the first exceptional operand, or the product of the values with its own exceptional cases. -/
theorem lnsMul_spec (x y : Res) (hx : x.Valid) (hy : y.Valid) :
    lnsMul.eval [x.toWord, y.toWord] = some (Res.bind₂ mul x y).toWord := by
  rw [lnsMul_eval, mulWord_spec x y hx hy]

/-- On the words of two valid results, `lns_div` returns the word of the model's quotient. -/
theorem lnsDiv_spec (x y : Res) (hx : x.Valid) (hy : y.Valid) :
    lnsDiv.eval [x.toWord, y.toWord] = some (Res.bind₂ div x y).toWord := by
  rw [lnsDiv_eval, divWord_spec x y hx hy]

/-! ## Rust and WGSL -/

/-- Rust and WGSL ASTs of a program, from the checked lowerings. -/
def rustOf (name : String) (p : Program) : Rust.U32FnDef := p.toRust name
def wgslOf (name : String) (p : Program) : Wgsl.U32FnDef := p.toWgsl name

/-- For a checked program, the Rust AST returns what the program returns on every list of
arguments (`Ir.Program.toRust?_eval`). -/
theorem rust_eval (name : String) (p : Program) (h : p.checked = true) (args : List (BitVec 32)) :
    (rustOf name p).eval args = p.eval args :=
  p.toRust?_eval name _ (by unfold Program.toRust?; rw [if_pos h]; rfl) args

/-- The same for the WGSL AST (`Ir.Program.toWgsl?_eval`). -/
theorem wgsl_eval (name : String) (p : Program) (h : p.checked = true) (args : List (BitVec 32)) :
    (wgslOf name p).eval args = p.eval args :=
  p.toWgsl?_eval name _ (by unfold Program.toWgsl?; rw [if_pos h]; rfl) args

/-- No `+` or `*` of the WGSL AST of a checked program is a const-expression. -/
theorem wgsl_noConstArith (name : String) (p : Program) (h : p.checked = true) :
    (wgslOf name p).noConstArith = true :=
  p.toWgsl?_noConstArith name _ (by unfold Program.toWgsl?; rw [if_pos h]; rfl)

/-- The functions, by name. -/
def kernelFns : List (String × Program) := [("lns_mul", lnsMul), ("lns_div", lnsDiv)]

end LogDomain
