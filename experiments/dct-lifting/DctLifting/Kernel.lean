import DctLifting.Word
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The 8-sample reversible 5/3 kernel in the evidentc IR

Two programs over eight `u32` words, the two's complement bits of `i32` samples:

* `lift53_fwd`: the samples `x0, ..., x7` to the coefficients `s0, s1, s2, s3, d0, d1, d2, d3`
  of one level of the reversible 5/3 transform with the symmetric extension;
* `lift53_inv`: the coefficients back to the samples.

The IR has no arithmetic shift, so the floor of `t / 2^k` is written as `((t + 2^31) >> k) + (2^32 - 2^(31-k))` (`wAsr1_toInt`, `wAsr2_toInt`:
adding `2^31` makes the word of an `i32` its unsigned order, the logical shift is then the
floor, and the last term removes the shifted bias). `a - b` is written `a + ~b + 1` (`wsub`),
the form that the lemmas of `Word.lean` are about, although the IR also has a wrapping `-`.

`fwdProgram_eval` and `invProgram_eval` prove that the programs compute the transform on words
(`wfwd53`, `winv53`) on all words, so that `inv_fwd_words` (perfect reconstruction on every
eight words, wrapped or not) and `fwdProgram_int` (the integer coefficients of the model, for
samples of magnitude at most `2^29 - 1`) hold for them; the lowering theorems of evidentc carry
the statements to the Rust and WGSL ASTs.
-/

namespace DctLifting

open Evidentc Evidentc.Ir

private def v (n : String) : Expr := .var n

/-- `⌊t / 2⌋` of the `i32` in the word `t`. -/
def eAsr1 (t : Expr) : Expr := .add (.shr (.add t (.lit 0x80000000#32)) 1) (.lit 0xC0000000#32)

/-- `⌊t / 4⌋` of the `i32` in the word `t`. -/
def eAsr2 (t : Expr) : Expr := .add (.shr (.add t (.lit 0x80000000#32)) 2) (.lit 0xE0000000#32)

def eHalf (a c : Expr) : Expr := eAsr1 (.add a c)
def eQuarter (a b : Expr) : Expr := eAsr2 (.add (.add a b) (.lit 2#32))

/-- `a - b`, as `a + ~b + 1`. -/
def eSub (a b : Expr) : Expr := .add (.add a (.not b)) (.lit 1#32)

/-- The forward transform of eight samples. -/
def fwdProgram : ArrayProgram where
  params := ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
  body := [
    .decl "d0" (eSub (v "x1") (eHalf (v "x0") (v "x2"))),
    .decl "d1" (eSub (v "x3") (eHalf (v "x2") (v "x4"))),
    .decl "d2" (eSub (v "x5") (eHalf (v "x4") (v "x6"))),
    .decl "d3" (eSub (v "x7") (eHalf (v "x6") (v "x6")))]
  results := [
    .add (v "x0") (eQuarter (v "d0") (v "d0")),
    .add (v "x2") (eQuarter (v "d0") (v "d1")),
    .add (v "x4") (eQuarter (v "d1") (v "d2")),
    .add (v "x6") (eQuarter (v "d2") (v "d3")),
    v "d0", v "d1", v "d2", v "d3"]

/-- The inverse transform of eight coefficients. -/
def invProgram : ArrayProgram where
  params := ["s0", "s1", "s2", "s3", "d0", "d1", "d2", "d3"]
  body := [
    .decl "x0" (eSub (v "s0") (eQuarter (v "d0") (v "d0"))),
    .decl "x2" (eSub (v "s1") (eQuarter (v "d0") (v "d1"))),
    .decl "x4" (eSub (v "s2") (eQuarter (v "d1") (v "d2"))),
    .decl "x6" (eSub (v "s3") (eQuarter (v "d2") (v "d3")))]
  results := [
    v "x0", .add (v "d0") (eHalf (v "x0") (v "x2")),
    v "x2", .add (v "d1") (eHalf (v "x2") (v "x4")),
    v "x4", .add (v "d2") (eHalf (v "x4") (v "x6")),
    v "x6", .add (v "d3") (eHalf (v "x6") (v "x6"))]

theorem programs_checked : fwdProgram.checked = true ∧ invProgram.checked = true := by
  decide

/-- The transform on words of eight samples, written out. -/
theorem wfwd53_eight (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32) :
    wfwd53 [x0, x2, x4, x6] [x1, x3, x5, x7] =
      ([x0 + wquarter (wsub x1 (whalf x0 x2)) (wsub x1 (whalf x0 x2)),
        x2 + wquarter (wsub x1 (whalf x0 x2)) (wsub x3 (whalf x2 x4)),
        x4 + wquarter (wsub x3 (whalf x2 x4)) (wsub x5 (whalf x4 x6)),
        x6 + wquarter (wsub x5 (whalf x4 x6)) (wsub x7 (whalf x6 x6))],
       [wsub x1 (whalf x0 x2), wsub x3 (whalf x2 x4), wsub x5 (whalf x4 x6), wsub x7 (whalf x6 x6)]) := rfl

theorem winv53_eight (s0 s1 s2 s3 d0 d1 d2 d3 : BitVec 32) :
    winv53 [s0, s1, s2, s3] [d0, d1, d2, d3] =
      ([wsub s0 (wquarter d0 d0), wsub s1 (wquarter d0 d1), wsub s2 (wquarter d1 d2), wsub s3 (wquarter d2 d3)],
       [d0 + whalf (wsub s0 (wquarter d0 d0)) (wsub s1 (wquarter d0 d1)),
        d1 + whalf (wsub s1 (wquarter d0 d1)) (wsub s2 (wquarter d1 d2)),
        d2 + whalf (wsub s2 (wquarter d1 d2)) (wsub s3 (wquarter d2 d3)),
        d3 + whalf (wsub s3 (wquarter d2 d3)) (wsub s3 (wquarter d2 d3))]) := rfl

/-- `lift53_fwd` returns the low-pass words, then the high-pass words, of the transform on
words, on every eight words. -/
theorem fwdProgram_eval (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32) :
    fwdProgram.eval [x0, x1, x2, x3, x4, x5, x6, x7] =
      some ((wfwd53 [x0, x2, x4, x6] [x1, x3, x5, x7]).1 ++
        (wfwd53 [x0, x2, x4, x6] [x1, x3, x5, x7]).2) := by
  have hp : fwdProgram.params.Nodup ∧
      [x0, x1, x2, x3, x4, x5, x6, x7].length = fwdProgram.params.length := ⟨by decide, rfl⟩
  rw [ArrayProgram.eval, if_pos hp]
  rfl

/-- `lift53_inv` returns the samples of the inverse transform on words, interleaved. -/
theorem invProgram_eval (s0 s1 s2 s3 d0 d1 d2 d3 : BitVec 32) :
    invProgram.eval [s0, s1, s2, s3, d0, d1, d2, d3] =
      some (merge (winv53 [s0, s1, s2, s3] [d0, d1, d2, d3]).1
        (winv53 [s0, s1, s2, s3] [d0, d1, d2, d3]).2) := by
  have hp : invProgram.params.Nodup ∧
      [s0, s1, s2, s3, d0, d1, d2, d3].length = invProgram.params.length := ⟨by decide, rfl⟩
  rw [ArrayProgram.eval, if_pos hp]
  rfl

/-- Perfect reconstruction of the programs on every eight words, whether or not an operation
wraps. -/
theorem inv_fwd_words (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32) :
    (fwdProgram.eval [x0, x1, x2, x3, x4, x5, x6, x7]).bind invProgram.eval =
      some [x0, x1, x2, x3, x4, x5, x6, x7] := by
  obtain ⟨s0, s1, s2, s3, d0, d1, d2, d3, hw⟩ :
      ∃ s0 s1 s2 s3 d0 d1 d2 d3, wfwd53 [x0, x2, x4, x6] [x1, x3, x5, x7] =
        ([s0, s1, s2, s3], [d0, d1, d2, d3]) := ⟨_, _, _, _, _, _, _, _, wfwd53_eight ..⟩
  have h := winv53_wfwd53 [x0, x2, x4, x6] [x1, x3, x5, x7]
  rw [hw] at h
  have e₁ : ∀ l, (some l).bind invProgram.eval = invProgram.eval l := fun _ => rfl
  have e₂ : ([s0, s1, s2, s3], [d0, d1, d2, d3]).1 ++ ([s0, s1, s2, s3], [d0, d1, d2, d3]).2 =
      [s0, s1, s2, s3, d0, d1, d2, d3] := rfl
  rw [fwdProgram_eval, hw, e₁, e₂, invProgram_eval, h]
  rfl

/-- No overflow: on the words of eight integers of magnitude at most `2^29 - 1`, `lift53_fwd`
returns, read as `i32`, the coefficients of the integer model: the low-pass coefficients, then
the high-pass coefficients, of `analysis53`. -/
theorem fwdProgram_int (x0 x1 x2 x3 x4 x5 x6 x7 : Int)
    (h : ∀ a ∈ [x0, x1, x2, x3, x4, x5, x6, x7], a.natAbs ≤ 2 ^ 29 - 1) :
    (fwdProgram.eval ([x0, x1, x2, x3, x4, x5, x6, x7].map (BitVec.ofInt 32))).map
        (·.map BitVec.toInt) =
      some ((analysis53 [x0, x1, x2, x3, x4, x5, x6, x7]).1 ++
        (analysis53 [x0, x1, x2, x3, x4, x5, x6, x7]).2) := by
  have hs : ∀ a ∈ [x0, x2, x4, x6], a.natAbs ≤ 2 ^ 29 - 1 := fun a ha => h a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; omega)
  have hd : ∀ a ∈ [x1, x3, x5, x7], a.natAbs ≤ 2 ^ 29 - 1 := fun a ha => h a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; omega)
  have e := wfwd53_toInt [x0, x2, x4, x6] [x1, x3, x5, x7] hs hd
  simp only [List.map_cons, List.map_nil] at e ⊢
  rw [fwdProgram_eval, Option.map_some', List.map_append]
  show _ = some ((fwd53 [x0, x2, x4, x6] [x1, x3, x5, x7]).1 ++ (fwd53 [x0, x2, x4, x6] [x1, x3, x5, x7]).2)
  rw [← e]

/-! ## Rust and WGSL -/

def fwdName : String := "lift53_fwd"
def invName : String := "lift53_inv"

def fwdRust : Rust.ArrayFnDef := fwdProgram.toRust fwdName
def invRust : Rust.ArrayFnDef := invProgram.toRust invName
def fwdWgsl : Wgsl.ArrayFnDef := fwdProgram.toWgsl fwdName
def invWgsl : Wgsl.ArrayFnDef := invProgram.toWgsl invName

/-- The Rust ASTs return what the programs return on every list of arguments. -/
theorem rust_eval (args : List (BitVec 32)) :
    fwdRust.eval args = fwdProgram.eval args ∧ invRust.eval args = invProgram.eval args :=
  ⟨fwdProgram.toRust_eval fwdName programs_checked.1 args,
    invProgram.toRust_eval invName programs_checked.2 args⟩

/-- The WGSL ASTs return what the programs return on every list of arguments. -/
theorem wgsl_eval (args : List (BitVec 32)) :
    fwdWgsl.eval args = fwdProgram.eval args ∧ invWgsl.eval args = invProgram.eval args :=
  ⟨fwdProgram.toWgsl_eval fwdName programs_checked.1 args,
    invProgram.toWgsl_eval invName programs_checked.2 args⟩

/-- No `+` or `*` of the WGSL functions is a const-expression. -/
theorem wgsl_noConstArith : fwdWgsl.noConstArith = true ∧ invWgsl.noConstArith = true :=
  ⟨fwdProgram.toWgsl_noConstArith fwdName programs_checked.1,
    invProgram.toWgsl_noConstArith invName programs_checked.2⟩

/-- Perfect reconstruction of the Rust functions on every eight words. -/
theorem rust_inv_fwd (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32) :
    (fwdRust.eval [x0, x1, x2, x3, x4, x5, x6, x7]).bind invRust.eval =
      some [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rw [(rust_eval _).1, ← inv_fwd_words]
  congr 1
  funext args
  exact (rust_eval args).2

/-- Perfect reconstruction of the WGSL functions on every eight words. -/
theorem wgsl_inv_fwd (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32) :
    (fwdWgsl.eval [x0, x1, x2, x3, x4, x5, x6, x7]).bind invWgsl.eval =
      some [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rw [(wgsl_eval _).1, ← inv_fwd_words]
  congr 1
  funext args
  exact (wgsl_eval args).2

end DctLifting
