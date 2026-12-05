import FailureExecution.Certify
import FailureOutcomes.Examples

/-!
# Representative kernels

Each kernel is a program of the language with its host precondition. The acceptance theorems
(`*_accepts`) are decided by the kernel (`decide`). Three kernels are certified end to end
against the declarations of failure-outcomes over the whole `u32` input space (`*_realizes`):
checked division (`divDecl`), clamp with invalid bounds (`clampDecl`) and checked addition
(`addDecl`). The outcome function of each program is proven equal to the phase-1
implementation, so phase-1's `Certified` theorem carries over. An indexed read with a bounds
check is certified against a declaration of this module (`getDecl`) whose input space is the
arrays with a `u32` length, the host precondition of reading `len`.

The other kernels are accepted and run on sample inputs: a counted loop over an array, a budget
loop that ends with a declared resource failure, the lazy conditional that guards a division,
and the eager `select` made safe by substituting a non-zero divisor (`select(b == 0, 1, b)`).
-/

namespace FailureExecutionKernels.Kernels

open Evidentc Evidentc.Outcomes FailureOutcomes FailureExecution

/-- Two `u32` arguments. -/
def enc2 (x : U32 × U32) : Input := ⟨[x.1, x.2], []⟩

/-- Three `u32` arguments. -/
def enc3 (x : U32 × U32 × U32) : Input := ⟨[x.1, x.2.1, x.2.2], []⟩

/-- The first payload word. -/
def dec1 (l : List U32) : U32 := l.headD 0

/-- The first two payload words. -/
def dec2 (l : List U32) : U32 × U32 := (l.headD 0, (l.drop 1).headD 0)

/-! ## Checked division: a guard, then the division -/

def divProg : Program where
  params := ["a", "b"]
  arrays := []
  body := [.cond .eq (.var "b") (.lit 0) [.fail "zeroDivisor" [.var "a"]] []]
  result := .div (.var "a") (.var "b")

def pre2 : List Fact := [.init "a", .init "b"]

theorem div_accepts : divProg.accepts pre2 = true := by decide

theorem host2 (p : Program) (hp : p.params = ["a", "b"]) (x : U32 × U32) :
    Inv pre2 (p.init (enc2 x)) := by
  intro f hf
  simp only [pre2, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> simp [Fact.Holds, Program.init, hp, enc2, look]

theorem div_outcome (a b : U32) :
    decodeOut dec1 (divProg.outcome (enc2 (a, b))) = Examples.divImpl (a, b) := by
  by_cases hb : b = 0
  · subst hb
    simp [Program.outcome, Program.run, Program.bound, divProg, exec, step, enc2, Program.init,
      Ex.eval, Next.of, look, costL, costSt, Ex.evalAll, bind, Except.bind, pure, Except.pure,
      Ir.CmpOp.apply, decodeOut, dec1, Examples.divImpl]
  · have hb' : ¬ b = 0#32 := hb
    simp [Program.outcome, Program.run, Program.bound, divProg, exec, step, enc2, Program.init,
      Ex.eval, Next.of, look, costL, costSt, Ex.evalAll, bind, Except.bind, pure, Except.pure,
      Ir.CmpOp.apply, decodeOut, dec1, Examples.divImpl, hb', Examples.eval_div]

theorem div_realizes : Realizes Examples.divReq Examples.divDecl divProg pre2 enc2 dec1 := by
  refine ⟨div_accepts, fun x _ => host2 divProg rfl x, ?_⟩
  have : (fun x => decodeOut dec1 (divProg.outcome (enc2 x))) = Examples.divImpl :=
    funext fun x => div_outcome x.1 x.2
  rw [this]
  exact Examples.div_certified

/-! ## Clamp: invalid bounds are a declared failure, the value is chosen lazily -/

def clampValue : Ex :=
  .ite .lt (.var "hi") (.var "x") (.var "hi") (.ite .lt (.var "x") (.var "lo") (.var "lo") (.var "x"))

def clampProg : Program where
  params := ["x", "lo", "hi"]
  arrays := []
  body := [.cond .lt (.var "hi") (.var "lo") [.fail "invalidBounds" [.var "lo", .var "hi"]] []]
  result := clampValue

def pre3 : List Fact := [.init "x", .init "lo", .init "hi"]

theorem clamp_accepts : clampProg.accepts pre3 = true := by decide

theorem host3 (p : Program) (hp : p.params = ["x", "lo", "hi"]) (x : U32 × U32 × U32) :
    Inv pre3 (p.init (enc3 x)) := by
  intro f hf
  simp only [pre3, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> simp [Fact.Holds, Program.init, hp, enc3, look]

theorem clamp_outcome (x lo hi : U32) :
    decodeOut dec2 (clampProg.outcome (enc3 (x, lo, hi))) = Examples.clampImpl (x, lo, hi) := by
  cases h : hi.ult lo <;>
    simp [Program.outcome, Program.run, Program.bound, clampProg, clampValue, exec, step, enc3,
      Program.init, Ex.eval, Next.of, look, costL, costSt, Ex.evalAll, bind, Except.bind, pure,
      Except.pure, Ir.CmpOp.apply, decodeOut, dec2, Examples.clampImpl, Examples.eval_clamp, h]
  · cases h1 : hi.ult x <;> cases h2 : x.ult lo <;> simp [h1, h2]

theorem clamp_realizes :
    Realizes Examples.clampReq Examples.clampDecl clampProg pre3 enc3 dec2 := by
  refine ⟨clamp_accepts, fun x _ => host3 clampProg rfl x, ?_⟩
  have : (fun x => decodeOut dec2 (clampProg.outcome (enc3 x))) = Examples.clampImpl :=
    funext fun x => clamp_outcome x.1 x.2.1 x.2.2
  rw [this]
  exact Examples.clamp_certified

/-! ## Checked addition: the carry test `a + b < a` (wrapping) establishes that the sum fits -/

def addProg : Program where
  params := ["a", "b"]
  arrays := []
  body := [.cond .lt (.add (.var "a") (.var "b")) (.var "a") [.fail "overflow" [.var "a", .var "b"]] []]
  result := .addC (.var "a") (.var "b")

theorem add_accepts : addProg.accepts pre2 = true := by decide

theorem ovf_carry (a b : U32) : (a + b).ult a = decide (2 ^ 32 ≤ a.toNat + b.toNat) := by
  rw [ult_eq, BitVec.toNat_add]
  have hb := b.isLt
  have ha := a.isLt
  simp only [decide_eq_decide]
  omega

theorem add_outcome (a b : U32) :
    decodeOut dec2 (addProg.outcome (enc2 (a, b))) = Examples.addImpl (a, b) := by
  by_cases ho : 2 ^ 32 ≤ a.toNat + b.toNat
  · have hc : (a + b).ult a = true := by rw [ovf_carry]; exact decide_eq_true ho
    simp [Program.outcome, Program.run, Program.bound, addProg, exec, step, enc2,
      Program.init, Ex.eval, Next.of, look, costL, costSt, Ex.evalAll, bind, Except.bind, pure,
      Except.pure, Ir.CmpOp.apply, decodeOut, dec2, Examples.addImpl, Examples.eval_add,
      Examples.eval_carry, hc]
  · have hc : (a + b).ult a = false := by rw [ovf_carry]; exact decide_eq_false ho
    have ho' : a.toNat + b.toNat < 4294967296 := Nat.lt_of_not_le ho
    simp [Program.outcome, Program.run, Program.bound, addProg, exec, step, enc2,
      Program.init, Ex.eval, Next.of, look, costL, costSt, bind, Except.bind, pure,
      Except.pure, Ir.CmpOp.apply, ho', decodeOut, Examples.addImpl, Examples.eval_add,
      Examples.eval_carry, hc]

theorem add_realizes : Realizes Examples.addReq Examples.addDecl addProg pre2 enc2 dec2 := by
  refine ⟨add_accepts, fun x _ => host2 addProg rfl x, ?_⟩
  have : (fun x => decodeOut dec2 (addProg.outcome (enc2 x))) = Examples.addImpl :=
    funext fun x => add_outcome x.1 x.2
  rw [this]
  exact Examples.add_certified

/-! ## Indexed read with a bounds check -/

/-- A read of word `i`: out of bounds is a declared failure with the index as payload. The
declared inputs are the arrays with a `u32` length (`len` is a `u32`). -/
def getDecl : Decl (List U32 × U32) U32 U32 where
  space := fun x => decide (x.1.length < 2 ^ 32)
  failures := [⟨"outOfBounds", .mathematical, fun x => decide (x.1.length ≤ x.2.toNat),
    fun x => x.2, ([7], 1)⟩]
  success := fun x v => decide (x.1[x.2.toNat]? = some v)
  successWitness := some (([7, 8], 1), 8)

def getReq : Requirement (List U32 × U32) :=
  ⟨fun x => decide (x.1.length < 2 ^ 32), [("outOfBounds", .mathematical)], true⟩

def getProg : Program where
  params := ["i"]
  arrays := ["xs"]
  body := [.cond .lt (.var "i") (.len "xs") [] [.fail "outOfBounds" [.var "i"]]]
  result := .load "xs" (.var "i")

def preGet : List Fact := [.init "i", .arr "xs" 0]

def encGet (x : List U32 × U32) : Input := ⟨[x.2], [x.1]⟩

theorem get_accepts : getProg.accepts preGet = true := by decide

theorem get_host (x : List U32 × U32) (hx : getDecl.space x = true) :
    Inv preGet (getProg.init (encGet x)) := by
  simp only [getDecl, decide_eq_true_eq] at hx
  intro f hf
  simp only [preGet, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> simp [Fact.Holds, Program.init, getProg, encGet, look, lenOf, hx]

theorem get_checkAt (x : List U32 × U32) :
    checkAt getReq getDecl (fun x => decodeOut dec1 (getProg.outcome (encGet x))) x = true := by
  obtain ⟨xs, i⟩ := x
  by_cases hs : xs.length < 2 ^ 32
  · have hlt : i.ult (BitVec.ofNat 32 xs.length) = decide (i.toNat < xs.length) := by
      rw [ult_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
    by_cases hi : i.toNat < xs.length
    · simp [checkAt, getReq, getDecl, Decl.expected, firstCase, Program.outcome, Program.run,
        Program.bound, getProg, exec, step, encGet, Program.init, Ex.eval, Next.of, look,
        costL, costSt, bind, Except.bind, pure, Except.pure, Ir.CmpOp.apply, decodeOut, hs, hlt,
        hi, Oob.load, Policy.strict, Nat.not_le.2 hi]
    · simp [checkAt, getReq, getDecl, Decl.expected, firstCase, Program.outcome, Program.run,
        Program.bound, getProg, exec, step, encGet, Program.init, Ex.eval, Next.of, look,
        costL, costSt, Ex.evalAll, bind, Except.bind, pure, Except.pure, Ir.CmpOp.apply,
        decodeOut, dec1, hs, hlt, hi, Nat.not_lt.1 hi]
  · simp [checkAt, getReq, getDecl, hs]

theorem getDecl_justified : getDecl.Justified := by
  intro x _ he v
  obtain ⟨xs, i⟩ := x
  by_cases hi : xs.length ≤ i.toNat
  · simp [getDecl, List.getElem?_eq_none hi]
  · simp [Decl.expected, getDecl, firstCase, hi] at he

theorem get_realizes : Realizes getReq getDecl getProg preGet encGet dec1 :=
  realizes_of_check get_accepts get_host (by decide) get_checkAt getDecl_justified

/-! ## A counted loop over an array -/

/-- The sum, wrapping, of the four words of `xs`. The counter `i < 4` and the host precondition
that `xs` has at least four words make every read in range. -/
def sumProg : Program where
  params := []
  arrays := ["xs"]
  body := [.set "acc" (.lit 0),
    .loop "i" 0 4 [.set "acc" (.add (.var "acc") (.load "xs" (.var "i")))]]
  result := .var "acc"

def preSum : List Fact := [.arr "xs" 4]

theorem sum_accepts : sumProg.accepts preSum = true := by decide

theorem sum_bound : sumProg.bound = 11 := by decide

theorem sum_host (xs : List U32) (h4 : 4 ≤ xs.length) (h32 : xs.length < 2 ^ 32) :
    Inv preSum (sumProg.init ⟨[], [xs]⟩) := by
  intro f hf
  simp only [preSum, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  exact ⟨xs.length, by simp [lenOf, sumProg, Program.init, look], h4, h32⟩

/-- Every array of at least four words (and a `u32` length): one outcome under every policy and
every fuel at least the bound. -/
theorem sum_returns (xs : List U32) (h4 : 4 ≤ xs.length) (h32 : xs.length < 2 ^ 32) :
    ∃ o, ∀ pol n, sumProg.bound ≤ n → sumProg.run pol n ⟨[], [xs]⟩ = .ok o :=
  accepts_returns sum_accepts _ (sum_host xs h4 h32)

theorem sum_sample : sumProg.run Policy.strict 11 ⟨[], [[1, 2, 3, 4]]⟩ = .ok (.ok 10) := by rfl

/-! ## A budget loop: a modelled, handled resource failure -/

/-- Halve `n` while it is positive, at most four times; then `budgetSpent`. -/
def halveProg : Program where
  params := ["x"]
  arrays := []
  body := [.set "n" (.var "x"),
    .budget .lt (.lit 0) (.var "n") 4 "budgetSpent" [.set "n" (.div (.var "n") (.lit 2))]]
  result := .var "n"

def preX : List Fact := [.init "x"]

theorem halve_accepts : halveProg.accepts preX = true := by decide

theorem halve_spent : halveProg.run Policy.strict halveProg.bound ⟨[100], []⟩ =
    .ok (.err "budgetSpent" []) := by rfl

theorem halve_done : halveProg.run Policy.strict halveProg.bound ⟨[8], []⟩ = .ok (.ok 0) := by rfl

/-! ## Selection: lazy, and eager with a substituted divisor -/

/-- Rust's `if b == 0 { 0 } else { a / b }`: only the chosen value is evaluated. -/
def lazyProg : Program where
  params := ["a", "b"]
  arrays := []
  body := []
  result := .ite .eq (.var "b") (.lit 0) (.lit 0) (.div (.var "a") (.var "b"))

theorem lazy_accepts : lazyProg.accepts pre2 = true := by decide

/-- The divisor of the eager form, made non-zero: `select(b == 0, 1, b)`. -/
def safeDivisor : Ex := .select .eq (.var "b") (.lit 0) (.lit 1) (.var "b")

/-- WGSL's `select(a / select(b, 1u, b == 0u), 0u, b == 0u)`: every operand is evaluated, and the
division is defined at every input. -/
def substProg : Program where
  params := ["a", "b"]
  arrays := []
  body := []
  result := .select .eq (.var "b") (.lit 0) (.lit 0) (.div (.var "a") safeDivisor)

theorem subst_accepts : substProg.accepts pre2 = true := by decide

theorem subst_zero : substProg.run Policy.strict substProg.bound (enc2 (5, 0)) = .ok (.ok 0) := by
  rfl

end FailureExecutionKernels.Kernels
