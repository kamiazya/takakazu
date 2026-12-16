import Probe.Go.Checked

/-!
# Models 1 and 2 in the shared IR, and the controls that the Lean side decides

* Model 1, `xorshift`: Marsaglia's 32-bit xorshift step `x ^= x << 13; x ^= x >> 17;
  x ^= x << 5` (wrapping shifts and xor).
* Model 2: the IR has no declared failure (`docs/compiler-architecture-inventory.md`: "declared
  failure ... not in the IR"). The pre-registered model 2 ("checked u32 addition, which returns a
  declared failure") therefore has no IR program. What the IR can express is the existing
  encoding of a checked sum as words, `[value, ok]` (`addWords`: `ok = 1` when `a + b` does not
  wrap); it is lowered here, but it is not a declared failure.

Controls decided in Lean (kernel evaluation, `decide`; no `native_decide`):

* control 3: a constant shift of `40` (`xorshift40`) and a shift by a parameter (`shiftByVar`)
  are refused with `precondition`; the Go semantics would give `x << 40 = 0`
  (`go_shift40_zero`), which is documented, not used.
* control 5: `a / d` with a parameter divisor (`divPlain`) is refused with `precondition`.
* control 6: a rotation (`rotProg`) and a loop (`loopProg`) are refused with `capability`.
-/

namespace Probe.Go

open Evidentc Evidentc.Transform

def xorshift : Ir.Program :=
  ⟨["x"], [.decl "a" (.xor (.var "x") (.shl (.var "x") 13)),
           .decl "b" (.xor (.var "a") (.shr (.var "a") 17))],
   .xor (.var "b") (.shl (.var "b") 5)⟩

def addWords : Ir.ArrayProgram :=
  ⟨["a", "b"], [.decl "s" (.add (.var "a") (.var "b"))],
   [.var "s", .select .lt (.var "s") (.var "a") (.lit 0) (.lit 1)]⟩

/-- The kind of a refusal, if any. -/
def refusalKind {α : Type} : Except (Refusal.Kind × String) α → Option Refusal.Kind
  | .error (k, _) => some k
  | .ok _ => none

theorem xorshift_checked : xorshift.checked = true := by decide +kernel
theorem xorshift_goOk : goOk xorshift = true := by decide +kernel
theorem addWords_checked : addWords.checked = true := by decide +kernel
theorem addWords_goOk : goOkArray addWords = true := by decide +kernel

theorem xorshift_accepted : refusalKind (toGoE? "xorshift" xorshift) = none := by decide +kernel
theorem addWords_accepted : refusalKind (toGoArrayE? "addWords" addWords) = none := by
  decide +kernel

/-- The emitted Go function for model 1 returns what the IR returns, on every input. -/
theorem xorshift_go_eval (args : List (BitVec 32)) :
    (toGo "xorshift" xorshift).eval args = xorshift.eval args :=
  toGo_eval _ _ xorshift_checked xorshift_goOk args

theorem addWords_go_eval (args : List (BitVec 32)) :
    (toGoArray "addWords" addWords).eval args = addWords.eval args :=
  toGoArray_eval _ _ addWords_checked addWords_goOk args

/-! ## Control 3: shift counts of 32 or more -/

def xorshift40 : Ir.Program :=
  ⟨["x"], [], .xor (.var "x") (.shl (.var "x") 40)⟩

def shiftByVar : Ir.Program :=
  ⟨["x", "k"], [], .shlBy (.var "x") (.var "k")⟩

theorem xorshift40_refused : refusalKind (toGoE? "f" xorshift40) = some .precondition := by
  decide +kernel
theorem shiftByVar_refused : refusalKind (toGoE? "f" shiftByVar) = some .precondition := by
  decide +kernel

/-- In the Go semantics (and in the IR's `BitVec` semantics), `x << 40` is `0`: Go defines it,
where Rust and WGSL do not. Documented; the IR's check still refuses it. -/
theorem go_shift40_zero (v : BitVec 32) :
    (Expr.shlK (.var "x") 40).eval [("x", false, v)] = some 0 := by
  simp [Expr.eval, Ir.Env.lookup]

/-! ## Control 5: division by an unrefined divisor -/

def divPlain : Ir.Program := ⟨["a", "d"], [], .div (.var "a") (.var "d")⟩

theorem divPlain_refused : refusalKind (toGoE? "f" divPlain) = some .precondition := by
  decide +kernel

/-! ## Control 6: unsupported capability -/

def rotProg : Ir.Program := ⟨["x"], [], .rotl (.var "x") 7⟩

def loopProg : Ir.Program :=
  ⟨["x"], [.decl "s" (.var "x"), .loop "_i" 3 [.assign "s" (.add (.var "s") (.var "x"))]],
   .var "s"⟩

theorem rotProg_capability : refusalKind (toGoE? "f" rotProg) = some .capability := by
  decide +kernel
theorem loopProg_capability : refusalKind (toGoE? "f" loopProg) = some .capability := by
  decide +kernel
/-- The rotation itself is checked: the refusal is the Go lowering's, not the IR's. -/
theorem rotProg_checked : rotProg.checked = true := by decide +kernel

end Probe.Go
