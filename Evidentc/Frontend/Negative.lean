import Evidentc.Frontend.Reify
import Evidentc.Frontend.Translate

/-!
# Negative controls

1. **Wrong variable binding.** (a) `shadow` binds `x` again in a `let`; Lean reads it, and the
   model keeps both names, but the translation refuses it (`shadow_rejected`) instead of
   renaming. `scopeOuter`, written in the term language, reads the parameter `x` under a `let`
   named `x`; the program a translation without that refusal would give (`scopeOuterNaive`)
   reads the `let` instead, and returns another value (`scopeOuterNaive_refuted`). (b) The
   generated program of `sub2` has its parameters in the order of the definition
   (`sub2_program`). `sub2Swapped`, the program with its parameters exchanged, is written here
   by hand, not produced by the frontend: `sub2Swapped_refuted` refutes that hand-written
   program, showing that the order `sub2_program` fixes matters, and is not a check that the
   frontend performs.
2. **Scope and type mismatch.** (a) A variable outside its scope does not elaborate (the first
   `#guard_msgs`). (b) A parameter of type `Bool` is refused with its name (`typed`). (c) A
   `let` of type `Nat` is refused (`natLet`).
3. **Silently narrowed domain.** `shiftBy` shifts by a `BitVec 32` amount that the IR check
   cannot bound. It is translated as written, and the checked translation refuses it with the
   check's message (`shiftBy_refused`). The masked shift `masked`, which the check accepts
   (`masked_accepted`), returns another value on an amount of `32` (`masked_refuted`), so
   inserting the mask would narrow the domain of the model.
4. **Unsupported Lean terms.** A conditional (`cond`), a call of another function
   (`callsRotl`), a `let` inside an expression (`innerLet`) and a definition not written with
   its parameters (`pointFree`) are each refused with an error that names the term.
5. **No model without its theorem.** `addOdd` adds through an `Add` instance that subtracts;
   the reader takes the `+` for an addition, so the kernel rejects `addOddModel.denote_eq`, and
   the command leaves neither `addOddModel` nor `addOddModel.denote_eq` in the environment, nor
   a declaration range for either. The models that are accepted, and their theorems, have one.
6. **A literal whose compiled value is not its value.** A literal reaches the model only as the
   numeral of its value, obtained by reduction. An `opaque` constant inside a literal
   (`withOpaque`) and an `opaque` with a false `@[implemented_by]` (`withImplOpaque`) do not
   reduce, and each is refused with an error that names the literal; reading them as
   closed terms would emit their compiled values (the default `0` of an `opaque`, `9` for
   `eightImpl`), which no theorem is about. `withImpl` holds a definition with a false
   `@[implemented_by]`: its compiled value is `9` (the `#guard eightImpl == 9`), its value `8`;
   the model holds the numeral `8` (`withImpl_program`, and `modelNumerals` reads it as the
   numeral itself, not a term that reduces to it), and the emitted Rust adds `8u32` (a
   `#guard`). A plain numeral, a numeral as a `Nat.cast` and a closed sum under `BitVec.ofNat`
   are accepted as their numerals (`literals_program`, `modelNumerals`).
7. **The kind of a refusal and where the definition is.** Every refusal above is pinned with its
   kind (`capability`, `precondition` or `evidence`), its `expected:` line, the position of the
   name of the definition in this module, and the line that names the command (the error is
   reported at the name). The pins below add a model name that is taken and a name
   `M.denote_eq` that is taken (`precondition`, with the position of the declaration that has
   the name), a definition without a value and an `unsafe` definition (`precondition`), shift
   amounts that are not closed for `<<<` and for `>>>` and a rotation amount that is not closed
   (`capability`, each with its own way out), a definition of another module, whose result is a
   `String` (`capability`, at its position in that module), a definition added without a
   declaration range, and ones with a range copied from a definition of another module or of one
   here whose name ends the same way (`capability`, with the line that the range is not confirmed as
   its name here), a name with `«»` it does not need (at the name), and a negation
   (`capability`, with `0 - x` as the way out). Where the error is reported is checked by
   elaborating commands and reading the position of their messages: at the name of a definition
   of this module (also a name with characters of more than one byte, a `private` definition, a
   name written with `«»` and one written with `_root_.`), and at the command for a definition
   of another module,
   for one without a range, for ones with a copied range and for a model name that is taken. No
   position inside the definition is reported. The kernel's limits are told apart from a
   rejection by their messages (`isKernelLimit`, checked here on each). The `internal` refusals
   are not pinned: no definition that elaborates is known to make the reader meet a variable it
   did not bind, or make the kernel or the compiler reject the model value.
-/

namespace Evidentc.Frontend.Negative

open Evidentc

/-! ## 1. Wrong variable binding -/

/-- Binds `x` again. -/
def shadow (x : BitVec 32) : BitVec 32 :=
  let x := x + 1
  x * x

model_frontend shadowModel from shadow

/-- The translation refuses the name bound twice. -/
theorem shadow_rejected : shadowModel.toProgram = .error (boundTwiceMessage "x") := rfl

/-- Reads the parameter `x` (index `1`) under a `let` named `x` (index `0`). -/
def scopeOuter : Model :=
  { params := ["x"], body := .let_ "x" (.add (.var 0) (.lit 1)) (.ret (.var 1)) }

theorem scopeOuter_rejected : scopeOuter.toProgram = .error (boundTwiceMessage "x") := rfl

/-- What a translation without the refusal would give for `scopeOuter`. -/
def scopeOuterNaive : Ir.Program :=
  { params := ["x"], body := [.decl "x" (.add (.var "x") (.lit 1))], result := .var "x" }

/-- It reads the `let`, not the parameter: on `0` it returns `1`, the model `0`. -/
theorem scopeOuterNaive_refuted : scopeOuterNaive.eval [0] ≠ some (scopeOuter.denote [0]) := by
  decide

def sub2 (a b : BitVec 32) : BitVec 32 := a - b

model_frontend sub2Model from sub2

theorem sub2_program :
    sub2Model.toProgram = .ok { params := ["a", "b"], body := [], result := .sub (.var "a") (.var "b") } :=
  rfl

/-- The program of `sub2` with its parameters exchanged, written by hand (not generated). -/
def sub2Swapped : Ir.Program :=
  { params := ["b", "a"], body := [], result := .sub (.var "a") (.var "b") }

theorem sub2Swapped_refuted : sub2Swapped.eval [1, 0] ≠ some (sub2 1 0) := by decide

/-! ## 2. Scope and type mismatch -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  1 < 1
is false
-/
#guard_msgs in
example : Exp 1 := .var 1

def typed (x : BitVec 32) (b : Bool) : BitVec 32 := if b then x else 0

/--
error: model_frontend [capability]: the parameter b of Evidentc.Frontend.Negative.typed has type
  Bool
the fragment accepts parameters of type BitVec 32 only
expected: a parameter of type BitVec 32
Evidentc.Frontend.Negative.typed is defined at Evidentc.Frontend.Negative:123:4
refused by `model_frontend typedModel from typed` at 134:0
-/
#guard_msgs in
model_frontend typedModel from typed

def natLet (x : BitVec 32) : BitVec 32 :=
  let k : Nat := 3
  x <<< k

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.natLet, the let k has type
  Nat
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
expected: a let of type BitVec 32
Evidentc.Frontend.Negative.natLet is defined at Evidentc.Frontend.Negative:136:4
refused by `model_frontend natLetModel from natLet` at 149:0
-/
#guard_msgs in
model_frontend natLetModel from natLet

/-! ## 3. Silently narrowed domain -/

def shiftBy (x y : BitVec 32) : BitVec 32 := x <<< y

model_frontend shiftByModel from shiftBy

theorem shiftBy_program :
    shiftByModel.toProgram =
      .ok { params := ["x", "y"], body := [], result := .shlBy (.var "x") (.var "y") } :=
  rfl

/-- The checked translation refuses the shift with the check's message. -/
theorem shiftBy_refused : shiftByModel.toChecked = .error Ir.Program.uncheckedMessage :=
  Model.toChecked_of_not_checked shiftBy_program (by decide)

def masked (x y : BitVec 32) : BitVec 32 := x <<< (y &&& 31)

model_frontend maskedModel from masked

/-- The masked shift as the IR writes it. -/
def maskedProgram : Ir.Program :=
  { params := ["x", "y"], body := [], result := .shlBy (.var "x") (.and (.var "y") (.lit 31)) }

theorem masked_accepted : maskedModel.toChecked = .ok maskedProgram := rfl

/-- The mask changes the value: `1 <<< 32` is `0`, `1 <<< (32 &&& 31)` is `1`. -/
theorem masked_refuted : masked 1 32 ≠ shiftBy 1 32 := by decide

/-! ## 4. Unsupported Lean terms -/

def cond (x : BitVec 32) : BitVec 32 := if x < 5 then x else 0

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.cond, unsupported term
  if x < 5 then x else 0
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
expected: no conditional or match: the fragment has no form that chooses between values
Evidentc.Frontend.Negative.cond is defined at Evidentc.Frontend.Negative:181:4
refused by `model_frontend condModel from cond` at 192:0
-/
#guard_msgs in
model_frontend condModel from cond

/-- `rotl(x, k)` as in reference C code. -/
def rotl (x : BitVec 32) (k : Nat) : BitVec 32 := (x <<< k) ||| (x >>> (32 - k))

def callsRotl (x : BitVec 32) : BitVec 32 := rotl x 7

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.callsRotl, unsupported term
  rotl x 7
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
expected: the term written with the operations of the fragment; a call of Evidentc.Frontend.Negative.rotl is not unfolded, so write out its body
Evidentc.Frontend.Negative.callsRotl is defined at Evidentc.Frontend.Negative:197:4
refused by `model_frontend callsRotlModel from callsRotl` at 208:0
-/
#guard_msgs in
model_frontend callsRotlModel from callsRotl

def innerLet (x : BitVec 32) : BitVec 32 := (let y := x + 1; y) * 2

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.innerLet, a let inside an expression
  have y := x + 1;
  y
is not supported; bind it before the result
expected: the lets of the body before its result, as `let y := v; r`
Evidentc.Frontend.Negative.innerLet is defined at Evidentc.Frontend.Negative:210:4
refused by `model_frontend innerLetModel from innerLet` at 222:0
-/
#guard_msgs in
model_frontend innerLetModel from innerLet

def pointFree : BitVec 32 → BitVec 32 := BitVec.not

/--
error: model_frontend [capability]: the value of Evidentc.Frontend.Negative.pointFree is not written with its parameters, or its result
  BitVec 32 → BitVec 32
is not BitVec 32
expected: a value `fun x₁ … xₖ => body` whose body has type BitVec 32
Evidentc.Frontend.Negative.pointFree is defined at Evidentc.Frontend.Negative:224:4
refused by `model_frontend pointFreeModel from pointFree` at 235:0
-/
#guard_msgs in
model_frontend pointFreeModel from pointFree

/-! ## 5. No model without its theorem -/

@[instance_reducible] def SubAsAdd : Add (BitVec 32) := ⟨fun a b => a - b⟩

def addOdd (a b : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ SubAsAdd) a b

/--
error: model_frontend [evidence]: (kernel) declaration type mismatch, 'Evidentc.Frontend.Negative.addOddModel.denote_eq' has type
  ∀ (a b : BitVec 32), addOdd a b = addOdd a b
but it is expected to have type
  ∀ (a b : BitVec 32), addOddModel.denote [a, b] = addOdd a b
a known cause: an operation written with an instance that is not the standard one of BitVec 32, which the reader takes for the standard operation
Evidentc.Frontend.Negative.addOdd is defined at Evidentc.Frontend.Negative:241:4
refused by `model_frontend addOddModel from addOdd` at 253:0
-/
#guard_msgs in
model_frontend addOddModel from addOdd

run_meta do
  let env ← Lean.getEnv
  if env.contains `Evidentc.Frontend.Negative.addOddModel ||
      env.contains `Evidentc.Frontend.Negative.addOddModel.denote_eq then
    Lean.throwError "a failed model_frontend left a declaration behind"
  for name in [`addOddModel, `addOddModel.denote_eq] do
    if (← Lean.findDeclarationRangesCore? (`Evidentc.Frontend.Negative ++ name)).isSome then
      Lean.throwError m!"a failed model_frontend left the declaration range of {name} behind"

/-! ## 6. A literal whose compiled value is not its value -/

/-- The arguments of `Exp.lit` in `e`, in the order they are written. -/
partial def litArgs : Lean.Expr → List Lean.Expr
  | e@(.app f a) => if e.isAppOfArity ``Exp.lit 2 then [a] else litArgs f ++ litArgs a
  | .lam _ t b _ | .forallE _ t b _ => litArgs t ++ litArgs b
  | .letE _ t v b _ => litArgs t ++ litArgs v ++ litArgs b
  | .mdata _ e | .proj _ _ e => litArgs e
  | _ => []

/-- The literals of the model `name` as they are written in its value: `some n` for a numeral
`OfNat.ofNat _ n _` with a raw `n`, `none` for any other term (one that only reduces to a
numeral, such as `BitVec.ofNat 32 eightImpl`). `rfl` does not tell the two apart. -/
def modelNumerals (name : Lean.Name) : Lean.MetaM (List (Option Nat)) := do
  let some v := (← Lean.getConstInfo name).value? | Lean.throwError m!"{name} has no value"
  return (litArgs v).map fun l =>
    if l.isAppOfArity ``OfNat.ofNat 3 then (l.getArg! 1).rawNatLit? else none

/-- No value the kernel can reduce; its compiled value is the default `0`. -/
opaque secret : Nat

def withOpaque (x : BitVec 32) : BitVec 32 := x + BitVec.ofNat 32 secret

/--
error: model_frontend [precondition]: in Evidentc.Frontend.Negative.withOpaque, the literal
  BitVec.ofNat 32 secret
does not reduce to a natural number literal
expected: a literal whose BitVec.toNat reduces to a natural number literal by evalNat or by whnf at the default transparency
Evidentc.Frontend.Negative.withOpaque is defined at Evidentc.Frontend.Negative:285:4
refused by `model_frontend withOpaqueModel from withOpaque` at 296:0
-/
#guard_msgs in
model_frontend withOpaqueModel from withOpaque

def nine : Nat := 9

/-- Its value is `8`; its compiled value is `9`. -/
@[implemented_by nine] def eightImpl : Nat := 8

-- The compiled value, as the code that `#guard` runs computes it.
#guard eightImpl == 9

def withImpl (x : BitVec 32) : BitVec 32 := x + BitVec.ofNat 32 eightImpl

model_frontend withImplModel from withImpl

/-- The model holds the value of the literal, `8`, not its compiled value. -/
theorem withImpl_program :
    withImplModel.toProgram = .ok { params := ["x"], body := [], result := .add (.var "x") (.lit 8) } :=
  rfl

-- The emitted Rust, computed by compiled code, adds `8`.
#guard (match withImplModel.toChecked with
  | .ok p => (p.toRust "f").print
  | .error e => e) == "pub fn f(x: u32) -> u32 {\n    x.wrapping_add(8u32)\n}"

/-- No value the kernel can reduce; its compiled value is `9`. -/
@[implemented_by nine] opaque eightOpaque : Nat

def withImplOpaque (x : BitVec 32) : BitVec 32 := x + BitVec.ofNat 32 eightOpaque

/--
error: model_frontend [precondition]: in Evidentc.Frontend.Negative.withImplOpaque, the literal
  BitVec.ofNat 32 eightOpaque
does not reduce to a natural number literal
expected: a literal whose BitVec.toNat reduces to a natural number literal by evalNat or by whnf at the default transparency
Evidentc.Frontend.Negative.withImplOpaque is defined at Evidentc.Frontend.Negative:323:4
refused by `model_frontend withImplOpaqueModel from withImplOpaque` at 334:0
-/
#guard_msgs in
model_frontend withImplOpaqueModel from withImplOpaque

/-- A plain numeral, a numeral as a `Nat.cast` and a closed sum under `BitVec.ofNat`. -/
def literals (x : BitVec 32) : BitVec 32 := x * 3 + ((7 : Nat) : BitVec 32) + BitVec.ofNat 32 (2 + 3)

model_frontend literalsModel from literals

/-- Each literal of `literals` as its numeral. -/
def literalsProgram : Ir.Program :=
  { params := ["x"], body := [], result := .add (.add (.mul (.var "x") (.lit 3)) (.lit 7)) (.lit 5) }

theorem literals_program : literalsModel.toProgram = .ok literalsProgram := rfl

-- Each literal is held as the numeral itself, not as the term the definition wrote.
run_meta do
  let mut wrong := #[]
  for (model, expected) in [(`withImplModel, [some 8]), (`literalsModel, [some 3, some 7, some 5])] do
    let found ← modelNumerals (`Evidentc.Frontend.Negative ++ model)
    unless found == expected do
      wrong := wrong.push m!"the literals of {model} are {found}, not the numerals {expected}"
  unless wrong.isEmpty do
    Lean.throwError (Lean.MessageData.joinSep wrong.toList "\n")

/-! ## 7. The kind of a refusal and where the definition is -/

-- The name `sub2Model` is taken, so the model is not added.
/--
error: model_frontend [precondition]: the name Evidentc.Frontend.Negative.sub2Model is already declared
expected: a model name M such that neither M nor M.denote_eq is declared; rename the model or remove the existing declaration
Evidentc.Frontend.Negative.sub2Model is defined at Evidentc.Frontend.Negative:99:15
-/
#guard_msgs in
model_frontend sub2Model from sub2

/--
error: model_frontend [precondition]: Evidentc.Frontend.Negative.secret is not a definition with a value (opaque or partial)
expected: a def with a value, not an opaque or a partial def
Evidentc.Frontend.Negative.secret is defined at Evidentc.Frontend.Negative:283:7
refused by `model_frontend secretModel from secret` at 375:0
-/
#guard_msgs in
model_frontend secretModel from secret

/-- Takes the name of the theorem of a model `takenProof`. -/
def takenProof.denote_eq : Nat := 0

/--
error: model_frontend [precondition]: the name Evidentc.Frontend.Negative.takenProof.denote_eq is already declared
expected: a model name M such that neither M nor M.denote_eq is declared; rename the model or remove the existing declaration
Evidentc.Frontend.Negative.takenProof.denote_eq is defined at Evidentc.Frontend.Negative:378:4
-/
#guard_msgs in
model_frontend takenProof from sub2

def openShift (x : BitVec 32) : BitVec 32 := x <<< x.toNat

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.openShift, the amount
  x.toNat
is not a closed natural number
expected: a natural number without parameters or lets in it, or an amount of type BitVec 32: `x <<< y` with `y : BitVec 32` is accepted, and is `x <<< y.toNat`
Evidentc.Frontend.Negative.openShift is defined at Evidentc.Frontend.Negative:388:4
refused by `model_frontend openShiftModel from openShift` at 399:0
-/
#guard_msgs in
model_frontend openShiftModel from openShift

-- The kernel's limits are recognized, and a rejection by the kernel is not taken for one.
open Lean in
run_meta do
  let opts ← getOptions
  for k in [Kernel.Exception.deterministicTimeout, .excessiveMemory, .deepRecursion] do
    unless ← Reify.isKernelLimit (k.toMessageData opts) do
      throwError "a kernel limit is not recognized: {k.toMessageData opts}"
  if ← Reify.isKernelLimit m!"(kernel) declaration type mismatch" then
    throwError "a rejection by the kernel is taken for a limit"

-- A definition of another module, reported at its range in that module.
/--
error: model_frontend [capability]: the value of Evidentc.Frontend.boundTwiceMessage is not written with its parameters, or its result
  String
is not BitVec 32
expected: a value `fun x₁ … xₖ => body` whose body has type BitVec 32
Evidentc.Frontend.boundTwiceMessage is defined at Evidentc.Frontend.Translate:48:4
-/
#guard_msgs in
model_frontend boundTwiceModel from Evidentc.Frontend.boundTwiceMessage

-- A definition added without a declaration range.
open Lean in
run_meta do
  let bv := mkApp (mkConst ``BitVec) (mkNatLit 32)
  addDecl <| .defnDecl {
    name := `Evidentc.Frontend.Negative.noRange, levelParams := [], type := mkForall `x .default bv bv
    value := mkLambda `x .default bv (mkApp2 (mkConst ``BitVec.not) (mkNatLit 32) (.bvar 0))
    hints := .abbrev, safety := .safe }

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.noRange, unsupported term
  x.not
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
expected: the same operation written as `~~~x`, the notation that the reader takes
no declaration range is available for Evidentc.Frontend.Negative.noRange
-/
#guard_msgs in
model_frontend noRangeModel from noRange

unsafe def unsafeAdd (x : BitVec 32) : BitVec 32 := x + 1

/--
error: model_frontend [precondition]: Evidentc.Frontend.Negative.unsafeAdd is unsafe
expected: a definition that is not unsafe
Evidentc.Frontend.Negative.unsafeAdd is defined at Evidentc.Frontend.Negative:441:11
refused by `model_frontend unsafeAddModel from unsafeAdd` at 450:0
-/
#guard_msgs in
model_frontend unsafeAddModel from unsafeAdd

def rotOpen (x : BitVec 32) : BitVec 32 := x.rotateLeft x.toNat

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.rotOpen, the amount
  x.toNat
is not a closed natural number
expected: a natural number without parameters or lets in it; the fragment has no rotation by an amount that is not closed
Evidentc.Frontend.Negative.rotOpen is defined at Evidentc.Frontend.Negative:452:4
refused by `model_frontend rotOpenModel from rotOpen` at 463:0
-/
#guard_msgs in
model_frontend rotOpenModel from rotOpen

def openShiftRight (x : BitVec 32) : BitVec 32 := x >>> x.toNat

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.openShiftRight, the amount
  x.toNat
is not a closed natural number
expected: a natural number without parameters or lets in it, or an amount of type BitVec 32: `x >>> y` with `y : BitVec 32` is accepted, and is `x >>> y.toNat`
Evidentc.Frontend.Negative.openShiftRight is defined at Evidentc.Frontend.Negative:465:4
refused by `model_frontend openShiftRightModel from openShiftRight` at 476:0
-/
#guard_msgs in
model_frontend openShiftRightModel from openShiftRight

-- A definition of this module whose declaration range is copied from a definition of another
-- module: the range is not confirmed as its name in this file, so the error stays at the command.
open Lean in
run_meta do
  let bv := mkApp (mkConst ``BitVec) (mkNatLit 32)
  addDecl <| .defnDecl {
    name := `Evidentc.Frontend.Negative.copiedRange, levelParams := []
    type := mkForall `x .default bv bv
    value := mkLambda `x .default bv (mkApp2 (mkConst ``BitVec.not) (mkNatLit 32) (.bvar 0))
    hints := .abbrev, safety := .safe }
  let some r ← findDeclarationRanges? ``Evidentc.Frontend.boundTwiceMessage
    | throwError "boundTwiceMessage has no range"
  addDeclarationRanges `Evidentc.Frontend.Negative.copiedRange r

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.copiedRange, unsupported term
  x.not
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
expected: the same operation written as `~~~x`, the notation that the reader takes
the declaration range of Evidentc.Frontend.Negative.copiedRange could not be confirmed as its name in this file
-/
#guard_msgs in
model_frontend copiedRangeModel from copiedRange

def αβγ (x : BitVec 32) : BitVec 32 := if x < 1 then x else 0

private def privCond (x : BitVec 32) : BitVec 32 := if x < 1 then x else 0

def «quoted» (x : BitVec 32) : BitVec 32 := if x < 1 then x else 0

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.quoted, unsupported term
  if x < 1 then x else 0
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
expected: no conditional or match: the fragment has no form that chooses between values
Evidentc.Frontend.Negative.quoted is defined at Evidentc.Frontend.Negative:506:4
refused by `model_frontend quotedModel from quoted` at 517:0
-/
#guard_msgs in
model_frontend quotedModel from «quoted»

def _root_.negativeTopCond (x : BitVec 32) : BitVec 32 := if x < 1 then x else 0

def negX (x : BitVec 32) : BitVec 32 := -x

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.negX, unsupported term
  -x
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
expected: the same operation written as `0 - x`, the notation that the reader takes
Evidentc.Frontend.Negative.negX is defined at Evidentc.Frontend.Negative:521:4
refused by `model_frontend negXModel from negX` at 532:0
-/
#guard_msgs in
model_frontend negXModel from negX

-- Two definitions whose names end the same way, in two namespaces; the range of the second is
-- copied from the first. The text at the copied range is `same`, the end of both names, so the
-- text alone does not tell where the range came from: the error for either of them stays at the
-- command (the position check below) and does not point at the name of the other definition.
namespace SameA
def same (x : BitVec 32) : BitVec 32 := -x
end SameA

open Lean in
run_meta do
  let bv := mkApp (mkConst ``BitVec) (mkNatLit 32)
  addDecl <| .defnDecl {
    name := `Evidentc.Frontend.Negative.SameB.same, levelParams := []
    type := mkForall `x .default bv bv
    value := mkLambda `x .default bv (mkApp2 (mkConst ``BitVec.not) (mkNatLit 32) (.bvar 0))
    hints := .abbrev, safety := .safe }
  let some r ← findDeclarationRanges? ``Evidentc.Frontend.Negative.SameA.same
    | throwError "SameA.same has no range"
  addDeclarationRanges `Evidentc.Frontend.Negative.SameB.same r

/--
error: model_frontend [capability]: in Evidentc.Frontend.Negative.SameB.same, unsupported term
  x.not
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
expected: the same operation written as `~~~x`, the notation that the reader takes
the declaration range of Evidentc.Frontend.Negative.SameB.same could not be confirmed as its name in this file
-/
#guard_msgs in
model_frontend sameBModel from SameB.same

-- Two definitions whose names end the same way, each with its own range: each error is reported
-- at its own name (the position check below).
namespace P
def dup (x : BitVec 32) : BitVec 32 := -x
end P

namespace Q
def dup (x : BitVec 32) : BitVec 32 := -x
end Q

-- Where each error is reported: the position of its message, against the declaration range of
-- the name of the definition (`some d`), or at the command (`none`); only an error reported at
-- the name has the line that names the command.
open Lean Elab Command in
run_cmd do
  let saved := (← get).messages
  let fm ← getFileMap
  let some cmdPos := (← getRef).getPos? | throwError "the check has no position"
  let cmdPos := fm.toPosition cmdPos
  let priv ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent `privCond)
  let cases : List (TSyntax `command × Option Name) := [
    (← `(command| model_frontend posTypedModel from $(mkIdent `typed)), some ``typed),
    (← `(command| model_frontend posGreekModel from $(mkIdent `αβγ)), some ``αβγ),
    (← `(command| model_frontend posPrivModel from $(mkIdent `privCond)), some priv),
    (← `(command| model_frontend posQuotedModel from $(mkIdent `quoted)), some ``quoted),
    (← `(command| model_frontend posRootModel from $(mkIdent `negativeTopCond)),
      some ``negativeTopCond),
    (← `(command| model_frontend posOtherModel from Evidentc.Frontend.boundTwiceMessage), none),
    (← `(command| model_frontend posNoRangeModel from $(mkIdent `noRange)), none),
    (← `(command| model_frontend posCopiedModel from $(mkIdent `copiedRange)), none),
    (← `(command| model_frontend posSameModel from $(mkIdent `SameB.same)), none),
    (← `(command| model_frontend posSameAModel from $(mkIdent `SameA.same)), none),
    (← `(command| model_frontend posPDupModel from $(mkIdent `P.dup)), some ``P.dup),
    (← `(command| model_frontend posQDupModel from $(mkIdent `Q.dup)), some ``Q.dup),
    (← `(command| model_frontend $(mkIdent `sub2Model) from $(mkIdent `sub2)), none)]
  let mut wrong := #[]
  for (stx, decl?) in cases do
    modify fun s => { s with messages := {} }
    elabCommand stx
    let msgs := (← get).messages.toList
    let (want, wantEnd) ← match decl? with
      | some d =>
        let some r ← findDeclarationRanges? d | throwError "{d} has no range"
        pure (r.selectionRange.pos, some r.selectionRange.endPos)
      | none => pure (cmdPos, none)
    match msgs with
    | [m] =>
      unless m.severity == .error && m.pos == want do
        wrong := wrong.push
          m!"{stx}: reported at {m.pos.line}:{m.pos.column}, not {want.line}:{want.column}"
      if wantEnd.isSome && m.endPos != wantEnd then
        wrong := wrong.push m!"{stx}: the message does not end where the name ends"
      let names := ((← m.data.toString).splitOn "\nrefused by `model_frontend ").length == 2
      unless names == decl?.isSome do
        wrong := wrong.push m!"{stx}: the line that names the command is there: {names}"
    | _ => wrong := wrong.push m!"{stx}: {msgs.length} messages, not one"
  modify fun s => { s with messages := saved }
  unless wrong.isEmpty do
    throwError (MessageData.joinSep wrong.toList "\n")

run_meta do
  for model in [`shadowModel, `sub2Model, `shiftByModel, `maskedModel, `withImplModel,
      `literalsModel] do
    for name in [model, model ++ `denote_eq] do
      if (← Lean.findDeclarationRanges? (`Evidentc.Frontend.Negative ++ name)).isNone then
        Lean.throwError m!"{name} has no declaration range"

end Evidentc.Frontend.Negative
