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
   (`withOpaque`), an `opaque` with a false `@[implemented_by]` (`withImplOpaque`) and `sorry`
   do not reduce, and each is refused with an error that names the literal; reading them as
   closed terms would emit their compiled values (the default `0` of an `opaque`, `9` for
   `eightImpl`), which no theorem is about. `withImpl` holds a definition with a false
   `@[implemented_by]`: its compiled value is `9` (the `#guard eightImpl == 9`), its value `8`;
   the model holds the numeral `8` (`withImpl_program`, and `modelNumerals` reads it as the
   numeral itself, not a term that reduces to it), and the emitted Rust adds `8u32` (a
   `#guard`). A plain numeral, a numeral as a `Nat.cast` and a closed sum under `BitVec.ofNat`
   are accepted as their numerals (`literals_program`, `modelNumerals`).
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
error: model_frontend: the parameter b of Evidentc.Frontend.Negative.typed has type
  Bool
the fragment accepts parameters of type BitVec 32 only
-/
#guard_msgs in
model_frontend typedModel from typed

def natLet (x : BitVec 32) : BitVec 32 :=
  let k : Nat := 3
  x <<< k

/--
error: model_frontend: in Evidentc.Frontend.Negative.natLet, the let k has type
  Nat
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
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
error: model_frontend: in Evidentc.Frontend.Negative.cond, unsupported term
  if x < 5 then x else 0
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
-/
#guard_msgs in
model_frontend condModel from cond

/-- `rotl(x, k)` as in reference C code. -/
def rotl (x : BitVec 32) (k : Nat) : BitVec 32 := (x <<< k) ||| (x >>> (32 - k))

def callsRotl (x : BitVec 32) : BitVec 32 := rotl x 7

/--
error: model_frontend: in Evidentc.Frontend.Negative.callsRotl, unsupported term
  rotl x 7
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
-/
#guard_msgs in
model_frontend callsRotlModel from callsRotl

def innerLet (x : BitVec 32) : BitVec 32 := (let y := x + 1; y) * 2

/--
error: model_frontend: in Evidentc.Frontend.Negative.innerLet, a let inside an expression
  have y := x + 1;
  y
is not supported; bind it before the result
-/
#guard_msgs in
model_frontend innerLetModel from innerLet

def pointFree : BitVec 32 → BitVec 32 := BitVec.not

/--
error: model_frontend: the value of Evidentc.Frontend.Negative.pointFree is not written with its parameters, or its result
  BitVec 32 → BitVec 32
is not BitVec 32
-/
#guard_msgs in
model_frontend pointFreeModel from pointFree

/-! ## 5. No model without its theorem -/

@[instance_reducible] def SubAsAdd : Add (BitVec 32) := ⟨fun a b => a - b⟩

def addOdd (a b : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ SubAsAdd) a b

/--
error: (kernel) declaration type mismatch, 'Evidentc.Frontend.Negative.addOddModel.denote_eq' has type
  ∀ (a b : BitVec 32), addOdd a b = addOdd a b
but it is expected to have type
  ∀ (a b : BitVec 32), addOddModel.denote [a, b] = addOdd a b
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
error: model_frontend: in Evidentc.Frontend.Negative.withOpaque, the literal
  BitVec.ofNat 32 secret
does not reduce to a natural number literal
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
error: model_frontend: in Evidentc.Frontend.Negative.withImplOpaque, the literal
  BitVec.ofNat 32 eightOpaque
does not reduce to a natural number literal
-/
#guard_msgs in
model_frontend withImplOpaqueModel from withImplOpaque

-- `sorry` in a literal, elaborated without keeping the definition.
/--
error: model_frontend: in Evidentc.Frontend.Negative.withSorry, the literal
  BitVec.ofNat 32 sorry
does not reduce to a natural number literal
---
warning: declaration uses `sorry`
-/
#guard_msgs (ordering := sorted) in
run_cmd Lean.withoutModifyingEnv do
  let f := Lean.mkIdent `withSorry
  Lean.Elab.Command.elabCommand (← `(def $f (x : BitVec 32) : BitVec 32 := x + BitVec.ofNat 32 sorry))
  Lean.Elab.Command.elabCommand (← `(model_frontend $(Lean.mkIdent `withSorryModel) from $f))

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

run_meta do
  for model in [`shadowModel, `sub2Model, `shiftByModel, `maskedModel, `withImplModel,
      `literalsModel] do
    for name in [model, model ++ `denote_eq] do
      if (← Lean.findDeclarationRanges? (`Evidentc.Frontend.Negative ++ name)).isNone then
        Lean.throwError m!"{name} has no declaration range"

end Evidentc.Frontend.Negative
