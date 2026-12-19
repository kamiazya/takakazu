import LeanNativeFrontend.A.Reify
import Evidentc.Frontend.Negative

/-!
# A: M1, M2, the controls N1–N10 (N5 in `A/AxiomLaw.lean`) and P1–P6

**M1.** `sub2`, `masked`, `shiftBy` and `shadow` of `Evidentc.Frontend.Negative` give the same
`Ir.Program` (or the same diagnostic) as `model_frontend` (`m1_*_same`, by `rfl`).
**M2.** `sum4` specialized at `BitVec 32` with `BitVec.instAdd` and reassociated; the witness is
a constant of the model (`sum4_witness`).
**Controls.** Every refused control is checked to leave no declaration (the last `run_meta`), and
so is a kernel error (`addModel`'s rollback). **K6** (a conditional, `UInt32` with `+`) and
**P1–P6** (written, named and synthesized instance arguments) are at the end.
-/

namespace LeanNativeFrontend.A.Models

open Lean Meta Elab Evidentc Evidentc.Frontend.Negative

/-! ## M1 -/

a_frontend sub2A from sub2
a_frontend maskedA from masked
a_frontend shiftByA from shiftBy
a_frontend shadowA from shadow

theorem m1_sub2_same : sub2A.toProgram = sub2Model.toProgram := rfl
theorem m1_masked_same : maskedA.toProgram = maskedModel.toProgram := rfl
theorem m1_shiftBy_same : shiftByA.toProgram = shiftByModel.toProgram := rfl
theorem m1_shadow_same : shadowA.toProgram = shadowModel.toProgram := rfl

/--
info: LeanNativeFrontend.A.Models.sub2A.denote_eq (a b : BitVec 32) : sub2A.denote [a, b] = sub2 a b
-/
#guard_msgs in
#check sub2A.denote_eq
/--
info: LeanNativeFrontend.A.Models.maskedA.denote_eq (x y : BitVec 32) : maskedA.denote [x, y] = masked x y
-/
#guard_msgs in
#check maskedA.denote_eq
/--
info: LeanNativeFrontend.A.Models.shiftByA.denote_eq (x y : BitVec 32) : shiftByA.denote [x, y] = shiftBy x y
-/
#guard_msgs in
#check shiftByA.denote_eq
/--
info: LeanNativeFrontend.A.Models.shadowA.denote_eq (x : BitVec 32) : shadowA.denote [x] = shadow x
-/
#guard_msgs in
#check shadowA.denote_eq

theorem masked_checked : maskedA.toChecked = .ok maskedProgram := rfl

theorem masked_lowered (x y : BitVec 32) :
    (maskedProgram.toRust "masked").eval [x, y] = some (masked x y) ∧
      (maskedProgram.toWgsl "masked").eval [x, y] = some (masked x y) := by
  rw [← maskedA.denote_eq]; exact Model.toRust_toWgsl_eval "masked" masked_checked [x, y] rfl

/-! ## M2 -/

def sum4 {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + d

a_frontend sum4A from @sum4 (BitVec 32) BitVec.instAdd
/--
info: a_frontend: LeanNativeFrontend.A.Models.sum4: reassociated with the witness @BitVec.instAssociativeHAdd
  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
-/
#guard_msgs in
a_frontend sum4Re from @sum4 (BitVec 32) BitVec.instAdd reassociating

/--
info: LeanNativeFrontend.A.Models.sum4Re.denote_eq (a b c d : BitVec 32) : sum4Re.denote [a, b, c, d] = sum4 a b c d
-/
#guard_msgs in
#check sum4Re.denote_eq
/--
info: LeanNativeFrontend.A.Models.sum4A.denote_eq (a b c d : BitVec 32) : sum4A.denote [a, b, c, d] = sum4 a b c d
-/
#guard_msgs in
#check sum4A.denote_eq

example : type_of% @sum4Re.denote_eq =
    ∀ a b c d : BitVec 32, sum4Re.denote [a, b, c, d] = @sum4 (BitVec 32) BitVec.instAdd a b c d :=
  rfl

-- The same, as an `Expr` (`==`, not up to definitional equality).
run_elab do
  let e ← instantiateMVars (← Term.elabTerm (← `(∀ a b c d : BitVec 32,
    sum4Re.denote [a, b, c, d] = @sum4 (BitVec 32) BitVec.instAdd a b c d)) none)
  unless e == (← getConstInfo ``sum4Re.denote_eq).type do
    throwError "the statement of sum4Re.denote_eq is not the expected Expr"

def sum4Program : Ir.Program :=
  { params := ["a", "b", "c", "d"], body := [],
    result := .add (.add (.var "a") (.var "b")) (.add (.var "c") (.var "d")) }

theorem sum4_checked : sum4Re.toChecked = .ok sum4Program := rfl

theorem sum4_lowered (a b c d : BitVec 32) :
    (sum4Program.toRust "sum4").eval [a, b, c, d] = some (sum4 a b c d) ∧
      (sum4Program.toWgsl "sum4").eval [a, b, c, d] = some (sum4 a b c d) := by
  rw [← sum4Re.denote_eq]; exact Model.toRust_toWgsl_eval "sum4" sum4_checked _ rfl

-- `sum4_witness`: the witness is a constant of the reassociated model, and not of the other;
-- the model is a constant of the proof of `sum4_lowered`.
run_meta do
  let uses (n c : Name) : MetaM Bool := do
    return ((← getConstInfo n).value? (allowOpaque := true)).any (·.getUsedConstants.contains c)
  let w := ``BitVec.instAssociativeHAdd
  unless (← uses ``sum4Re w) && !(← uses ``sum4A w) && (← uses ``sum4_lowered ``sum4Re) do
    throwError "sum4_witness: the witness is not where expected"

/-! ## N1: binding -/

theorem shadowA_rejected : shadowA.toProgram = .error (Frontend.boundTwiceMessage "x") := rfl

theorem sub2A_program :
    sub2A.toProgram = .ok { params := ["a", "b"], body := [], result := .sub (.var "a") (.var "b") } :=
  rfl

/-! ## N2: type and scope -/

/--
error: a_frontend [precondition]: the parameter b of Evidentc.Frontend.Negative.typed has type
  Bool
not BitVec 32
-/
#guard_msgs in
a_frontend typedA from typed
/--
error: a_frontend [precondition]: in Evidentc.Frontend.Negative.natLet, the let k has type
  Nat
not BitVec 32
-/
#guard_msgs in
a_frontend natLetA from natLet

def b16 (x : BitVec 16) : BitVec 16 := x + x

/--
error: a_frontend [precondition]: the value of LeanNativeFrontend.A.Models.b16 is not written with its parameters, or its result is not BitVec 32 or UInt32
-/
#guard_msgs in
a_frontend b16A from b16

/-! ## N3: the wrong instance -/

set_option warn.classDefReducibility false in
def SubAsAdd : Add (BitVec 32) := ⟨fun a b => a - b⟩

def addOdd (a b : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ SubAsAdd) a b

/--
error: a_frontend [capability]: in LeanNativeFrontend.A.Models.addOdd, no constructor for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) SubAsAdd) a b
-/
#guard_msgs in
a_frontend addOddA from addOdd

/-! ## N4: a law without a witness -/

def sub4 (a b c d : BitVec 32) : BitVec 32 := ((a - b) - c) - d
def fsum4 (a b c d : Float) : Float := ((a + b) + c) + d
def mul4 (a b c d : BitVec 32) : BitVec 32 := ((a * b) * c) * d

/--
error: a_frontend [evidence]: in LeanNativeFrontend.A.Models.sub4, no Std.Associative witness for the operation
  @HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
-/
#guard_msgs in
a_frontend sub4Re from sub4 reassociating
/--
error: a_frontend [precondition]: the value of LeanNativeFrontend.A.Models.fsum4 is not written with its parameters, or its result is not BitVec 32 or UInt32
-/
#guard_msgs in
a_frontend fsum4Re from fsum4 reassociating
-- A witness exists for `*`, but A has a law-tagged constructor for `+` only.
/--
error: a_frontend [capability]: in LeanNativeFrontend.A.Models.mul4, no law-tagged constructor for the operation
  @HMul.hMul (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHMul (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@BitVec.instMul (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
-/
#guard_msgs in
a_frontend mul4Re from mul4 reassociating

/-! ## N6: two references for one operation (the table is a parameter of the reader) -/

def rAdd' (x y : BitVec 32) := x + y

/--
error: a_frontend [internal]: in LeanNativeFrontend.A.rAdd, the references [LeanNativeFrontend.A.rAdd,
 LeanNativeFrontend.A.Models.rAdd'] all match
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
    x y
-/
#guard_msgs in
run_meta do
  let some v := (← getConstInfo ``rAdd).value? | throwError "no value"
  discard <| lambdaTelescope v fun xs body =>
    Reify.reifyExp (Reify.refs ++ [(``rAdd', ``Exp.add, some ``Inst.std)]) ``rAdd xs.toList.reverse body

/-! ## N7: unsupported, opaque and unregistered terms -/

/--
error: a_frontend [capability]: in Evidentc.Frontend.Negative.callsRotl, no constructor for
  rotl x (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))
-/
#guard_msgs in
a_frontend callsRotlA from callsRotl
/--
error: a_frontend [capability]: in Evidentc.Frontend.Negative.innerLet, no constructor for
  have y :=
    @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
      x
      (@OfNat.ofNat (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) (nat_lit 1)
        (@BitVec.instOfNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) (nat_lit 1)));
  y
-/
#guard_msgs in
a_frontend innerLetA from innerLet
/--
error: a_frontend [precondition]: the value of Evidentc.Frontend.Negative.pointFree is not written with its parameters, or its result is not BitVec 32 or UInt32
-/
#guard_msgs in
a_frontend pointFreeA from pointFree

opaque secret : BitVec 32 → BitVec 32
def callsSecret (x : BitVec 32) : BitVec 32 := secret x

/--
error: a_frontend [capability]: LeanNativeFrontend.A.Models.secret is not a definition with a value (opaque or partial)
-/
#guard_msgs in
a_frontend secretA from secret
/--
error: a_frontend [capability]: in LeanNativeFrontend.A.Models.callsSecret, no constructor for
  secret x
-/
#guard_msgs in
a_frontend callsSecretA from callsSecret

/-! ## N8: the narrowed domain -/

theorem shiftByA_refused : shiftByA.toChecked = .error Ir.Program.uncheckedMessage :=
  Model.toChecked_of_not_checked (by rfl : shiftByA.toProgram = _) (by decide)

/-! ## N9: a reference cannot change under the reader -/

/--
error: `LeanNativeFrontend.A.rAdd` has already been declared
-/
#guard_msgs in
def _root_.LeanNativeFrontend.A.rAdd (x y : BitVec 32) := x - y

/-! ## N10, P1–P6: local, section, written and synthesized instances -/

section
local instance (priority := high) localSub : Add (BitVec 32) := ⟨fun a b => a - b⟩
def addLocal (a b : BitVec 32) : BitVec 32 := a + b
end

section
variable [inst : Add (BitVec 32)]
def addVar (a b : BitVec 32) : BitVec 32 := a + b
end

set_option warn.classDefReducibility false in
def AddViaMethod : Add (BitVec 32) := ⟨BitVec.add⟩

-- 4.2: the three forms elaborate to the same term (`Expr` identity, L1).
run_elab do
  let es ← [← `(@addVar BitVec.instAdd), ← `(addVar (inst := BitVec.instAdd)), ← `(addVar)].mapM
    fun (s : Term) => do
      let e ← Term.elabTerm s none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
  unless es.all (· == es[0]!) do throwError "the three forms differ"

a_frontend addVarP1 from @addVar BitVec.instAdd
a_frontend addVarP2 from addVar (inst := BitVec.instAdd)
theorem p2_same : addVarP1 = addVarP2 := rfl
/--
info: LeanNativeFrontend.A.Models.addVarP1.denote_eq (a b : BitVec 32) : addVarP1.denote [a, b] = addVar a b
-/
#guard_msgs in
#check addVarP1.denote_eq
/--
info: LeanNativeFrontend.A.Models.addVarP2.denote_eq (a b : BitVec 32) : addVarP2.denote [a, b] = addVar a b
-/
#guard_msgs in
#check addVarP2.denote_eq
theorem p1_program : addVarP1.toProgram =
    .ok { params := ["a", "b"], body := [], result := .add (.var "a") (.var "b") } := rfl

/--
error: a_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.A.Models.addVar, BitVec.instAdd, was not written: elaboration recorded no term for it
-/
#guard_msgs in
a_frontend addVarP3 from addVar
/--
error: a_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.A.Models.addVar, BitVec.instAdd, was not written: elaboration recorded no term for it
-/
#guard_msgs in
a_frontend addVarHole from @addVar _
/--
error: a_frontend [precondition]: the instance argument 1 of LeanNativeFrontend.A.Models.sum4, BitVec.instAdd, was not written: elaboration recorded no term for it
-/
#guard_msgs in
a_frontend sum4Hole from @sum4 (BitVec 32) _

-- Review probes. The rule counts an equal recorded term anywhere in the command, not the term
-- written for that argument (L4 is not tied to the argument). t1, t2 and t7 ACCEPT a synthesized
-- instance argument as written (a P3-type input); t6 names argument 1 although argument 0 is the
-- one not written; t3 is refused as not closed, without naming the instance argument.
def h (_p : Add (BitVec 32) × Nat) [inst : Add (BitVec 32)] (a b : BitVec 32) : BitVec 32 := a + b

-- Two instance arguments, one written: the written term is not counted for the other.
section
variable [i : Add (BitVec 32)] [j : Add (BitVec 32)]
def addMix (a b : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ i) a (@HAdd.hAdd _ _ _ (@instHAdd _ j) a b)
end

/--
error: a_frontend [precondition]: the instance argument 1 of LeanNativeFrontend.A.Models.addMix, BitVec.instAdd, was not written: elaboration recorded no term for it
-/
#guard_msgs in
a_frontend addMixP3 from @addMix BitVec.instAdd _
a_frontend t1 from @addMix (BitVec.instAdd : Add (BitVec 32)) _
a_frontend t2 from h (BitVec.instAdd, 0)
a_frontend t7 from (addVar : (let _x := (BitVec.instAdd : Add (BitVec 32)); BitVec 32 → BitVec 32 → BitVec 32))
run_meta do
  for n in [`t1, `t2, `t7] do
    unless (← getEnv).contains (`LeanNativeFrontend.A.Models ++ n ++ `denote_eq) do
      throwError "{n} was expected to be accepted"
/--
error: a_frontend [precondition]: the instance argument 1 of LeanNativeFrontend.A.Models.addMix, BitVec.instAdd, was not written: elaboration recorded no term for it
-/
#guard_msgs in
a_frontend t6 from @addMix _ BitVec.instAdd
/--
error: a_frontend [precondition]: the specification
  addVar
is not closed
-/
#guard_msgs in
a_frontend t3 from addVar (inst := _)

/--
error: a_frontend [capability]: in LeanNativeFrontend.A.Models.addVar, no constructor for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) SubAsAdd) a b
-/
#guard_msgs in
a_frontend addVarP4 from addVar (inst := SubAsAdd)
/--
error: a_frontend [capability]: in LeanNativeFrontend.A.Models.addVar, no constructor for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@Add.mk (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
        (@BitVec.add (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))))
    a b
-/
#guard_msgs in
a_frontend addVarP5 from addVar (inst := inferInstanceAs (Add (BitVec 32)))
/--
error: a_frontend [capability]: in LeanNativeFrontend.A.Models.addVar, no constructor for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) AddViaMethod) a b
-/
#guard_msgs in
a_frontend addVarP5' from addVar (inst := AddViaMethod)
/--
error: a_frontend [capability]: in LeanNativeFrontend.A.Models.addLocal, no constructor for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) localSub) a b
-/
#guard_msgs in
a_frontend addLocalP6 from addLocal

/-! ## K6: a conditional (the IR's `select`) and `UInt32` with `+` (the second template) -/

a_frontend condA from Frontend.Negative.cond
/--
info: LeanNativeFrontend.A.Models.condA.denote_eq (x : BitVec 32) : condA.denote [x] = Frontend.Negative.cond x
-/
#guard_msgs in
#check condA.denote_eq

theorem cond_program : condA.toChecked = .ok
    { params := ["x"], body := [], result := .select .lt (.var "x") (.lit 5) (.var "x") (.lit 0) } :=
  rfl

def condS (x y : BitVec 32) : BitVec 32 := if x.slt y then x else y

/--
error: a_frontend [capability]: in LeanNativeFrontend.A.Models.condS, no constructor for
  @ite (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@Eq Bool (@BitVec.slt (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) x y) true)
    (instDecidableEqBool (@BitVec.slt (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) x y) true) x y
-/
#guard_msgs in
a_frontend condSA from condS

def addU (a b : UInt32) : UInt32 := a + b
def mulU (a b : UInt32) : UInt32 := a * b

a_frontend addUA from addU
/--
info: LeanNativeFrontend.A.Models.addUA.denote_eq (a b : UInt32) : addUA.denote [a.toBitVec, b.toBitVec] = (addU a b).toBitVec
-/
#guard_msgs in
#check addUA.denote_eq

-- The tag tells the two instances apart; the program is the same.
theorem addU_model : addUA = { params := ["a", "b"], body := .ret (.add .u32 (.var 0) (.var 1)) } := rfl
theorem addU_program : addUA.toProgram = addVarP1.toProgram := rfl

/--
error: a_frontend [capability]: in LeanNativeFrontend.A.Models.mulU, no constructor for
  @HMul.hMul UInt32 UInt32 UInt32 (@instHMul UInt32 instMulUInt32) a b
-/
#guard_msgs in
a_frontend mulUA from mulU

/-! ## A kernel error leaves no declaration (the rollback of `addModel`) -/

/--
error: (kernel) declaration type mismatch, 'LeanNativeFrontend.A.Models.bogus.denote_eq' has type
  True
but it is expected to have type
  False
-/
#guard_msgs in
run_meta do
  Reify.addModel `LeanNativeFrontend.A.Models.bogus (← getConstInfo ``sub2A).value!
    (mkConst ``False) (mkConst ``True.intro)

/-! ## No declaration is left by a refused control -/

run_meta do
  for n in [`typedA, `natLetA, `b16A, `addOddA, `sub4Re, `fsum4Re, `mul4Re, `callsRotlA,
      `innerLetA, `pointFreeA, `condSA, `mulUA, `secretA, `callsSecretA, `addVarP3, `addVarHole, `sum4Hole,
      `addMixP3, `t6, `t3, `addVarP4, `addVarP5, `addVarP5', `addLocalP6, `bogus] do
    for d in [`LeanNativeFrontend.A.Models ++ n, `LeanNativeFrontend.A.Models ++ n ++ `denote_eq] do
      if (← getEnv).contains d then throwError "{d} is in the environment"

end LeanNativeFrontend.A.Models
