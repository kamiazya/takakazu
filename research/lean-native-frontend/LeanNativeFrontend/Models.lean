import LeanNativeFrontend.Entries
import Evidentc.Frontend.Negative

/-!
# M1 and M2, and the negative controls of the hybrid frontend

**M1.** The accepted definitions of `Evidentc.Frontend.Negative` (`sub2`, `masked`, `shiftBy`,
`shadow`) read by `hybrid_frontend` give the same `Model` as `model_frontend` (`m1_*_same`,
by `rfl`), so the same `Ir.Program`s, and reach Rust and WGSL through the existing
`Model.toRust_eval`/`Model.toWgsl_eval` (`masked_rust`, `masked_wgsl`).

**M2.** `sum4`, polymorphic in a type and an `Add` instance, specialized at `BitVec 32` with
`BitVec.instAdd` and reassociated to `(a + b) + (c + d)` with the witness that instance
synthesis finds for that exact operation (`BitVec.instAssociativeHAdd`); the witness is a
constant of the certificate (`sum4_witness`), and the program reaches Rust and WGSL
(`sum4_rust`, `sum4_wgsl`).

**Controls** (numbered as in PHASE1.md, section 4.5): N1 binding, N2 type and scope, N3 the
wrong instance (and what `model_frontend` does today), N4 laws without a witness, N7
unsupported terms, N8 the narrowed domain, N10 local and section instances. N5, N6 and N9 are
in `AxiomLaw.lean` and `Ambiguous.lean`, which register entries that would change this module.
-/

namespace LeanNativeFrontend.Models

open Lean Evidentc Evidentc.Frontend Evidentc.Frontend.Negative

/-- No declaration named `n` (nor `n.denote_eq`) is in the environment. -/
def absent (n : Name) : MetaM Unit := do
  for d in [n, n ++ `denote_eq] do
    if (← getEnv).contains d then throwError "{d} is in the environment"

/-! ## M1: the baseline -/

hybrid_frontend sub2H from sub2
hybrid_frontend maskedH from masked
hybrid_frontend shiftByH from shiftBy
hybrid_frontend shadowH from shadow

theorem m1_sub2_same : sub2H = sub2Model := rfl
theorem m1_masked_same : maskedH = maskedModel := rfl
theorem m1_shiftBy_same : shiftByH = shiftByModel := rfl
theorem m1_shadow_same : shadowH = shadowModel := rfl

/--
info: LeanNativeFrontend.Models.sub2H.denote_eq (a b : BitVec 32) : sub2H.denote [a, b] = sub2 a b
-/
#guard_msgs in
#check sub2H.denote_eq
/--
info: LeanNativeFrontend.Models.shadowH.denote_eq (x : BitVec 32) : shadowH.denote [x] = shadow x
-/
#guard_msgs in
#check shadowH.denote_eq
/--
info: LeanNativeFrontend.Models.maskedH.denote_eq (x y : BitVec 32) : maskedH.denote [x, y] = masked x y
-/
#guard_msgs in
#check maskedH.denote_eq
/--
info: LeanNativeFrontend.Models.shiftByH.denote_eq (x y : BitVec 32) : shiftByH.denote [x, y] = shiftBy x y
-/
#guard_msgs in
#check shiftByH.denote_eq

/-- The existing `masked_accepted`, through the identity of the two models. -/
theorem masked_checked : maskedH.toChecked = .ok maskedProgram := m1_masked_same ▸ masked_accepted

theorem masked_rust (x y : BitVec 32) :
    (maskedProgram.toRust "masked").eval [x, y] = some (masked x y) :=
  (Model.toRust_eval "masked" masked_checked (Model.toChecked_lowerings "masked" masked_checked).1 [x, y] rfl).trans
    (congrArg some (maskedH.denote_eq x y))

theorem masked_wgsl (x y : BitVec 32) :
    (maskedProgram.toWgsl "masked").eval [x, y] = some (masked x y) :=
  (Model.toWgsl_eval "masked" masked_checked (Model.toChecked_lowerings "masked" masked_checked).2 [x, y] rfl).trans
    (congrArg some (maskedH.denote_eq x y))

/-! ## M2: a specialized polymorphic definition, reassociated with a law witness -/

def sum4 {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + d

hybrid_frontend sum4H from @sum4 (BitVec 32) BitVec.instAdd
/--
info: hybrid_frontend: LeanNativeFrontend.Models.sum4: reassociated with the witness @BitVec.instAssociativeHAdd
  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
-/
#guard_msgs in
hybrid_frontend sum4Re from @sum4 (BitVec 32) BitVec.instAdd reassociating

/--
info: LeanNativeFrontend.Models.sum4Re.denote_eq (a b c d : BitVec 32) : sum4Re.denote [a, b, c, d] = sum4 a b c d
-/
#guard_msgs in
#check sum4Re.denote_eq
/--
info: LeanNativeFrontend.Models.sum4H.denote_eq (a b c d : BitVec 32) : sum4H.denote [a, b, c, d] = sum4 a b c d
-/
#guard_msgs in
#check sum4H.denote_eq

/-- The statement names the instance (hidden by the default printing). -/
example : type_of% @sum4Re.denote_eq =
    ∀ a b c d : BitVec 32, sum4Re.denote [a, b, c, d] = @sum4 (BitVec 32) BitVec.instAdd a b c d :=
  rfl

-- `rfl`, the proof of `model_frontend` (and of a direct walker, B), does not prove it.
/--
error: Type mismatch
  rfl
has type
  ?m.19 = ?m.19
but is expected to have type
  sum4Re.denote [a, b, c, d] = sum4 a b c d
-/
#guard_msgs in
example (a b c d : BitVec 32) : sum4Re.denote [a, b, c, d] = sum4 a b c d := by exact rfl

def sum4Program : Ir.Program :=
  { params := ["a", "b", "c", "d"], body := [],
    result := .add (.add (.var "a") (.var "b")) (.add (.var "c") (.var "d")) }

theorem sum4_checked : sum4Re.toChecked = .ok sum4Program := rfl

theorem sum4_rust (a b c d : BitVec 32) :
    (sum4Program.toRust "sum4").eval [a, b, c, d] = some (sum4 a b c d) :=
  (Model.toRust_eval "sum4" sum4_checked (Model.toChecked_lowerings "sum4" sum4_checked).1 [a, b, c, d] rfl).trans
    (congrArg some (sum4Re.denote_eq a b c d))

theorem sum4_wgsl (a b c d : BitVec 32) :
    (sum4Program.toWgsl "sum4").eval [a, b, c, d] = some (sum4 a b c d) :=
  (Model.toWgsl_eval "sum4" sum4_checked (Model.toChecked_lowerings "sum4" sum4_checked).2 [a, b, c, d] rfl).trans
    (congrArg some (sum4Re.denote_eq a b c d))

-- `sum4_witness`: the witness is a constant of the reassociated certificate, not of the other.
run_meta do
  let uses (n : Name) : MetaM Bool := do
    return ((← getConstInfo n).value? (allowOpaque := true)).any (·.getUsedConstants.contains ``BitVec.instAssociativeHAdd)
  unless (← uses ``sum4Re.denote_eq) && !(← uses ``sum4H.denote_eq) do
    throwError "sum4_witness: the witness is not where expected"

/-! ## N1: binding -/

/-- Refused by the existing translation, as for `model_frontend`. -/
theorem shadowH_rejected : shadowH.toProgram = .error (boundTwiceMessage "x") := rfl

/-- The order of the parameters is the definition's (the swapped program is refuted by
`Evidentc.Frontend.Negative.sub2Swapped_refuted`). -/
theorem sub2H_program :
    sub2H.toProgram = .ok { params := ["a", "b"], body := [], result := .sub (.var "a") (.var "b") } :=
  rfl

/-! ## N2: type and scope -/

/--
error: hybrid_frontend [precondition]: the parameter b of Evidentc.Frontend.Negative.typed has type
  Bool
not BitVec 32
-/
#guard_msgs in
hybrid_frontend typedH from typed
/--
error: hybrid_frontend [precondition]: in Evidentc.Frontend.Negative.natLet, the let k has type
  Nat
not BitVec 32
-/
#guard_msgs in
hybrid_frontend natLetH from natLet

def b16 (x : BitVec 16) : BitVec 16 := x + x

/--
error: hybrid_frontend [precondition]: the value of LeanNativeFrontend.Models.b16 is not written with its parameters, or its result is not BitVec 32
-/
#guard_msgs in
hybrid_frontend b16H from b16

/-! ## N3: the wrong instance -/

/--
warning: Definition `LeanNativeFrontend.Models.SubAsAdd` of class type is semireducible. Most type class instances should be instance-reducible, so consider marking this
definition with `@[instance_reducible]`. If it is intentionally semireducible, this warning can be disabled with `set_option warn.classDefReducibility false`.
-/
#guard_msgs in
def SubAsAdd : Add (BitVec 32) := ⟨fun a b => a - b⟩

def addOdd (a b : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ SubAsAdd) a b

/--
error: hybrid_frontend [capability]: in LeanNativeFrontend.Models.addOdd, no realization is registered for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) SubAsAdd) a b
-/
#guard_msgs in
hybrid_frontend addOddH from addOdd
run_meta absent `LeanNativeFrontend.Models.addOddH

-- Today: a kernel error, and the model constant stays in the environment.
/--
error: (kernel) declaration type mismatch, 'LeanNativeFrontend.Models.addOddModel.denote_eq' has type
  ∀ (a b : BitVec 32), addOdd a b = addOdd a b
but it is expected to have type
  ∀ (a b : BitVec 32), addOddModel.denote [a, b] = addOdd a b
-/
#guard_msgs in
model_frontend addOddModel from addOdd
/--
error: LeanNativeFrontend.Models.addOddModel is in the environment
-/
#guard_msgs in
run_meta absent `LeanNativeFrontend.Models.addOddModel

/-! ## N4: a law without a witness -/

def sub4 (a b c d : BitVec 32) : BitVec 32 := ((a - b) - c) - d
def fsum4 (a b c d : Float) : Float := ((a + b) + c) + d

/--
error: hybrid_frontend [evidence]: in LeanNativeFrontend.Models.sub4, no Std.Associative witness for the operation
  @HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
-/
#guard_msgs in
hybrid_frontend sub4Re from sub4 reassociating
/--
error: hybrid_frontend [evidence]: in LeanNativeFrontend.Models.fsum4, no Std.Associative witness for the operation
  @HAdd.hAdd Float Float Float (@instHAdd Float instAddFloat)
-/
#guard_msgs in
hybrid_frontend fsum4Re from fsum4 reassociating

/-! ## N7: unsupported, opaque and unregistered terms -/

/--
error: hybrid_frontend [capability]: in Evidentc.Frontend.Negative.cond, no realization is registered for
  @ite (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@LT.lt (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@instLTBitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) x
      (@OfNat.ofNat (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) (nat_lit 5)
        (@BitVec.instOfNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) (nat_lit 5))))
    (@instDecidableLtBitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) x
      (@OfNat.ofNat (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) (nat_lit 5)
        (@BitVec.instOfNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) (nat_lit 5))))
    x
    (@OfNat.ofNat (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) (nat_lit 0)
      (@BitVec.instOfNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) (nat_lit 0)))
-/
#guard_msgs in
hybrid_frontend condH from Negative.cond
/--
error: hybrid_frontend [capability]: in Evidentc.Frontend.Negative.callsRotl, no realization is registered for
  rotl x (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))
-/
#guard_msgs in
hybrid_frontend callsRotlH from callsRotl
/--
error: hybrid_frontend [capability]: in Evidentc.Frontend.Negative.innerLet, unsupported term
  have y := x + 1;
  y
-/
#guard_msgs in
hybrid_frontend innerLetH from innerLet
/--
error: hybrid_frontend [precondition]: the value of Evidentc.Frontend.Negative.pointFree is not written with its parameters, or its result is not BitVec 32
-/
#guard_msgs in
hybrid_frontend pointFreeH from pointFree

opaque secret : BitVec 32 → BitVec 32
def callsSecret (x : BitVec 32) : BitVec 32 := secret x

/--
error: hybrid_frontend [capability]: LeanNativeFrontend.Models.secret is not a definition with a value (opaque or partial)
-/
#guard_msgs in
hybrid_frontend secretH from secret
/--
error: hybrid_frontend [capability]: in LeanNativeFrontend.Models.callsSecret, no realization is registered for
  secret x
-/
#guard_msgs in
hybrid_frontend callsSecretH from callsSecret

def shl3 (x : BitVec 32) : BitVec 32 := x <<< 3

-- A shift by a constant `Nat` is not registered (the template has no `Nat` operand).
/--
error: hybrid_frontend [capability]: in LeanNativeFrontend.Models.shl3, no realization is registered for
  @HShiftLeft.hShiftLeft (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) Nat
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@BitVec.instHShiftLeftNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) x
    (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
-/
#guard_msgs in
hybrid_frontend shl3H from shl3

/-! ## N8: the narrowed domain -/

theorem shiftByH_refused : shiftByH.toChecked = .error Ir.Program.uncheckedMessage :=
  Model.toChecked_of_not_checked (by rfl : shiftByH.toProgram = _) (by decide)

/-! ## N10: local and section instances -/

section
local instance (priority := high) localSub : Add (BitVec 32) := ⟨fun a b => a - b⟩
def addLocal (a b : BitVec 32) : BitVec 32 := a + b
end

/--
error: hybrid_frontend [capability]: in LeanNativeFrontend.Models.addLocal, no realization is registered for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) localSub) a b
-/
#guard_msgs in
hybrid_frontend addLocalH from addLocal

section
variable [inst : Add (BitVec 32)]
def addVar (a b : BitVec 32) : BitVec 32 := a + b
end

/--
error: hybrid_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.Models.addVar, BitVec.instAdd, is not written as a positional argument of @LeanNativeFrontend.Models.addVar
-/
#guard_msgs in
hybrid_frontend addVarH from addVar
/--
error: hybrid_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.Models.addVar, SubAsAdd, is not written as a positional argument of @LeanNativeFrontend.Models.addVar
-/
#guard_msgs in
hybrid_frontend addVarSub from addVar (inst := SubAsAdd)
/--
error: hybrid_frontend [precondition]: the instance argument 1 of LeanNativeFrontend.Models.sum4, BitVec.instAdd, is not written as a positional argument of @LeanNativeFrontend.Models.sum4
-/
#guard_msgs in
hybrid_frontend sum4Hole from @sum4 (BitVec 32) _

-- Written with the instance, the section instance is a specialization like `sum4`.
hybrid_frontend addVarStd from @addVar BitVec.instAdd

/--
info: LeanNativeFrontend.Models.addVarStd.denote_eq (a b : BitVec 32) : addVarStd.denote [a, b] = addVar a b
-/
#guard_msgs in
#check addVarStd.denote_eq

theorem addVarStd_same : addVarStd = { params := ["a", "b"], body := .ret (.add (.var 0) (.var 1)) } :=
  rfl

end LeanNativeFrontend.Models
