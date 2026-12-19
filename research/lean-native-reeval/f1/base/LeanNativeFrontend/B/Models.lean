import LeanNativeFrontend.B.Walk
import Evidentc.Frontend.Negative

/-!
# B: M1, M2, the controls N1–N10 and P1–P6, and the additions of K6

**M1.** `sub2`, `masked` and `shiftBy` of `Evidentc.Frontend.Negative` give the same
`Ir.Program` as `model_frontend` followed by `Model.toProgram` (`m1_*`, by `rfl`); `shadow` is
refused with the same message (`boundTwiceMessage`). `masked` reaches Rust and WGSL through the
existing lowering theorems.

**M2.** `sum4` at `BitVec 32` with `BitVec.instAdd`, reassociated with the witness found for that
exact `+`; the witness is a constant of the proof (`sum4_witness`), and `rfl` does not prove it.

**K6.** A conditional `if a < b then t else f` (the IR's `select .lt`) and `UInt32` with `+` (the
second statement template, through `UInt32.toBitVec`).

**Controls** as numbered in PHASE1.md 4.5 and PHASE3.md 4.2. For every refused control,
`absentAll` at the end checks that no declaration was left. N5 is in `B/Axioms.lean`.
-/

namespace LeanNativeFrontend.B.Models

open Lean Evidentc Evidentc.Frontend Evidentc.Frontend.Negative

/-- No declaration named `n`, nor `n.eval_eq`, is in the environment. -/
def absentAll (ns : List Name) : MetaM Unit := do
  for n in ns do
    for d in [n, n ++ `eval_eq] do
      if (← getEnv).contains d then throwError "{d} is in the environment"

/-! ## M1 -/

b_frontend sub2B from sub2
b_frontend maskedB from masked
b_frontend shiftByB from shiftBy

theorem m1_sub2 : sub2Model.toProgram = .ok sub2B := rfl
theorem m1_masked : maskedModel.toProgram = .ok maskedB := rfl
theorem m1_shiftBy : shiftByModel.toProgram = .ok shiftByB := rfl

/-- info: LeanNativeFrontend.B.Models.sub2B.eval_eq (a b : BitVec 32) : sub2B.eval [a, b] = some (sub2 a b) -/
#guard_msgs in #check sub2B.eval_eq
/-- info: LeanNativeFrontend.B.Models.maskedB.eval_eq (x y : BitVec 32) : maskedB.eval [x, y] = some (masked x y) -/
#guard_msgs in #check maskedB.eval_eq
/-- info: LeanNativeFrontend.B.Models.shiftByB.eval_eq (x y : BitVec 32) : shiftByB.eval [x, y] = some (shiftBy x y) -/
#guard_msgs in #check shiftByB.eval_eq

-- N1 (binding): refused with the message of the existing translation (`shadow_rejected`).
/--
error: b_frontend [precondition]: model-frontend: the name x is bound twice; the IR reads a variable by name, so rename one binding
-/
#guard_msgs in b_frontend shadowB from shadow

theorem maskedB_checked : maskedB.checked = true := Model.toChecked_checked (m1_masked ▸ masked_accepted)

theorem masked_rust (x y : BitVec 32) : (maskedB.toRust "masked").eval [x, y] = some (masked x y) :=
  (Ir.Program.toRust?_eval "masked" maskedB _ (by simp [Ir.Program.toRust?, maskedB_checked]) [x, y]).trans
    (maskedB.eval_eq x y)

theorem masked_wgsl (x y : BitVec 32) : (maskedB.toWgsl "masked").eval [x, y] = some (masked x y) :=
  (Ir.Program.toWgsl?_eval "masked" maskedB _ (by simp [Ir.Program.toWgsl?, maskedB_checked]) [x, y]).trans
    (maskedB.eval_eq x y)

/-! ## M2 -/

def sum4 {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + d
/-- Not a model: the other definition of the type of `sum4` that fault F6 (`phase3/faults/B-F6.diff`)
resolves `sum4` to. -/
def sum4Dup {α : Type u} [Add α] (a _b c d : α) : α := ((a + a) + c) + d

b_frontend sum4B from @sum4 (BitVec 32) BitVec.instAdd
/--
info: b_frontend: LeanNativeFrontend.B.Models.sum4: reassociated with the witness @BitVec.instAssociativeHAdd
  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
-/
#guard_msgs in b_frontend sum4Re from @sum4 (BitVec 32) BitVec.instAdd reassociating

/-- info: LeanNativeFrontend.B.Models.sum4Re.eval_eq (a b c d : BitVec 32) : sum4Re.eval [a, b, c, d] = some (sum4 a b c d) -/
#guard_msgs in #check sum4Re.eval_eq
/-- info: LeanNativeFrontend.B.Models.sum4B.eval_eq (a b c d : BitVec 32) : sum4B.eval [a, b, c, d] = some (sum4 a b c d) -/
#guard_msgs in #check sum4B.eval_eq

-- The statement names the instance (hidden by the default printing), compared as an `Expr`
-- (`==`, not up to definitional equality): the unfolded sum, equal by `rfl`, does not pass.
run_elab do
  let same (t : TSyntax `term) : Elab.TermElabM Bool := do
    let e ← instantiateMVars (← Elab.Term.elabTerm t none)
    return e == (← getConstInfo ``sum4Re.eval_eq).type
  unless ← same (← `(∀ a b c d : BitVec 32,
      sum4Re.eval [a, b, c, d] = some (@sum4 (BitVec 32) BitVec.instAdd a b c d))) do
    throwError "the statement of sum4Re.eval_eq is not the expected Expr"
  if ← same (← `(∀ a b c d : BitVec 32, sum4Re.eval [a, b, c, d] = some (((a + b) + c) + d))) then
    throwError "the comparison does not tell the unfolded sum apart"

theorem sum4Re_program : sum4Re =
    { params := ["a", "b", "c", "d"], body := [],
      result := .add (.add (.var "a") (.var "b")) (.add (.var "c") (.var "d")) } := rfl

-- `rfl` alone does not prove the reassociated program.
/--
error: Type mismatch
  rfl
has type
  ?m.20 = ?m.20
but is expected to have type
  sum4Re.eval [a, b, c, d] = some (sum4 a b c d)
-/
#guard_msgs in
example (a b c d : BitVec 32) : sum4Re.eval [a, b, c, d] = some (sum4 a b c d) := by exact rfl

theorem sum4Re_checked : sum4Re.checked = true := by decide

theorem sum4_rust (a b c d : BitVec 32) :
    (sum4Re.toRust "sum4").eval [a, b, c, d] = some (sum4 a b c d) :=
  (Ir.Program.toRust?_eval "sum4" sum4Re _ (by simp [Ir.Program.toRust?, sum4Re_checked]) _).trans
    (sum4Re.eval_eq a b c d)

theorem sum4_wgsl (a b c d : BitVec 32) :
    (sum4Re.toWgsl "sum4").eval [a, b, c, d] = some (sum4 a b c d) :=
  (Ir.Program.toWgsl?_eval "sum4" sum4Re _ (by simp [Ir.Program.toWgsl?, sum4Re_checked]) _).trans
    (sum4Re.eval_eq a b c d)

-- `sum4_witness`: the witness is a constant of the reassociated proof, not of the other.
run_meta do
  let uses (n : Name) : MetaM Bool := do
    return ((← getConstInfo n).value? (allowOpaque := true)).any
      (·.getUsedConstants.contains ``BitVec.instAssociativeHAdd)
  unless (← uses ``sum4Re.eval_eq) && !(← uses ``sum4B.eval_eq) do
    throwError "sum4_witness: the witness is not where expected"

/-! ## N2: type and scope -/

/--
error: b_frontend [precondition]: the parameter b of Evidentc.Frontend.Negative.typed has type
  Bool
not BitVec 32
-/
#guard_msgs in b_frontend typedB from typed
/--
error: b_frontend [precondition]: in Evidentc.Frontend.Negative.natLet, the let k has type
  Nat
not BitVec 32
-/
#guard_msgs in b_frontend natLetB from natLet

def b16 (x : BitVec 16) : BitVec 16 := x + x

/--
error: b_frontend [precondition]: the value of LeanNativeFrontend.B.Models.b16 is not written with its parameters, or its result is not BitVec 32 or UInt32
-/
#guard_msgs in b_frontend b16B from b16

/-! ## N3: the wrong instance -/

set_option warn.classDefReducibility false in
def SubAsAdd : Add (BitVec 32) := ⟨fun a b => a - b⟩

def addOdd (a b : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ SubAsAdd) a b

/--
error: b_frontend [capability]: in LeanNativeFrontend.B.Models.addOdd, the operation
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) SubAsAdd) a b
is not the standard operation LeanNativeFrontend.B.Ref.add (its type or instance arguments differ)
-/
#guard_msgs in b_frontend addOddB from addOdd

/-! ## N4: a law without a witness -/

def sub4 (a b c d : BitVec 32) : BitVec 32 := ((a - b) - c) - d
def fsum4 (a b c d : Float) : Float := ((a + b) + c) + d

/--
error: b_frontend [evidence]: in LeanNativeFrontend.B.Models.sub4, no Std.Associative witness for the operation
  @HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
-/
#guard_msgs in b_frontend sub4Re from sub4 reassociating
/--
error: b_frontend [evidence]: in LeanNativeFrontend.B.Models.fsum4, no Std.Associative witness for the operation
  @HAdd.hAdd Float Float Float (@instHAdd Float instAddFloat)
-/
#guard_msgs in b_frontend fsum4Re from fsum4 reassociating

/-! ## N6: two rows for the same operation (B has no registry; the table is an argument) -/

/--
error: b_frontend [internal]: in n6, the rows [(LeanNativeFrontend.B.Ref.add, Evidentc.Ir.Expr.add),
 (LeanNativeFrontend.B.Ref.add, Evidentc.Ir.Expr.or)] all match
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
    ?m.1 ?m.1
-/
#guard_msgs in
run_meta do
  let x ← Meta.mkFreshExprMVar bv32
  discard <| walk `n6 { bv32C with rows := table ++ [⟨``Ref.add, ``Ir.Expr.or, #[], none⟩] } #[] (← Meta.mkAppM ``HAdd.hAdd #[x, x])

/-! ## N7: unsupported, opaque and unknown terms -/

-- `Negative.cond` (`if x < 5`) is in the fragment since K6; a conditional outside it is `≤`.
def condLe (x : BitVec 32) : BitVec 32 := if x ≤ 5 then x else 0

/--
error: b_frontend [capability]: in LeanNativeFrontend.B.Models.condLe, the operation
  @ite (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@LE.le (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@instLEBitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) x
      (@OfNat.ofNat (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) (nat_lit 5)
        (@BitVec.instOfNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) (nat_lit 5))))
    (@instDecidableLeBitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) x
      (@OfNat.ofNat (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) (nat_lit 5)
        (@BitVec.instOfNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) (nat_lit 5))))
    x
    (@OfNat.ofNat (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) (nat_lit 0)
      (@BitVec.instOfNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) (nat_lit 0)))
is not the standard operation LeanNativeFrontend.B.Ref.ltSelect (its type or instance arguments differ)
-/
#guard_msgs in b_frontend condLeB from condLe
/--
error: b_frontend [capability]: in Evidentc.Frontend.Negative.callsRotl, unsupported term
  rotl x (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))
-/
#guard_msgs in b_frontend callsRotlB from callsRotl
/--
error: b_frontend [capability]: in Evidentc.Frontend.Negative.innerLet, unsupported term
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
#guard_msgs in b_frontend innerLetB from innerLet
/--
error: b_frontend [precondition]: the value of Evidentc.Frontend.Negative.pointFree is not written with its parameters, or its result is not BitVec 32 or UInt32
-/
#guard_msgs in b_frontend pointFreeB from pointFree

opaque secret : BitVec 32 → BitVec 32
def callsSecret (x : BitVec 32) : BitVec 32 := secret x
def shl3 (x : BitVec 32) : BitVec 32 := x <<< 3

/--
error: b_frontend [capability]: LeanNativeFrontend.B.Models.secret is not a definition with a value (opaque or partial)
-/
#guard_msgs in b_frontend secretB from secret
/--
error: b_frontend [capability]: in LeanNativeFrontend.B.Models.callsSecret, unsupported term
  secret x
-/
#guard_msgs in b_frontend callsSecretB from callsSecret
/--
error: b_frontend [capability]: in LeanNativeFrontend.B.Models.shl3, the operation
  @HShiftLeft.hShiftLeft (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) Nat
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@BitVec.instHShiftLeftNat (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) x
    (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
is not the standard operation LeanNativeFrontend.B.Ref.shlBy (its type or instance arguments differ)
-/
#guard_msgs in b_frontend shl3B from shl3

/-! ## N8: the narrowed domain -/

theorem shiftByB_unchecked : shiftByB.checked = false := by decide
theorem shiftByB_refused : shiftByB.toRust? "shiftBy" = .error Ir.Program.uncheckedMessage := by
  simp [Ir.Program.toRust?, shiftByB_unchecked]

/-! ## N10 and P1–P6: local, section and named instances -/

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

-- PHASE3.md 4.2, pinned before B relies on it: the three spellings elaborate to the same term;
-- only the elaboration record tells them apart (a metavariable for the argument not written, L4).
run_elab do
  let forms ← [← `(@addVar BitVec.instAdd), ← `(addVar (inst := BitVec.instAdd)), ← `(addVar)].mapM
    fun (s : TSyntax `term) => do
      let e ← Elab.Term.elabTerm s none
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      return ((e.getArg! 0).consumeMData.isMVar, ← instantiateMVars e)
  unless forms.all (·.2 == forms[0]!.2) && forms.map (·.1) == [false, false, true] do
    throwError "4.2: the three forms are not one term with one argument not written"

b_frontend addVarP1 from @addVar BitVec.instAdd
b_frontend addVarP2 from addVar (inst := BitVec.instAdd)
theorem p2_same : addVarP2 = addVarP1 := rfl
/--
info: LeanNativeFrontend.B.Models.addVarP1.eval_eq (a b : BitVec 32) : addVarP1.eval [a, b] = some (addVar a b)
-/
#guard_msgs in #check addVarP1.eval_eq
/--
info: LeanNativeFrontend.B.Models.addVarP2.eval_eq (a b : BitVec 32) : addVarP2.eval [a, b] = some (addVar a b)
-/
#guard_msgs in #check addVarP2.eval_eq
theorem p1_program : addVarP1 = { params := ["a", "b"], body := [], result := .add (.var "a") (.var "b") } := rfl

/--
error: b_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.B.Models.addVar, BitVec.instAdd, is not written
-/
#guard_msgs in b_frontend addVarP3 from addVar
/--
error: b_frontend [precondition]: the instance argument 1 of LeanNativeFrontend.B.Models.sum4, BitVec.instAdd, is not written
-/
#guard_msgs in b_frontend sum4Hole from @sum4 (BitVec 32) _
/--
error: b_frontend [capability]: in LeanNativeFrontend.B.Models.addVar, the operation
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) SubAsAdd) a b
is not the standard operation LeanNativeFrontend.B.Ref.add (its type or instance arguments differ)
-/
#guard_msgs in b_frontend addVarP4 from addVar (inst := SubAsAdd)
/--
error: b_frontend [capability]: in LeanNativeFrontend.B.Models.addVar, the operation
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@Add.mk (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
        (@BitVec.add (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))))
    a b
is not the standard operation LeanNativeFrontend.B.Ref.add (its type or instance arguments differ)
-/
#guard_msgs in b_frontend addVarP5 from addVar (inst := inferInstanceAs (Add (BitVec 32)))
/--
error: b_frontend [capability]: in LeanNativeFrontend.B.Models.addVar, the operation
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) AddViaMethod) a b
is not the standard operation LeanNativeFrontend.B.Ref.add (its type or instance arguments differ)
-/
#guard_msgs in b_frontend addVarP5' from addVar (inst := AddViaMethod)
/--
error: b_frontend [capability]: in LeanNativeFrontend.B.Models.addLocal, the operation
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) localSub) a b
is not the standard operation LeanNativeFrontend.B.Ref.add (its type or instance arguments differ)
-/
#guard_msgs in b_frontend addLocalP6 from addLocal

/-! ## K6: a conditional on `BitVec 32` (the IR's `select`), and `UInt32` with `+` -/

def ltSel (a b t f : BitVec 32) : BitVec 32 := if a < b then t else f
/-- A conditional under an operation and a `let`, so that the bridge is carried up by congruence. -/
def clampInc (a b : BitVec 32) : BitVec 32 :=
  let s := a + b
  (if s < a then 0xFFFFFFFE else s) + 1

b_frontend ltSelB from ltSel
b_frontend condB from Negative.cond
b_frontend clampIncB from clampInc

/-- info: LeanNativeFrontend.B.Models.ltSelB.eval_eq (a b t f : BitVec 32) : ltSelB.eval [a, b, t, f] = some (ltSel a b t f) -/
#guard_msgs in #check ltSelB.eval_eq
/-- info: LeanNativeFrontend.B.Models.clampIncB.eval_eq (a b : BitVec 32) : clampIncB.eval [a, b] = some (clampInc a b) -/
#guard_msgs in #check clampIncB.eval_eq
/--
info: LeanNativeFrontend.B.Models.condB.eval_eq (x : BitVec 32) : condB.eval [x] = some (Negative.cond x)
-/
#guard_msgs in #check condB.eval_eq

theorem ltSelB_program : ltSelB =
    { params := ["a", "b", "t", "f"], body := [],
      result := .select .lt (.var "a") (.var "b") (.var "t") (.var "f") } := rfl
theorem condB_program : condB =
    { params := ["x"], body := [], result := .select .lt (.var "x") (.lit 5) (.var "x") (.lit 0) } := rfl
theorem clampIncB_program : clampIncB =
    { params := ["a", "b"], body := [.decl "s" (.add (.var "a") (.var "b"))],
      result := .add (.select .lt (.var "s") (.var "a") (.lit 0xFFFFFFFE) (.var "s")) (.lit 1) } := rfl
theorem clampIncB_values : clampIncB.eval [0xFFFFFFF0, 0x20] = some 0xFFFFFFFF ∧
    clampIncB.eval [1, 2] = some 4 := by decide

def addU32 (a b : UInt32) : UInt32 := a + b
def subU32 (a b : UInt32) : UInt32 := a - b

b_frontend addU32B from addU32
/--
info: LeanNativeFrontend.B.Models.addU32B.eval_eq (a b : UInt32) :
  addU32B.eval [a.toBitVec, b.toBitVec] = some (addU32 a b).toBitVec
-/
#guard_msgs in #check addU32B.eval_eq
theorem addU32B_program : addU32B = { params := ["a", "b"], body := [], result := .add (.var "a") (.var "b") } :=
  rfl

/--
info: b_frontend: LeanNativeFrontend.B.Models.sum4: reassociated with the witness instAssociativeUInt32HAdd
-/
#guard_msgs in b_frontend sum4U from @sum4 UInt32 instAddUInt32 reassociating
/--
info: LeanNativeFrontend.B.Models.sum4U.eval_eq (a b c d : UInt32) :
  sum4U.eval [a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec] = some (sum4 a b c d).toBitVec
-/
#guard_msgs in #check sum4U.eval_eq
/--
error: b_frontend [capability]: in LeanNativeFrontend.B.Models.subU32, unsupported term
  @HSub.hSub UInt32 UInt32 UInt32 (@instHSub UInt32 instSubUInt32) a b
-/
#guard_msgs in b_frontend subU32B from subU32

/-! ## No refused control left a declaration (K8) -/

run_meta absentAll <| [`shadowB, `typedB, `natLetB, `b16B, `addOddB, `sub4Re, `fsum4Re, `condLeB,
  `callsRotlB, `innerLetB, `pointFreeB, `secretB, `callsSecretB, `shl3B, `addVarP3, `sum4Hole,
  `addVarP4, `addVarP5, `addVarP5', `addLocalP6, `subU32B].map (`LeanNativeFrontend.B.Models ++ ·)

end LeanNativeFrontend.B.Models
