import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries

/-!
# C′: the controls P1–P6 of `PHASE3.md` 4.2, the review probes, and rollback

Uses C's registry as `Entries.lean` leaves it (the standard `BitVec 32` operations only), so
nothing is registered for `SubAsAdd`, `inferInstanceAs …`, `AddViaMethod` or `localSub`.
-/

namespace LeanNativeFrontend.CPrimeModels
open Lean Elab Evidentc.Frontend

section
variable [inst : Add (BitVec 32)]
def addVar (a b : BitVec 32) : BitVec 32 := a + b
end

set_option warn.classDefReducibility false in
def SubAsAdd : Add (BitVec 32) := ⟨fun a b => a - b⟩
set_option warn.classDefReducibility false in
def AddViaMethod : Add (BitVec 32) := ⟨BitVec.add⟩

section
local instance (priority := high) localSub : Add (BitVec 32) := ⟨fun a b => a - b⟩
def addLocal (a b : BitVec 32) : BitVec 32 := a + b
end

/-- `n` and `n.denote_eq` are not in the environment. -/
def absentAll (ns : List Name) : MetaM Unit := do
  for n in ns do
    let n := `LeanNativeFrontend.CPrimeModels ++ n
    for m in [n, n ++ `denote_eq] do
      if (← getEnv).contains m then throwError "{m} was left in the environment"

/-! ## The premise of 4.2, pinned: one term; only the record before instantiation differs -/

run_elab do
  let forms ← [← `(@addVar BitVec.instAdd), ← `(addVar (inst := BitVec.instAdd)), ← `(addVar)].mapM
    fun (s : TSyntax `term) => do
      let e ← Term.elabTerm s none
      Term.synthesizeSyntheticMVarsNoPostponing
      return ((e.getArg! 0).consumeMData.isMVar, ← instantiateMVars e)
  unless forms.all (·.2 == forms[0]!.2) && forms.map (·.1) == [false, false, true] do
    throwError "4.2: the three forms are not one term with one argument not written"

/-! ## P1–P6 -/

cprime_frontend addVarP1 from @addVar BitVec.instAdd
cprime_frontend addVarP2 from addVar (inst := BitVec.instAdd)
theorem p2_same : addVarP2 = addVarP1 := rfl
theorem p1_program : addVarP1 = { params := ["a", "b"], body := .ret (.add (.var 0) (.var 1)) } := rfl
/--
info: LeanNativeFrontend.CPrimeModels.addVarP1.denote_eq (a b : BitVec 32) : addVarP1.denote [a, b] = addVar a b
-/
#guard_msgs in #check addVarP1.denote_eq
/--
info: LeanNativeFrontend.CPrimeModels.addVarP2.denote_eq (a b : BitVec 32) : addVarP2.denote [a, b] = addVar a b
-/
#guard_msgs in #check addVarP2.denote_eq

/--
error: cprime_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.CPrimeModels.addVar, BitVec.instAdd, is not written
-/
#guard_msgs in cprime_frontend addVarP3 from addVar
/--
error: hybrid_frontend [capability]: in LeanNativeFrontend.CPrimeModels.addVar, no realization is registered for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) SubAsAdd) a b
-/
#guard_msgs in cprime_frontend addVarP4 from addVar (inst := SubAsAdd)
/--
error: hybrid_frontend [capability]: in LeanNativeFrontend.CPrimeModels.addVar, no realization is registered for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@Add.mk (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
        (@BitVec.add (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))))
    a b
-/
#guard_msgs in cprime_frontend addVarP5 from addVar (inst := inferInstanceAs (Add (BitVec 32)))
/--
error: hybrid_frontend [capability]: in LeanNativeFrontend.CPrimeModels.addVar, no realization is registered for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) AddViaMethod) a b
-/
#guard_msgs in cprime_frontend addVarP5' from addVar (inst := AddViaMethod)
/--
error: hybrid_frontend [capability]: in LeanNativeFrontend.CPrimeModels.addLocal, no realization is registered for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) localSub) a b
-/
#guard_msgs in cprime_frontend addLocalP6 from addLocal

/-! ## Review probes t1, t2, t3, t6, t7 (inputs as in `A/Models.lean`) -/

def h (_p : Add (BitVec 32) × Nat) [inst : Add (BitVec 32)] (a b : BitVec 32) : BitVec 32 := a + b
section
variable [i : Add (BitVec 32)] [j : Add (BitVec 32)]
def addMix (a b : BitVec 32) : BitVec 32 :=
  @HAdd.hAdd _ _ _ (@instHAdd _ i) a (@HAdd.hAdd _ _ _ (@instHAdd _ j) a b)
end

/--
error: cprime_frontend [precondition]: the instance argument 1 of LeanNativeFrontend.CPrimeModels.addMix, BitVec.instAdd, is not written
-/
#guard_msgs in cprime_frontend t1 from @addMix (BitVec.instAdd : Add (BitVec 32)) _
/--
error: cprime_frontend [precondition]: the instance argument 1 of LeanNativeFrontend.CPrimeModels.h, BitVec.instAdd, is not written
-/
#guard_msgs in cprime_frontend t2 from h (BitVec.instAdd, 0)
/--
error: cprime_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.CPrimeModels.addVar, ?m.1, is not written
-/
#guard_msgs in cprime_frontend t3 from addVar (inst := _)
/--
error: cprime_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.CPrimeModels.addMix, BitVec.instAdd, is not written
-/
#guard_msgs in cprime_frontend t6 from @addMix _ BitVec.instAdd
-- t7 is an ascription, so the form gate refuses it before the record is read.
/--
error: cprime_frontend [precondition]: the form of the specification of LeanNativeFrontend.CPrimeModels.addVar cannot be identified: only LeanNativeFrontend.CPrimeModels.addVar or @LeanNativeFrontend.CPrimeModels.addVar, possibly applied to positional or named arguments, is read
-/
#guard_msgs in cprime_frontend t7 from
  (addVar : (let _x := (BitVec.instAdd : Add (BitVec 32)); BitVec 32 → BitVec 32 → BitVec 32))
-- Both instance arguments written: accepted.
cprime_frontend addMixBoth from @addMix BitVec.instAdd BitVec.instAdd

/-! ## An instance supplied through a macro -/

macro "stdAdd" : term => `(BitVec.instAdd)
macro "autoAdd" : term => `(inferInstance)
cprime_frontend macroStd from addVar (inst := stdAdd)
cprime_frontend macroStdPos from @addVar stdAdd
theorem macro_same : macroStd = addVarP1 ∧ macroStdPos = addVarP1 := ⟨rfl, rfl⟩
-- `autoAdd` elaborates to `@inferInstance _ ?m`: not a metavariable at the argument's position,
-- so the L4 rule counts it as written; the walker refuses it (L1), naming `inferInstance`.
/--
error: hybrid_frontend [capability]: in LeanNativeFrontend.CPrimeModels.addVar, no realization is registered for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@inferInstance (Add (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
        (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))))
    a b
-/
#guard_msgs in cprime_frontend macroAuto from addVar (inst := autoAdd)

/-! ## Found in review: forms that instantiate the record, and class-typed defaults -/

-- `haveI` instantiates metavariables before it returns: the record shows no metavariable for
-- the unwritten argument. This is why the form gate exists.
run_elab do
  let e ← Term.elabTerm (← `(haveI _x : Nat := 0; addVar)) none
  unless e.isAppOfArity ``addVar 1 && !(e.getArg! 0).isMVar do
    throwError "haveI no longer instantiates the unwritten instance argument"
/--
error: cprime_frontend [precondition]: the form of the specification of LeanNativeFrontend.CPrimeModels.addVar cannot be identified: only LeanNativeFrontend.CPrimeModels.addVar or @LeanNativeFrontend.CPrimeModels.addVar, possibly applied to positional or named arguments, is read
-/
#guard_msgs in cprime_frontend hv from haveI _x : Nat := 0; addVar
/--
error: cprime_frontend [precondition]: the form of the specification of LeanNativeFrontend.CPrimeModels.addVar cannot be identified: only LeanNativeFrontend.CPrimeModels.addVar or @LeanNativeFrontend.CPrimeModels.addVar, possibly applied to positional or named arguments, is read
-/
#guard_msgs in cprime_frontend h0 from haveI := (); addVar
/--
error: cprime_frontend [precondition]: the form of the specification of LeanNativeFrontend.CPrimeModels.addVar cannot be identified: only LeanNativeFrontend.CPrimeModels.addVar or @LeanNativeFrontend.CPrimeModels.addVar, possibly applied to positional or named arguments, is read
-/
#guard_msgs in cprime_frontend lv from letI _x : Nat := 0; addVar
/--
error: cprime_frontend [precondition]: the form of the specification of LeanNativeFrontend.CPrimeModels.addVar cannot be identified: only LeanNativeFrontend.CPrimeModels.addVar or @LeanNativeFrontend.CPrimeModels.addVar, possibly applied to positional or named arguments, is read
-/
#guard_msgs in cprime_frontend l0 from letI := (); addVar
/--
error: cprime_frontend [precondition]: the form of the specification of LeanNativeFrontend.CPrimeModels.addVar cannot be identified: only LeanNativeFrontend.CPrimeModels.addVar or @LeanNativeFrontend.CPrimeModels.addVar, possibly applied to positional or named arguments, is read
-/
#guard_msgs in cprime_frontend byAsc from (by exact addVar : BitVec 32 → BitVec 32 → BitVec 32)

def addOpt (inst : Add (BitVec 32) := BitVec.instAdd) (a b : BitVec 32) : BitVec 32 :=
  @HAdd.hAdd _ _ _ (@instHAdd _ inst) a b
def addAuto (inst : Add (BitVec 32) := by exact BitVec.instAdd) (a b : BitVec 32) : BitVec 32 :=
  @HAdd.hAdd _ _ _ (@instHAdd _ inst) a b
/--
error: cprime_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.CPrimeModels.addOpt has a default value, so whether it was written cannot be identified
-/
#guard_msgs in cprime_frontend opt from addOpt
/--
error: cprime_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.CPrimeModels.addAuto has a default value, so whether it was written cannot be identified
-/
#guard_msgs in cprime_frontend auto from addAuto
-- Over-refusal: the instance is written, but the parameter has a default value.
/--
error: cprime_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.CPrimeModels.addOpt has a default value, so whether it was written cannot be identified
-/
#guard_msgs in cprime_frontend optW from addOpt BitVec.instAdd
-- Over-refusal: a tactic block is elaborated later, so the record holds a metavariable.
/--
error: cprime_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.CPrimeModels.addVar, BitVec.instAdd, is not written
-/
#guard_msgs in cprime_frontend tacN from addVar (inst := by exact BitVec.instAdd)
/--
error: cprime_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.CPrimeModels.addVar, BitVec.instAdd, is not written
-/
#guard_msgs in cprime_frontend tacP from @addVar (by exact BitVec.instAdd)

-- A macro on the head itself (second review). The gate reads the specification after macro
-- expansion and refuses a macro on the identifier `f`, so neither `haveI` is hidden.
section
variable [inst : Add (BitVec 32)]
def addVar2 (a b : BitVec 32) : BitVec 32 := a + b
def addVar3 (a b : BitVec 32) : BitVec 32 := a + b
end
macro_rules | `(addVar2) => `(haveI := (); @addVar2 _)
macro_rules | `(addVar3 $args*) => `(haveI := (); @addVar3 _ $args*)
/--
error: cprime_frontend [precondition]: the form of the specification of LeanNativeFrontend.CPrimeModels.addVar2 cannot be identified: only LeanNativeFrontend.CPrimeModels.addVar2 or @LeanNativeFrontend.CPrimeModels.addVar2, possibly applied to positional or named arguments, is read
-/
#guard_msgs in cprime_frontend g8 from addVar2
/--
error: cprime_frontend [precondition]: the form of the specification of LeanNativeFrontend.CPrimeModels.addVar3 cannot be identified: only LeanNativeFrontend.CPrimeModels.addVar3 or @LeanNativeFrontend.CPrimeModels.addVar3, possibly applied to positional or named arguments, is read
-/
#guard_msgs in cprime_frontend g9 from addVar3 (a := 1)
-- After expansion, parentheses and a macro for the written form pass the gate.
/--
error: cprime_frontend [precondition]: the instance argument 0 of LeanNativeFrontend.CPrimeModels.addVar, BitVec.instAdd, is not written
-/
#guard_msgs in cprime_frontend paren from (addVar)
macro "gatedW" : term => `(addVar (inst := BitVec.instAdd))
cprime_frontend gatedWP from gatedW
theorem gatedW_same : gatedWP = addVarP1 := rfl

/-! ## M2 through C′ (the law step is C's) -/

def sum4 {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + d
/--
info: hybrid_frontend: LeanNativeFrontend.CPrimeModels.sum4: reassociated with the witness @BitVec.instAssociativeHAdd
  (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))
-/
#guard_msgs in cprime_frontend sum4Re from @sum4 (BitVec 32) BitVec.instAdd reassociating
/--
info: LeanNativeFrontend.CPrimeModels.sum4Re.denote_eq (a b c d : BitVec 32) : sum4Re.denote [a, b, c, d] = sum4 a b c d
-/
#guard_msgs in #check sum4Re.denote_eq

/-! ## Rollback: the theorem's name is taken, so `addDecl` fails after the model was added -/

theorem clash.denote_eq : True := trivial
/--
error: (kernel) constant has already been declared 'LeanNativeFrontend.CPrimeModels.clash.denote_eq'
-/
#guard_msgs in set_option Elab.async false in cprime_frontend clash from @addVar BitVec.instAdd
run_meta if (← getEnv).contains `LeanNativeFrontend.CPrimeModels.clash then
  throwError "the model clash was left in the environment"

/-! ## A default instance -/

def addG {α : Type} [Add α] (a b : α) : α := a + b
/--
error: typeclass instance problem is stuck
  Add ?m.1

Note: Lean will not try to resolve this typeclass instance problem because the type argument to `Add` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.

Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.
-/
#guard_msgs in cprime_frontend dflt0 from addG
-- A default instance for `Add (BitVec 32)` fills both `α` and the instance argument when the
-- type is not otherwise determined. (`attribute [default_instance] BitVec.instAdd` leaves the
-- width open: `@BitVec.instAdd ?n`.) Kept last: later `+` on `BitVec 32` would find it.
@[default_instance] instance std32 : Add (BitVec 32) := BitVec.instAdd
run_elab do
  let e ← Term.elabTerm (← `(addG)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let s ← instantiateMVars e
  unless s.isAppOfArity ``addG 2 && s.getArg! 1 == mkConst ``std32 && !s.hasMVar &&
      (e.getArg! 1).isMVar do
    throwError "the default instance did not fill the instance argument of addG"
/--
error: cprime_frontend [precondition]: the instance argument 1 of LeanNativeFrontend.CPrimeModels.addG, std32, is not written
-/
#guard_msgs in cprime_frontend dflt from addG
/--
error: cprime_frontend [precondition]: the instance argument 1 of LeanNativeFrontend.CPrimeModels.addG, std32, is not written
-/
#guard_msgs in cprime_frontend dflt2 from @addG _ _

/-! ## No refused control left a declaration; the accepted ones use the standard axioms only -/

run_meta absentAll [`addVarP3, `addVarP4, `addVarP5, `addVarP5', `addLocalP6, `t1, `t2, `t3, `t6,
  `t7, `macroAuto, `dflt0, `dflt, `dflt2, `hv, `h0, `lv, `l0, `byAsc, `opt, `auto, `optW, `tacN,
  `tacP, `g8, `g9, `paren]

run_meta do
  for n in [`addVarP1, `addVarP2, `addMixBoth, `macroStd, `macroStdPos, `gatedWP, `sum4Re] do
    let n := `LeanNativeFrontend.CPrimeModels ++ n ++ `denote_eq
    let ax ← collectAxioms n
    unless ax.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "{n} depends on {ax}"

end LeanNativeFrontend.CPrimeModels
