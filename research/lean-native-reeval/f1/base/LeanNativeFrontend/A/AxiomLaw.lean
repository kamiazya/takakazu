import LeanNativeFrontend.A.Reify

/-!
# A, N5: a law from an axiom

A leaf module: its instances would change every module that imports it.

* `Float`: the carrier is refused before the law step, so the axiom `fakeFloatAssoc` is never
  read (as in phase 2).
* `-` on `BitVec 32`: the witness `fakeSubAssoc` is found, and the law step is refused, because
  A has a law-tagged constructor for `+` only.
* `+` on `BitVec 32` with an axiom of higher priority than `BitVec.instAssociativeHAdd`: the
  carrier is accepted, the kernel accepts the model, and the axiom check of `A/Axioms.lean`
  names `fakeAddAssoc` (the statement is true; the control is that an axiom reaches the check).
-/

namespace LeanNativeFrontend.A.AxiomLaw

@[instance] axiom fakeFloatAssoc : Std.Associative (α := Float) (· + ·)
@[instance] axiom fakeSubAssoc : Std.Associative (α := BitVec 32) (· - ·)
@[instance 2000] axiom fakeAddAssoc : Std.Associative (α := BitVec 32) (· + ·)

def fsum4 (a b c d : Float) : Float := ((a + b) + c) + d
def sub4 (a b c d : BitVec 32) : BitVec 32 := ((a - b) - c) - d
def sum4 (a b c d : BitVec 32) : BitVec 32 := ((a + b) + c) + d

/--
error: a_frontend [precondition]: the value of LeanNativeFrontend.A.AxiomLaw.fsum4 is not written with its parameters, or its result is not BitVec 32 or UInt32
-/
#guard_msgs in
a_frontend fsum4Re from fsum4 reassociating
/--
error: a_frontend [capability]: in LeanNativeFrontend.A.AxiomLaw.sub4, no law-tagged constructor for the operation
  @HSub.hSub (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHSub (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@BitVec.instSub (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
-/
#guard_msgs in
a_frontend sub4Re from sub4 reassociating
/--
info: a_frontend: LeanNativeFrontend.A.AxiomLaw.sum4: reassociated with the witness fakeAddAssoc
-/
#guard_msgs in
a_frontend sum4Ax from sum4 reassociating

run_meta do
  for n in [`fsum4Re, `sub4Re] do
    for d in [`LeanNativeFrontend.A.AxiomLaw ++ n, `LeanNativeFrontend.A.AxiomLaw ++ n ++ `denote_eq] do
      if (← Lean.getEnv).contains d then throwError "{d} is in the environment"

end LeanNativeFrontend.A.AxiomLaw
