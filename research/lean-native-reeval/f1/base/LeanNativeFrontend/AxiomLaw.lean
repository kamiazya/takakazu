import LeanNativeFrontend.Entries

/-!
# N5: a law from an axiom

An `axiom` declared as a `Std.Associative` instance is found by instance synthesis like a
theorem. For subtraction on `BitVec 32` (false: the axiom is inconsistent) the reassociation
elaborates and the kernel accepts the certificate; the axiom check of `Axioms.lean` names
`fakeSubAssoc`. For `Float`, the law step passes and the carrier is refused. A leaf module.
-/

namespace LeanNativeFrontend.AxiomLaw

@[instance] axiom fakeSubAssoc : Std.Associative (α := BitVec 32) (· - ·)

def sub4 (a b c d : BitVec 32) : BitVec 32 := ((a - b) - c) - d

/--
info: hybrid_frontend: LeanNativeFrontend.AxiomLaw.sub4: reassociated with the witness fakeSubAssoc
-/
#guard_msgs in
hybrid_frontend sub4Re from sub4 reassociating

@[instance] axiom fakeFloatAssoc : Std.Associative (α := Float) (· + ·)

def fsum4 (a b c d : Float) : Float := ((a + b) + c) + d

/--
info: hybrid_frontend: LeanNativeFrontend.AxiomLaw.fsum4: reassociated with the witness fakeFloatAssoc
---
error: hybrid_frontend [precondition]: the value of LeanNativeFrontend.AxiomLaw.fsum4 is not written with its parameters, or its result is not BitVec 32
-/
#guard_msgs in
hybrid_frontend fsum4Re from fsum4 reassociating

end LeanNativeFrontend.AxiomLaw
