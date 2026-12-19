import LeanNativeFrontend.Entries
import Evidentc.Frontend.Reify

/-!
# H-C2: a new realization is one registered theorem

Two definitions that today's `model_frontend` treats differently, and that the hybrid refuses
until a theorem is registered for their exact operation: `addSame` uses an instance that is
definitionally equal to the standard one (`model_frontend` accepts it, identifying instances up
to defeq); `addFn` calls `BitVec.add` directly (`model_frontend` refuses it: `binOps` has no
entry, and adding one is an edit of `Reify.lean`). After one theorem each with
`@[hybrid_realizes]`, both are accepted, with no edit of the walker, the boundary or a proof.
-/

namespace LeanNativeFrontend.Extension

open Evidentc.Frontend

/--
warning: Definition `LeanNativeFrontend.Extension.AddViaMethod` of class type is semireducible. Most type class instances should be instance-reducible, so consider marking this
definition with `@[instance_reducible]`. If it is intentionally semireducible, this warning can be disabled with `set_option warn.classDefReducibility false`.
-/
#guard_msgs in
def AddViaMethod : Add (BitVec 32) := ⟨BitVec.add⟩

def addSame (a b : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ AddViaMethod) a b
def addFn (a b : BitVec 32) : BitVec 32 := BitVec.add a b

/--
error: hybrid_frontend [capability]: in LeanNativeFrontend.Extension.addSame, no realization is registered for
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) AddViaMethod) a b
-/
#guard_msgs in
hybrid_frontend addSameBefore from addSame
/--
error: hybrid_frontend [capability]: in LeanNativeFrontend.Extension.addFn, no realization is registered for
  @BitVec.add (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) a b
-/
#guard_msgs in
hybrid_frontend addFnBefore from addFn

-- Today: `addSame` accepted, `addFn` refused.
model_frontend addSameModel from addSame
/--
error: model_frontend: in LeanNativeFrontend.Extension.addFn, unsupported term
  a.add b
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
-/
#guard_msgs in
model_frontend addFnModel from addFn

-- The kernel checks a certificate up to definitional equality: the standard `Entries.add`
-- also proves the node of `addSame`. That the hybrid names `AddViaMethod`, not the standard
-- instance, is decided by its matcher (`Shape.match?`), not by the kernel.
theorem addSame_by_std (a b : BitVec 32) :
    (Exp.add (.var 0) (.var 1) : Exp 2).denote [a, b] = addSame a b :=
  LeanNativeFrontend.Entries.add [a, b] (.var 0) (.var 1) a b rfl rfl

variable {n : Nat} (ρ : List (BitVec 32)) (a b : Exp n) (x y : BitVec 32)

@[hybrid_realizes] theorem add_viaMethod (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.add a b).denote ρ = @HAdd.hAdd _ _ _ (@instHAdd _ AddViaMethod) x y := by subst ha hb; rfl

@[hybrid_realizes] theorem add_fn (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.add a b).denote ρ = BitVec.add x y := by subst ha hb; rfl

hybrid_frontend addSameH from addSame
hybrid_frontend addFnH from addFn

/--
info: LeanNativeFrontend.Extension.addSameH.denote_eq (a b : BitVec 32) : addSameH.denote [a, b] = addSame a b
-/
#guard_msgs in
#check addSameH.denote_eq
/--
info: LeanNativeFrontend.Extension.addFnH.denote_eq (a b : BitVec 32) : addFnH.denote [a, b] = addFn a b
-/
#guard_msgs in
#check addFnH.denote_eq

theorem addSameH_same : addSameH = addSameModel := rfl

theorem addFnH_program :
    addFnH.toProgram = .ok { params := ["a", "b"], body := [], result := .add (.var "a") (.var "b") } :=
  rfl

end LeanNativeFrontend.Extension
