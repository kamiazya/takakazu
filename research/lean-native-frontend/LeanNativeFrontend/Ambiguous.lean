import LeanNativeFrontend.Entries

/-!
# N6 ambiguous registration, N9 stale entries, and the kind of a registration

A leaf module: the entries it registers would change every module that imports it.

* **N6.** A second theorem for the same operation as `Entries.add`: a definition using `+` is
  refused, naming both theorems.
* **Kinds.** `local` and `scoped` registrations are refused: they would change a realization
  inside one section or namespace without a trace in the evidence.
* **N9.** A registration whose statement does not have the template's shape is refused at
  registration. The registry stores only the head constant and the theorem's name, and reads
  the shape again from the statement at every use, so an entry cannot keep an old statement;
  an entry forced into the extension without the attribute is refused at use. A Lean constant
  cannot be redefined (the last control), so a definition cannot change under an entry.
-/

namespace LeanNativeFrontend.Ambiguous

open Lean Evidentc.Frontend

variable {n : Nat} (ρ : List (BitVec 32)) (a b : Exp n) (x y : BitVec 32)

@[hybrid_realizes] theorem add_again (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.add a b).denote ρ = x + y := by subst ha hb; rfl

def add2 (a b : BitVec 32) : BitVec 32 := a + b

/--
error: hybrid_frontend [internal]: in LeanNativeFrontend.Ambiguous.add2, the realizations [LeanNativeFrontend.Entries.add,
 LeanNativeFrontend.Ambiguous.add_again] all match
  @HAdd.hAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
    (@instHAdd (BitVec (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
      (@BitVec.instAdd (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
    a b
-/
#guard_msgs in
hybrid_frontend add2H from add2

theorem add_local (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.xor a b).denote ρ = x ^^^ y := by subst ha hb; rfl

/--
error: hybrid_realizes: LeanNativeFrontend.Ambiguous.add_local: only a global registration is accepted
-/
#guard_msgs in
attribute [local hybrid_realizes] add_local
/--
error: hybrid_realizes: LeanNativeFrontend.Ambiguous.add_local: only a global registration is accepted
-/
#guard_msgs in
attribute [scoped hybrid_realizes] add_local

theorem comm (x y : BitVec 32) : x * y = y * x := BitVec.mul_comm x y

/--
error: hybrid_frontend [internal]: the theorem LeanNativeFrontend.Ambiguous.comm does not have the shape of a realization: the left side is not (C a₁ … aₖ).denote ρ
-/
#guard_msgs in
attribute [hybrid_realizes] comm

run_cmd modifyEnv (LeanNativeFrontend.realizesExt.addEntry · { head := ``HMul.hMul, thm := ``comm })

def mul2 (a b : BitVec 32) : BitVec 32 := a * b

/--
error: hybrid_frontend [internal]: the theorem LeanNativeFrontend.Ambiguous.comm does not have the shape of a realization: the left side is not (C a₁ … aₖ).denote ρ
-/
#guard_msgs in
hybrid_frontend mul2H from mul2

/--
error: `LeanNativeFrontend.Ambiguous.add2` has already been declared
-/
#guard_msgs in
def add2 (a b : BitVec 32) : BitVec 32 := a - b

end LeanNativeFrontend.Ambiguous
