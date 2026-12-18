import Evidentc.Frontend.Term

/-!
# The comparison arm: realization by typeclass discovery

`Realizes op` is a class whose instances give the `Exp` node of a binary operation `op` and its
correctness. Discovery by `synthInstance` (here, by elaboration) differs from the registry:

1. Two instances for the same operation: the one of higher priority is chosen, with no
   diagnostic (`overlap_silent`); the registry refuses (`Ambiguous.lean`, N6).
2. A `local` instance attribute changes the chosen node inside a section, with no trace in the
   term (`local_changes`); the registry refuses `local` registrations.
3. Identification of operations: the instance for `(· + ·)` is or is not found for an operation
   written with another, definitionally equal, `Add` instance (recorded below).
-/

namespace LeanNativeFrontend.Typeclass

open Evidentc.Frontend

class Realizes (op : BitVec 32 → BitVec 32 → BitVec 32) where
  node : {n : Nat} → Exp n → Exp n → Exp n
  sound : ∀ {n : Nat} (ρ : List (BitVec 32)) (a b : Exp n),
    (node a b).denote ρ = op (a.denote ρ) (b.denote ρ)

instance addStd : Realizes (· + ·) := ⟨.add, fun _ _ _ => rfl⟩

instance (priority := low) addSwapped : Realizes (· + ·) :=
  ⟨fun a b => .add b a, fun _ _ _ => BitVec.add_comm _ _⟩

def node2 (op : BitVec 32 → BitVec 32 → BitVec 32) [Realizes op] : Exp 2 :=
  Realizes.node (op := op) (.var 0) (.var 1)

theorem overlap_silent : node2 (· + ·) = .add (.var 0) (.var 1) := rfl

section
attribute [local instance high] addSwapped

theorem local_changes : node2 (· + ·) = .add (.var 1) (.var 0) := rfl
end

/--
warning: Definition `LeanNativeFrontend.Typeclass.AddViaMethod` of class type is semireducible. Most type class instances should be instance-reducible, so consider marking this
definition with `@[instance_reducible]`. If it is intentionally semireducible, this warning can be disabled with `set_option warn.classDefReducibility false`.
-/
#guard_msgs in
def AddViaMethod : Add (BitVec 32) := ⟨BitVec.add⟩
/--
warning: Definition `LeanNativeFrontend.Typeclass.SubAsAdd` of class type is semireducible. Most type class instances should be instance-reducible, so consider marking this
definition with `@[instance_reducible]`. If it is intentionally semireducible, this warning can be disabled with `set_option warn.classDefReducibility false`.
-/
#guard_msgs in
def SubAsAdd : Add (BitVec 32) := ⟨fun a b => a - b⟩

/--
error: failed to synthesize
  Realizes fun x y => x + y

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Realizes (fun x y : BitVec 32 => @HAdd.hAdd _ _ _ (@instHAdd _ AddViaMethod) x y)
/--
error: failed to synthesize
  Realizes fun x y => x + y

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Realizes (fun x y : BitVec 32 => @HAdd.hAdd _ _ _ (@instHAdd _ SubAsAdd) x y)

/-- -/
#guard_msgs in
instance addViaMethodInst : Add (BitVec 32) := ⟨BitVec.add⟩
/--
info: addStd
-/
#guard_msgs in
#synth Realizes (fun x y : BitVec 32 => @HAdd.hAdd _ _ _ (@instHAdd _ addViaMethodInst) x y)

end LeanNativeFrontend.Typeclass
