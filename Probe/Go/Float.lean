import Evidentc.Target.Binary32

/-!
# Model 4: one binary32 multiply-add, and control 1 (H3)

`twoRound a b c` is `a * b + c` with each operation rounded once, in the IR's model
`Binary32.rne`. `fmaFinite a b c` is the fused multiply-add of finite operands: the exact
value `a * b + c`, rounded once to nearest even (`Binary32.ofRat` on units of `2^-149`). It is
defined for finite operands with a non-zero exact result only; it is a reference for the
constructed input, not a model of every case (infinities, NaN and zero signs are not handled).

**Go.** The specification (go1.24, "Arithmetic operators", floating-point) says: "An
implementation may combine multiple floating-point operations into a single fused operation,
possibly across statements, and produce a result that differs from the value obtained by
executing and rounding the instructions individually. An explicit floating-point type conversion
rounds to the precision of the target type, preventing fusion that would discard that rounding."
`plainPermits` and `convPermits` model that reading (an assumption, not proven): the plain form
`a*b + c` may give the two-rounding or the fused result; `float32(a*b) + c` only the two-rounding
one.

**Control 1.** The declaration "the plain form is not contracted" (`NoContraction`) is refuted
in this model by the constructed input `a = b = 1 + 2^-12` (`0x3F800800`),
`c = -(1 + 2^-11)` (`0xBF801000`): the product `1 + 2^-11 + 2^-24` rounds (a tie, to even) to
`1 + 2^-11`, so two roundings give `+0`, and the fused operation gives `2^-24` (`0x33800000`).
Whether a Go compiler fuses is tested on the assembly (`RESULTS.md`).
-/

namespace Probe.Go.F32

open Evidentc

def twoRound (a b c : BitVec 32) : BitVec 32 :=
  Binary32.rne.add (Binary32.rne.mul a b) c

/-- The fused multiply-add of finite operands, rounded once to nearest even. -/
def fmaFinite (a b c : BitVec 32) : BitVec 32 :=
  let s : Int := Binary32.signedUnits a * Binary32.signedUnits b +
    Binary32.signedUnits c * (2 ^ 149 : Nat)
  if s = 0 then 0 else Binary32.ofRat (decide (s < 0)) s.natAbs (2 ^ 149)

def plainPermits (a b c r : BitVec 32) : Prop := r = twoRound a b c ∨ r = fmaFinite a b c
def convPermits (a b c r : BitVec 32) : Prop := r = twoRound a b c

/-- The constructed input. -/
def inA : BitVec 32 := 0x3F800800
def inC : BitVec 32 := 0xBF801000

theorem twoRound_constructed : twoRound inA inA inC = 0x00000000 := by decide +kernel
theorem fmaFinite_constructed : fmaFinite inA inA inC = 0x33800000 := by decide +kernel

theorem constructed_differs : fmaFinite inA inA inC ≠ twoRound inA inA inC := by
  rw [twoRound_constructed, fmaFinite_constructed]; decide

/-- The false declaration of control 1. -/
def NoContraction : Prop := ∀ a b c r, plainPermits a b c r → r = twoRound a b c

theorem noContraction_refuted : ¬ NoContraction := fun h =>
  constructed_differs (h inA inA inC _ (Or.inr rfl))

/-- The converted form has one permitted result, the two-rounding one. -/
theorem conv_unique (a b c r : BitVec 32) (h : convPermits a b c r) : r = twoRound a b c := h

end Probe.Go.F32
