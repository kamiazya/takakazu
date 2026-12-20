import Evidentc.Realization.Plan
import Evidentc.Backend.Capability
import Evidentc.Target.Cost

/-!
# Plans whose generated code computes on binary32 (`f32`)

The `u32` path of `Evidentc.Realization.Plan` (a `Convention` of words, a `Lowering` through the
`u32` frontend, `Code` of `U32FnDef`s) is extended here to functions on binary32 values, with the
smallest set of new definitions. What is reused unchanged: the plan (`Plan`, with
`Plan.meets`), the realization, need and fit of `Evident.Computation.Realization`, the refusals
(`Refusal`), the `f32` IR (`Ir.F32Program`) with its checked lowerings `Ir.F32Program.toRust?` and
`Ir.F32Program.toWgsl?` and their theorems, the binary32 model (`Evident.Numerics.Binary32`), the
ordered line of binary32 values and its distance in units in the last place (`Backend.F32.key`,
`Backend.F32.ulpDist`), and the static cost of the emitted functions (`Cost.ofRustF32`,
`Cost.ofWgslF32`).

What is new:

* `F32Convention I`, the calling convention of a generated `f32` function for the interface `I`:
  the arguments (each a `u32` word or the bit pattern of an `f32` value) for a representation of
  an input, and the result's representation from the bit pattern the function returns;
* `F32Lowering conv r`, a path from the realization `r` to the code generators through the `f32`
  IR: an `Ir.F32Program`, with the proof (`agrees`) that the program, called by the convention,
  returns a value, and that this value, read by the convention, is the realization's
  implementation. Like `Lowering`, it is separate from the realization and indexed by it;
* `F32Code`, the generated function, Rust or WGSL (`Rust.F32FnDef`, `Wgsl.F32FnDef`), with its
  text (`F32Code.print`), its value in the IR's semantics (`F32Code.eval`, binary32 with
  round-to-nearest-even) and its static cost (`F32Code.cost`). This is the generator adapter
  of this path: the dispatch from the plan's site to the existing lowerings, printers and cost;
* `Plan.f32Code?`, the function of the plan's chosen realization at the plan's own site. Like
  `Plan.code?` **it checks no claim and no site**: it is the generation step only (see "What is
  not here");
* `Plan.f32Code?_meets`: on the arguments of every representation of an input the use supplies,
  the generated function returns a value, and the value read from it relates to the model's
  value as the need requires; `Plan.f32Code?_valid`: its name is one the printers may emit;
* the plain binary32 interface (`binary32Interface`, `binary32Convention`): one `f32` in and one
  `f32` out, the input read as its bit pattern, the result read as its position on the ordered
  line of binary32 values (`bitsKey`). With it, `Accuracy.within n` is a distance of at most `n`
  units in the last place (`holds_within_iff_ulpDist`), and `Accuracy.exact` is the same
  position (the same bits, except that `+0` and `-0` are one position, `bitsKey_zero`).

## Three kinds of claim

The models of `Evident.Computation.Realization` are `Nat`-valued, so a model over the reals is
stated through an encoding into `Nat`. Here the use states the real result exactly, as a rational
number (`Exact`: a sign and `p / q` units of `2^-149`, the unit in which every finite binary32
value is an integer, `Binary32.units`), and the encoding is `Exact.nearestKey`: the position of
the binary32 value nearest to it (`Binary32.ofRat`, round to nearest, ties to even). A realization
is written for that encoding, so its accuracy is about the correctly rounded value of the exact
result. Three kinds of statement are kept apart:

* **Correctness over the reals.** That the exact model (`Exact`) is the mathematical function
  the user means is the user's statement, written as a definition. How far a result is from the
  real result is **not proven in this library**, which has no theorem on the error of
  `Binary32.roundMag`. For a finite real result that does not overflow, round to nearest is
  within half a unit in the last place; a result `n` units from the nearest value is not
  bounded by `n + 1/2` units of the real result in general (the unit changes across a power
  of two, and a real result above the largest finite value rounds to infinity). The experiment
  binary-format proves the half unit for its generic rounding (`roundUnits_nearest`) and that
  its binary32 instance is `Binary32.ofRat` (`ofRat_agrees`); this module does not import it.
* **Floating point error.** The accuracy of a realization (`exact`, or `within n`) on the
  encoding: the number of units in the last place between its result and the correctly rounded
  value. It is proven for the binary32 model with round to nearest, ties to even
  (`Binary32.rne`), which is the semantics of the IR and of the target ASTs here. That a
  particular target computes in that model is assumed (see `Evidentc.Target.Binary32`; WGSL in
  particular allows another accuracy for `/` and allows flushing subnormals).
* **Bit-for-bit agreement with a reference implementation.** That two implementations return the
  same bits on every input (for example a division by a power of two and the multiplication by
  its reciprocal, `Binary32.div_eq_mul_of_isReciprocal`) is a theorem about the model's
  operations, stated per example. It is stronger than `Accuracy.exact` on `bitsKey`, which does
  not tell `+0` from `-0`.

## What is not here

* **The claim check.** `Plan.check` of the `u32` path binds the chosen realization's claim to the
  printed text and to an input range on the parameters (`Bounds`, read as unsigned numbers).
  For an `f32` parameter the reading of an interval (bit pattern, position on the ordered line,
  or value) is a decision about how an issuer states a claim, not made here. So there is no
  `toRust?` or `toWgsl?` for this path: `Plan.f32Code?` returns code that no claim was checked
  for, and its theorems hold for every plan, as `Plan.code?`'s do.
* **A reader of implementations.** The program of a lowering is written, with its proof, and not
  read from the implementation as `model_frontend` reads a `u32` one.
* The text: the theorems are about the value of the target AST (`evalF32`); that the printed
  text means that value for rustc or a WGSL implementation is the printers', and is not proved.
-/

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Numerics

/-! ## Reading binary32 results -/

/-- The position of a bit pattern on the ordered line of binary32 values (`Backend.F32.key`):
meaningful for a pattern that is not a NaN. -/
def bitsKey (w : BitVec 32) : Nat := Backend.F32.key (UInt32.ofBitVec w)

/-- `+0` and `-0` are one position. -/
theorem bitsKey_zero : bitsKey 0x00000000 = bitsKey 0x80000000 := by decide

/-- A real number given exactly: `±p / q` units of `2^-149` (`q > 0`), the sign first. -/
structure Exact where
  neg : Bool
  p : Nat
  q : Nat
  deriving Repr, DecidableEq

/-- The position of the binary32 value nearest to the exact value (round to nearest, ties to
even, `Binary32.ofRat`): the encoding into `Nat` of a model over the reals. -/
def Exact.nearestKey (v : Exact) : Nat := bitsKey (Binary32.ofRat v.neg v.p v.q)

/-- **`within n` on positions is a distance in units in the last place.** -/
theorem holds_within_iff_ulpDist (n : Nat) (a b : BitVec 32) :
    (Accuracy.within n).Holds (bitsKey a) (bitsKey b) ↔
      Backend.F32.ulpDist (UInt32.ofBitVec a) (UInt32.ofBitVec b) ≤ n := by
  simp only [Accuracy.Holds, bitsKey, Backend.F32.ulpDist]
  split <;> omega

/-! ## Calling convention and lowering -/

/-- The calling convention of a generated `f32` function for the interface `I` of a use. -/
structure F32Convention {α : Type} (I : Interface α) where
  /-- The arguments: a `u32` word (`inl`) or the bit pattern of an `f32` value (`inr`). -/
  args : I.ρ → List (BitVec 32 ⊕ BitVec 32)
  /-- The result's representation, from the bit pattern of the returned `f32` value. -/
  read : BitVec 32 → I.σ

/-- The plain binary32 interface: an `f32` in, read as its bit pattern, and an `f32` out, read
as its position on the ordered line (`bitsKey`). -/
def binary32Interface : Interface (BitVec 32) where
  ρ := BitVec 32
  σ := BitVec 32
  readIn := id
  readOut := bitsKey

/-- The plain binary32 convention: the value is the one argument, the returned value the
result. -/
def binary32Convention : F32Convention binary32Interface where
  args := fun x => [.inr x]
  read := fun w => w

/-- A path from the realization `r` to the code generators through the `f32` IR, for the
convention `conv`. -/
structure F32Lowering {α : Type} {m : α → Nat} {I : Interface α} (conv : F32Convention I)
    (r : Realization Site m I) where
  /-- The `f32` program. -/
  program : Ir.F32Program
  /-- The program, called by the convention, returns a value, and that value read by the
  convention is the realization's implementation (in `Binary32.rne`). -/
  agrees : ∀ x, (program.eval (conv.args x)).map conv.read = some (r.impl x)

/-! ## The generated function -/

/-- The function generated for a plan, at the plan's site. -/
inductive F32Code where
  | rust (f : Rust.F32FnDef)
  | wgsl (f : Wgsl.F32FnDef)

/-- The text of the generated function, as its printer gives it. -/
def F32Code.print : F32Code → String
  | .rust f => f.print
  | .wgsl f => f.print

/-- The value of the generated function's AST in the IR's semantics, `Binary32.rne`. -/
def F32Code.eval : F32Code → List (BitVec 32 ⊕ BitVec 32) → Option (BitVec 32)
  | .rust f, args => f.evalF32 Binary32.rne args
  | .wgsl f, args => f.evalF32 Binary32.rne args

/-- The static cost of the generated function (`Cost.ofRustF32`, `Cost.ofWgslF32`): the
operations its text contains, counted from the AST. A static measure, not a benchmark. -/
def F32Code.cost : F32Code → Cost.FnCost
  | .rust f => Cost.ofRustF32 f
  | .wgsl f => Cost.ofWgslF32 f

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : F32Convention need.interface}

/-- The function of the plan's chosen realization at the plan's own site, under the name
`name`, lowered from the lowering's program by the checked lowerings. A name that the printers
may not emit is refused first. **This function checks no claim and no site**: it is the
generation step only. -/
def Plan.f32Code? (p : Plan m need) (l : F32Lowering conv p.chosen) (name : String) :
    Except Refusal F32Code :=
  if Target.validName name then
    match p.chosen.site with
    | .rust =>
      match l.program.toRust? name with
      | .ok f => .ok (.rust f)
      | .error msg => .error (.notLowerable msg)
    | .wgsl =>
      match l.program.toWgsl? name with
      | .ok f => .ok (.wgsl f)
      | .error msg => .error (.notLowerable msg)
  else .error (.invalidName name)

/-- The name of a generated function is one that the printers may emit. -/
theorem Plan.f32Code?_valid {p : Plan m need} {l : F32Lowering conv p.chosen} {name : String}
    {code : F32Code} (h : p.f32Code? l name = .ok code) : Target.validName name = true := by
  unfold Plan.f32Code? at h
  split at h
  · assumption
  · cases h

/-- A generated function returns, on every list of arguments, what the lowering's program
returns. -/
theorem Plan.f32Code?_eval {p : Plan m need} {l : F32Lowering conv p.chosen} {name : String}
    {code : F32Code} (h : p.f32Code? l name = .ok code) (args : List (BitVec 32 ⊕ BitVec 32)) :
    code.eval args = l.program.eval args := by
  unfold Plan.f32Code? at h
  split at h
  · split at h
    · split at h
      · next f hf => cases h; exact Ir.F32Program.toRust?_eval Binary32.rne name _ f hf args
      · cases h
    · split at h
      · next f hf => cases h; exact Ir.F32Program.toWgsl?_eval Binary32.rne name _ f hf args
      · cases h
  · cases h

/-- A generated function is at the plan's site. -/
theorem Plan.f32Code?_site {p : Plan m need} {l : F32Lowering conv p.chosen} {name : String}
    {code : F32Code} (h : p.f32Code? l name = .ok code) :
    match code with
    | .rust _ => p.chosen.site = .rust
    | .wgsl _ => p.chosen.site = .wgsl := by
  unfold Plan.f32Code? at h
  split at h
  · split at h
    · next hs =>
      split at h
      · cases h; exact hs
      · cases h
    · next hs =>
      split at h
      · cases h; exact hs
      · cases h
  · cases h

/-- **The generated function meets the need.** On the arguments, by the caller's convention,
of every representation of an input the use supplies, it returns a value in `Binary32.rne`, and
the value read from it, by the convention and then by the need's interface, relates to the
model's value as the need requires. -/
theorem Plan.f32Code?_meets {p : Plan m need} {l : F32Lowering conv p.chosen} {name : String}
    {code : F32Code} (h : p.f32Code? l name = .ok code) (x : need.interface.ρ)
    (hx : need.space (need.interface.readIn x)) :
    ∃ w, code.eval (conv.args x) = some w ∧
      need.accuracy.Holds (m (need.interface.readIn x))
        (need.interface.readOut (conv.read w)) := by
  rw [Plan.f32Code?_eval h]
  have ha := l.agrees x
  cases hw : l.program.eval (conv.args x) with
  | none => rw [hw] at ha; cases ha
  | some w =>
    have hr : conv.read w = p.chosen.impl x := by simpa [hw] using ha
    refine ⟨w, rfl, ?_⟩
    rw [hr]
    exact p.meets x hx

end Evidentc.Realization
