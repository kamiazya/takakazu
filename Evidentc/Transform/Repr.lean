import Evidentc.Ir.U64Native
import Evidentc.Assumed.Lower
import Evidentc.Transform.Pass

/-!
# Lowerings whose correctness is not equality, as checked passes

Two existing lowerings as instances of `Checked` (`Evidentc.Transform.Pass`), each built from
its existing theorem and no new proof about its semantics. In neither is the relation of
observations equality.

**A change of representation.** `u64Native name`: `Ir.U64Native.toNative?`, from
`Ir.U64Native.toNative?_eval`. The source (`irArray`) is the shared `Ir.ArrayProgram` over
`u32` words, the target (`rustU64`) the `u64` functions of `Ir.U64Native.Rust`. The source and
the target have different inputs and observations (`BitVec 32` and `BitVec 64` lists), so
`Checked.Exact` does not apply. The relations go through `Ir.U64Native.halves` (each `u64` value
as its two words, upper first):

* `inRel y x := x = halves y`;
* `outRel a b := a = b.map halves`.

**A refinement relative to an assumed contract.** `assumedRust ops B C hBC name` and
`assumedWgsl ops B C hBC name`: `Assumed.AProgram.toRust?` and `toWgsl?`, from
`Assumed.AProgram.toRust_sound` and `toWgsl_sound`. The semantics is relational: an observation
is the set of permitted results (`F → Prop`), under the IR's contract `C` for the source
(`irAssumed ops C`, `AProgram.Permits`) and under the target's contract `B` for the target
(`rustAssumed ops B`, `wgslAssumed ops B`, `FnDef.Results`), with `hBC : B.Sub C`:

* `inRel y x := y = x`;
* `outRel a b := ∀ z, b z → a z`: every result of the target under `B` is permitted by the
  source under `C`.

This is refinement **relative to the assumed contract `C`**: the target may have fewer results
than the source permits, and nothing is claimed about which results a real `exp` (rustc's
`f32::exp`, a WGSL implementation) or any hardware returns, nor that it meets `B`.

The existing theorems are rederived from the instances' `sound` (each `example` after a theorem
checks, at reducible transparency, that the two types are the same):

| here | existing |
| --- | --- |
| `U64Native.toNative?_eval'` | `Ir.U64Native.toNative?_eval` |
| `U64Native.toNative?_eval_of'` | `Ir.U64Native.toNative?_eval_of` (with `halves_inj`) |
| `AProgram.toRust_sound'` | `Assumed.AProgram.toRust_sound` |
| `AProgram.toWgsl_sound'` | `Assumed.AProgram.toWgsl_sound` |

`AProgram.toRust?_sound` and `AProgram.toWgsl?_sound` are the same for the checked lowerings
(the hypothesis `toRust? name p = .ok f` in place of `p.checked = true`); there is no existing
statement of that form.

**Negative controls.** By kernel evaluation (`decide`, and `decide +kernel` for the reading back
of `idU64`, whose names `String.dropEnd` cuts) and direct proof; neither uses `native_decide`:

* `u64Native_loHi_refuted`: with the halves read lower first on the output
  (`outRel a b := a = b.map halvesLoHi`) the soundness of `u64Native "f"` is false: the
  identity function `idU64` on `x = 0x0000000100000002` gives the words `[1, 2]` in the
  source, where the wrong reading of the target's value gives `[2, 1]`.
* `assumedRust_without_sub_refuted`: without `B.Sub C` the soundness of the Rust lowering is
  false: with `C` permitting only the argument itself (`argContract`) and `B` permitting every
  result (`anyContract`), `¬ anyContract.Sub argContract`, and the call `y = exp(x)` (`expId`)
  on `x = 0` has the result `1` under `B` in Rust, which the program does not permit under `C`.

Composition with a rewrite of `Ir.ArrayProgram` (`Ir.ArrayProgram.rewrite_eval`) is not stated:
the native lowering is applied to the program itself, not to its rewrite
(`Ir.U64Native.rustText`), and whether `toNative?` accepts any rewritten program is not known,
so such a statement could be vacuous.

This module depends on Lean core and evident.
-/

namespace Evidentc.Transform

open Evidentc

/-! ## The languages -/

/-- The array programs of the shared IR over `u32` words. -/
abbrev irArray : Lang (List (BitVec 32)) (Option (List (BitVec 32))) :=
  ⟨Ir.ArrayProgram, Ir.ArrayProgram.eval⟩

/-- The `u64` functions of `Ir.U64Native.Rust`. -/
abbrev rustU64 : Lang (List (BitVec 64)) (Option (List (BitVec 64))) :=
  ⟨Ir.U64Native.Rust.FnDef, Ir.U64Native.Rust.FnDef.eval⟩

/-- The programs with assumed calls, over `ops`: the results they permit under the IR's
contract `C`. -/
abbrev irAssumed {F : Type} (ops : Binary32Ops F) (C : Assumed.Contract F) :
    Lang (List (BitVec 32 ⊕ F)) (F → Prop) :=
  ⟨Assumed.AProgram, fun p => p.Permits ops C⟩

/-- The Rust functions with assumed calls, over `ops`: their results under the target's
contract `B`. -/
abbrev rustAssumed {F : Type} (ops : Binary32Ops F) (B : Assumed.Contract F) :
    Lang (List (BitVec 32 ⊕ F)) (F → Prop) :=
  ⟨Assumed.Rust.FnDef, fun f => f.Results ops B⟩

/-- The WGSL functions with assumed calls, over `ops`: their results under the target's
contract `B`. -/
abbrev wgslAssumed {F : Type} (ops : Binary32Ops F) (B : Assumed.Contract F) :
    Lang (List (BitVec 32 ⊕ F)) (F → Prop) :=
  ⟨Assumed.Wgsl.FnDef, fun f => f.Results ops B⟩

/-! ## The checked lowerings -/

/-- `Ir.U64Native.toNative?`, from `Ir.U64Native.toNative?_eval`: a change of representation,
each `u64` value related to its two words, upper first. -/
def u64Native (name : String) : Checked irArray rustU64 where
  run p := Ir.U64Native.toNative? name p
  inRel y x := x = Ir.U64Native.halves y
  outRel a b := a = b.map Ir.U64Native.halves
  sound p q hq y x hyx := by subst hyx; exact (Ir.U64Native.toNative?_eval name p q hq y).symm

theorem AProgram.toRust?_ok {name : String} {p : Assumed.AProgram} {f : Assumed.Rust.FnDef}
    (h : p.toRust? name = .ok f) : p.checked = true ∧ p.toRust name = f := by
  unfold Assumed.AProgram.toRust? at h
  replace h := (Target.checkName_eq_ok.1 h).2
  by_cases hc : p.checked = true
  · simp only [hc, ite_true, Except.ok.injEq] at h; exact ⟨hc, h⟩
  · simp only [hc] at h; exact nomatch h

theorem AProgram.toWgsl?_ok {name : String} {p : Assumed.AProgram} {f : Assumed.Wgsl.FnDef}
    (h : p.toWgsl? name = .ok f) : p.checked = true ∧ p.toWgsl name = f := by
  unfold Assumed.AProgram.toWgsl? at h
  replace h := (Target.checkName_eq_ok.1 h).2
  by_cases hc : p.checked = true
  · simp only [hc, ite_true, Except.ok.injEq] at h; exact ⟨hc, h⟩
  · simp only [hc] at h; exact nomatch h

/-- `Assumed.AProgram.toRust?`, from `Assumed.AProgram.toRust_sound`: every result of the Rust
function under the target's contract `B` is permitted by the program under the IR's contract
`C`, given `B.Sub C`. Refinement relative to the assumed contract `C`, not equality; nothing
is claimed about a real `exp` or hardware meeting `B`. -/
def assumedRust {F : Type} (ops : Binary32Ops F) (B C : Assumed.Contract F) (hBC : B.Sub C)
    (name : String) : Checked (irAssumed ops C) (rustAssumed ops B) where
  run p := p.toRust? name
  inRel y x := y = x
  outRel a b := ∀ z, b z → a z
  sound p q hq y x hyx := by
    subst hyx
    obtain ⟨hc, rfl⟩ := AProgram.toRust?_ok hq
    exact Assumed.AProgram.toRust_sound ops B hBC name p hc y

/-- `Assumed.AProgram.toWgsl?`, from `Assumed.AProgram.toWgsl_sound`: every result of the WGSL
function under the target's contract `B` is permitted by the program under the IR's contract
`C`, given `B.Sub C`. Refinement relative to the assumed contract `C`, not equality; nothing
is claimed about a real `exp` or hardware meeting `B`. -/
def assumedWgsl {F : Type} (ops : Binary32Ops F) (B C : Assumed.Contract F) (hBC : B.Sub C)
    (name : String) : Checked (irAssumed ops C) (wgslAssumed ops B) where
  run p := p.toWgsl? name
  inRel y x := y = x
  outRel a b := ∀ z, b z → a z
  sound p q hq y x hyx := by
    subst hyx
    obtain ⟨hc, rfl⟩ := AProgram.toWgsl?_ok hq
    exact Assumed.AProgram.toWgsl_sound ops B hBC name p hc y

/-! ## The existing theorems, rederived -/

/-- `Ir.U64Native.toNative?_eval`, from the soundness of `u64Native`. -/
theorem U64Native.toNative?_eval' (name : String) (p : Ir.ArrayProgram)
    (f : Ir.U64Native.Rust.FnDef) (hf : Ir.U64Native.toNative? name p = .ok f)
    (args : List (BitVec 64)) :
    (f.eval args).map Ir.U64Native.halves = p.eval (Ir.U64Native.halves args) :=
  ((u64Native name).sound p f hf args _ rfl).symm

example : type_of% @Ir.U64Native.toNative?_eval = type_of% @U64Native.toNative?_eval' := by
  with_reducible rfl

/-- `Ir.U64Native.toNative?_eval_of`, from the soundness of `u64Native` and
`Ir.U64Native.halves_inj`. -/
theorem U64Native.toNative?_eval_of' (name : String) (p : Ir.ArrayProgram)
    (f : Ir.U64Native.Rust.FnDef) (hf : Ir.U64Native.toNative? name p = .ok f)
    {args vs : List (BitVec 64)}
    (h : p.eval (Ir.U64Native.halves args) = some (Ir.U64Native.halves vs)) :
    f.eval args = some vs := by
  have e : p.eval (Ir.U64Native.halves args) = (f.eval args).map Ir.U64Native.halves :=
    (u64Native name).sound p f hf args _ rfl
  rw [h] at e
  cases hv : f.eval args with
  | none => simp [hv] at e
  | some ws =>
    simp only [hv, Option.map_some, Option.some.injEq] at e
    rw [Ir.U64Native.halves_inj e.symm]

example : type_of% @Ir.U64Native.toNative?_eval_of = type_of% @U64Native.toNative?_eval_of' := by
  with_reducible rfl

/-- `Assumed.AProgram.toRust_sound`, from the soundness of `assumedRust`. -/
theorem AProgram.toRust_sound' {F : Type} (ops : Binary32Ops F) (B : Assumed.Contract F)
    {C : Assumed.Contract F} (hBC : B.Sub C) (name : String) (p : Assumed.AProgram)
    (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) (z : F) :
    (p.toRust name).Results ops B args z → p.Permits ops C args z :=
  -- Through the name `f`, which the checked lowering accepts: the results of the function do
  -- not depend on its name (`Results` does not read it, and the two types are the same).
  (assumedRust ops B C hBC "f").sound p (p.toRust "f")
    (show p.toRust? "f" = _ by
      simp only [Assumed.AProgram.toRust?, Target.checkName_of_valid (name := "f") _ (by decide), h,
        ite_true])
    args args rfl z

example : type_of% @Assumed.AProgram.toRust_sound = type_of% @AProgram.toRust_sound' := by
  with_reducible rfl

/-- `Assumed.AProgram.toWgsl_sound`, from the soundness of `assumedWgsl`. -/
theorem AProgram.toWgsl_sound' {F : Type} (ops : Binary32Ops F) (B : Assumed.Contract F)
    {C : Assumed.Contract F} (hBC : B.Sub C) (name : String) (p : Assumed.AProgram)
    (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) (z : F) :
    (p.toWgsl name).Results ops B args z → p.Permits ops C args z :=
  -- Through the name `f`, which the checked lowering accepts: the results of the function do
  -- not depend on its name (`Results` does not read it, and the two types are the same).
  (assumedWgsl ops B C hBC "f").sound p (p.toWgsl "f")
    (show p.toWgsl? "f" = _ by
      simp only [Assumed.AProgram.toWgsl?, Target.checkName_of_valid (name := "f") _ (by decide), h,
        ite_true])
    args args rfl z

example : type_of% @Assumed.AProgram.toWgsl_sound = type_of% @AProgram.toWgsl_sound' := by
  with_reducible rfl

/-- A function that `Assumed.AProgram.toRust?` returns gives, under `B`, only results that the
program permits under `C`, given `B.Sub C`. Relative to the assumed contract `C`. -/
theorem AProgram.toRust?_sound {F : Type} (ops : Binary32Ops F) (B : Assumed.Contract F)
    {C : Assumed.Contract F} (hBC : B.Sub C) (name : String) (p : Assumed.AProgram)
    (f : Assumed.Rust.FnDef) (hf : p.toRust? name = .ok f) (args : List (BitVec 32 ⊕ F))
    (z : F) : f.Results ops B args z → p.Permits ops C args z :=
  (assumedRust ops B C hBC name).sound p f hf args args rfl z

/-- A function that `Assumed.AProgram.toWgsl?` returns gives, under `B`, only results that the
program permits under `C`, given `B.Sub C`. Relative to the assumed contract `C`. -/
theorem AProgram.toWgsl?_sound {F : Type} (ops : Binary32Ops F) (B : Assumed.Contract F)
    {C : Assumed.Contract F} (hBC : B.Sub C) (name : String) (p : Assumed.AProgram)
    (f : Assumed.Wgsl.FnDef) (hf : p.toWgsl? name = .ok f) (args : List (BitVec 32 ⊕ F))
    (z : F) : f.Results ops B args z → p.Permits ops C args z :=
  (assumedWgsl ops B C hBC name).sound p f hf args args rfl z

/-! ## Negative controls

In the namespace `ReprControl`, so that their small programs and contracts do not take
general names in `Evidentc.Transform`. -/

namespace ReprControl

/-! ### The order of the halves -/

/-- The words of `u64` values with the lower half first: the wrong reading. -/
def halvesLoHi (xs : List (BitVec 64)) : List (BitVec 32) :=
  xs.flatMap fun x => [Ir.U64.lo x, Ir.U64.hi x]

/-- The identity on one `u64` parameter `x`. -/
def idU64 : Ir.U64Native.Rust.FnDef := ⟨"f", ["x"], [], [.var "x"]⟩

theorem toNative?_idU64 : Ir.U64Native.toNative? "f" idU64.toPairProgram = .ok idU64 := by
  have hl : Ir.U64Native.liftProgram "f" idU64.toPairProgram = some idU64 := by
    decide +kernel
  have hc : idU64.checked = true := by decide
  have hn : idU64.namesValid = true := by decide +kernel
  simp only [Ir.U64Native.toNative?, Target.checkName_of_valid (name := "f") _ (by decide), hl, hc,
    hn, and_self, ite_true]

/-- The soundness of `u64Native "f"` with the output read lower half first is false: on the
identity at `x = 0x0000000100000002`, the source returns `[1, 2]` and the wrong reading of the
target's value is `[2, 1]`. -/
theorem u64Native_loHi_refuted :
    ¬ ∀ (p : Ir.ArrayProgram) (q : Ir.U64Native.Rust.FnDef),
      Ir.U64Native.toNative? "f" p = .ok q → ∀ y x, x = Ir.U64Native.halves y →
        irArray.eval p x = (rustU64.eval q y).map halvesLoHi := by
  intro h
  have := h _ _ toNative?_idU64 [0x0000000100000002] _ rfl
  revert this
  decide

/-! ### The inclusion of contracts -/

/-- `exp`, unary. -/
def expOp : Assumed.AssumedOp := ⟨"exp", 1, "Real.exp", "all", "exp", "exp"⟩

/-- `y = exp(x)`, the result `y`, with one `f32` parameter `x`. -/
def expId : Assumed.AProgram := ⟨[("x", .f32)], [], [.call "y" expOp ["x"]], .var "y"⟩

/-- A contract that permits every result. -/
def anyContract : Assumed.Contract (BitVec 32) := ⟨fun _ _ _ => True⟩

/-- A contract that permits only the argument itself. -/
def argContract : Assumed.Contract (BitVec 32) := ⟨fun _ xs y => xs = [y]⟩

theorem not_anyContract_sub : ¬ anyContract.Sub argContract := fun h =>
  absurd (h expOp [0] 1 trivial) (show ¬ [(0 : BitVec 32)] = [1] by decide)

/-- Without `B.Sub C`, the soundness of the Rust lowering is false: with `B = anyContract` and
`C = argContract`, `expId` on `x = 0` has the result `1` in Rust under `B`, which it does not
permit under `C`. -/
theorem assumedRust_without_sub_refuted :
    ¬ anyContract.Sub argContract ∧
      ¬ ∀ (p : Assumed.AProgram) (q : Assumed.Rust.FnDef), p.toRust? "f" = .ok q →
        ∀ y x, y = x → ∀ z, (rustAssumed Binary32.rne anyContract).eval q y z →
          (irAssumed Binary32.rne argContract).eval p x z := by
  refine ⟨not_anyContract_sub, fun h => ?_⟩
  have hc : expId.checked = true := by decide
  have hq : expId.toRust? "f" = .ok (expId.toRust "f") := by
    simp only [Assumed.AProgram.toRust?, Target.checkName_of_valid (name := "f") _ (by decide), hc,
      ite_true]
  have hB : expId.Permits Binary32.rne anyContract [.inr 0] 1 :=
    ⟨by decide, [], [("x", 0)], [], [("y", 1), ("x", 0)], rfl, rfl, .call rfl trivial (.nil _),
      rfl⟩
  have hr := (expId.toRust_results_iff Binary32.rne anyContract "f" hc [.inr 0] 1).2 hB
  obtain ⟨_, env, fenv, env', fenv', hb, hs, hd, hz⟩ := h expId _ hq [.inr 0] _ rfl 1 hr
  have hb' : Ir.bindParams expId.params [(.inr 0 : BitVec 32 ⊕ BitVec 32)] =
      some ([], [("x", 0)]) := rfl
  rw [hb'] at hb
  cases hb
  cases hs
  cases hd with
  | call ha hy hd =>
    cases hd
    cases ha
    cases hy
    revert hz
    decide

end ReprControl

end Evidentc.Transform
