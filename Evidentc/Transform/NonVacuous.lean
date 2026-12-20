import Evidentc.Transform.Program
import Evidentc.Transform.Repr
import Evidentc.Transform.RewriteLower
import Evidentc.Transform.Refusal

/-!
# Each checked lowering accepts some program

A soundness statement about a checked pass that accepts no program holds vacuously. For each
checked lowering of `Evidentc.Transform`, a small concrete program that it accepts
(`Checked.AcceptsSome`), checked by the kernel (`decide`):

* `u64Native "f"`: the identity on one `u64` parameter (`ReprControl.idU64`, from
  `ReprControl.toNative?_idU64`);
* `assumedRust` and `assumedWgsl`, for every binary32 interface, every pair of contracts with
  `B.Sub C` and every `Target.validName` name, since acceptance depends only on the check of
  the program and of the name: `y = exp(x)` (`ReprControl.expId`);
* `rustChecked` and `wgslChecked`, for every `Target.validName` name: `x + 1` (`incr`), by
  `rustChecked_accepts` and `wgslChecked_accepts`;
* `f32Rust` and `f32Wgsl`, for every binary32 interface and `Target.validName` name: `x / 3`
  (`divRecipThird`);
* `indexedRust` and `indexedWgsl`, for the names `"f"` and `"s"`: copy the third word of an
  array of three to the first (`copyWord`).

This module depends on Lean core and evident.
-/

namespace Evidentc.Transform

open Evidentc

namespace NonVacuous

/-- `x + 1`, with one `u32` parameter `x`. -/
def incr : Ir.Program := ⟨["x"], [], .add (.var "x") (.lit 1)⟩

theorem incr_checked : Checked32 incr := by decide

/-- Copy the word at index `2` of an array of three words to index `0`. -/
def copyWord : Ir.IndexedProgram := ⟨3, [.load "x" (.lit 2), .store (.lit 0) (.var "x")]⟩

theorem copyWord_stateChecked : copyWord.stateChecked "s" = true := by decide

end NonVacuous

open NonVacuous ReprControl

theorem u64Native_acceptsSome : (u64Native "f").AcceptsSome :=
  ⟨idU64.toPairProgram, idU64, toNative?_idU64⟩

theorem assumedRust_acceptsSome {F : Type} (ops : Binary32Ops F) (B C : Assumed.Contract F)
    (hBC : B.Sub C) (name : String) (hn : Target.validName name = true) :
    (assumedRust ops B C hBC name).AcceptsSome := by
  have hc : expId.checked = true := by decide
  exact ⟨expId, expId.toRust name,
    by simp only [assumedRust, Assumed.AProgram.toRust?, Target.checkName_of_valid _ hn, hc, ite_true]⟩

theorem assumedWgsl_acceptsSome {F : Type} (ops : Binary32Ops F) (B C : Assumed.Contract F)
    (hBC : B.Sub C) (name : String) (hn : Target.validName name = true) :
    (assumedWgsl ops B C hBC name).AcceptsSome := by
  have hc : expId.checked = true := by decide
  exact ⟨expId, expId.toWgsl name,
    by simp only [assumedWgsl, Assumed.AProgram.toWgsl?, Target.checkName_of_valid _ hn, hc, ite_true]⟩

theorem rustChecked_acceptsSome (name : String) (hn : Target.validName name = true) :
    (rustChecked name).AcceptsSome :=
  (rustChecked_accepts name hn).acceptsSome incr_checked

theorem wgslChecked_acceptsSome (name : String) (hn : Target.validName name = true) :
    (wgslChecked name).AcceptsSome :=
  (wgslChecked_accepts name hn).acceptsSome incr_checked

theorem f32Rust_acceptsSome {F : Type} (ops : Binary32Ops F) (name : String)
    (hn : Target.validName name = true) : (f32Rust ops name).AcceptsSome := by
  have hc : divRecipThird.checked = true := by decide
  exact ⟨divRecipThird, divRecipThird.toRust name,
    by simp only [f32Rust, Ir.F32Program.toRust?, Target.checkName_of_valid _ hn, hc, ite_true]⟩

theorem f32Wgsl_acceptsSome {F : Type} (ops : Binary32Ops F) (name : String)
    (hn : Target.validName name = true) : (f32Wgsl ops name).AcceptsSome := by
  have hc : divRecipThird.checked = true := by decide
  exact ⟨divRecipThird, divRecipThird.toWgsl name,
    by simp only [f32Wgsl, Ir.F32Program.toWgsl?, Target.checkName_of_valid _ hn, hc, ite_true]⟩

theorem indexedRust_acceptsSome : (indexedRust "f" "s").AcceptsSome :=
  ⟨copyWord, copyWord.toRust "f" "s", by
    simp only [indexedRust, Ir.IndexedProgram.toRust?,
      Target.checkName_of_valid (name := "f") _ (by decide), copyWord_stateChecked, ite_true]⟩

theorem indexedWgsl_acceptsSome : (indexedWgsl "f" "s").AcceptsSome :=
  ⟨copyWord, copyWord.toWgsl "f" "s", by
    simp only [indexedWgsl, Ir.IndexedProgram.toWgsl?,
      Target.checkName_of_valid (name := "f") _ (by decide), copyWord_stateChecked, ite_true]⟩

end Evidentc.Transform
