import Evidentc
import AssumedOps.Target

/-!
# The names of the theorems before the move to evidentc

The program family with calls of assumed operations, its contracts and lowerings moved from this
experiment (namespace `AssumedOps`) to the evidentc library (namespace `Evidentc.Assumed`). The
claims of this experiment and of experiments/exp-realization-choice name the theorems of H1 and
H2 by their names before the move. Each name below is a theorem with the same statement as the
moved one, proven by it, so the claims' evidence keeps naming theorems that exist and whose axioms
`Axioms.lean` prints. `AProgram.ofCore`, which the claims' scope names, is the moved definition.

Only `Axioms.lean` imports this module (through `AssumedOps`), so the modules that open both
namespaces see one name for each theorem.

This module depends on Lean core, evident-std and evidentc only.
-/

namespace AssumedOps

/-- `Evidentc.Assumed.AProgram.ofCore`, under its name before the move. -/
abbrev AProgram.ofCore := @Evidentc.Assumed.AProgram.ofCore

-- H1: conservative extension.
theorem AProgram.checked_ofCore : type_of% @Evidentc.Assumed.AProgram.checked_ofCore :=
  @Evidentc.Assumed.AProgram.checked_ofCore
theorem permits_ofCore : type_of% @Evidentc.Assumed.permits_ofCore :=
  @Evidentc.Assumed.permits_ofCore
theorem AProgram.print_toRust_ofCore : type_of% @Evidentc.Assumed.AProgram.print_toRust_ofCore :=
  @Evidentc.Assumed.AProgram.print_toRust_ofCore
theorem AProgram.print_toWgsl_ofCore : type_of% @Evidentc.Assumed.AProgram.print_toWgsl_ofCore :=
  @Evidentc.Assumed.AProgram.print_toWgsl_ofCore

-- H2: the lowerings relative to the contract.
theorem AProgram.toRust_results_iff : type_of% @Evidentc.Assumed.AProgram.toRust_results_iff :=
  @Evidentc.Assumed.AProgram.toRust_results_iff
theorem AProgram.toRust_sound : type_of% @Evidentc.Assumed.AProgram.toRust_sound :=
  @Evidentc.Assumed.AProgram.toRust_sound
theorem AProgram.toWgsl_results_iff : type_of% @Evidentc.Assumed.AProgram.toWgsl_results_iff :=
  @Evidentc.Assumed.AProgram.toWgsl_results_iff
theorem AProgram.toWgsl_sound : type_of% @Evidentc.Assumed.AProgram.toWgsl_sound :=
  @Evidentc.Assumed.AProgram.toWgsl_sound
theorem AProgram.toWgsl_noConstArith : type_of% @Evidentc.Assumed.AProgram.toWgsl_noConstArith :=
  @Evidentc.Assumed.AProgram.toWgsl_noConstArith
theorem permits_mono : type_of% @Evidentc.Assumed.permits_mono :=
  @Evidentc.Assumed.permits_mono

end AssumedOps
