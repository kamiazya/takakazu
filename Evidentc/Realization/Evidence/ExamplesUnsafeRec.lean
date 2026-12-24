import Evidentc.Realization.Evidence.Examples

/-!
# The gate on a hand-written `_unsafe_rec`

When a constant `n._unsafe_rec` exists, the compiler compiles it in place of `n`
(`Lean.Compiler.LCNF.getDeclInfo?` tries the `_unsafe_rec` first). Lean generates one, of
safety `partial`, for a recursive definition; one written by hand is `safe`, and its value need
not be that of `n`. The control below is such a pair: the kernel's value is the failing job,
compiled code runs the good one, and the gate refuses it with the mark named. It stays in a
module of its own that nothing imports. Compiled code runs the command; the result is a test of
this input, not a theorem.
-/

namespace Evidentc.Realization.Evidence.ExamplesUnsafeRec

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization
  Evidentc.Realization.Examples Evidentc.Realization.OfferExamples
  Evidentc.Realization.Evidence Evidentc.Realization.Evidence.Examples

-- `unsafeRecJob._unsafe_rec`, of safety `safe`, whose value is the good job. It is added by a
-- metaprogram without being compiled itself: a `def` of that name is compiled too, and then
-- this toolchain's C emission panics on the two declarations (`getImpureDeclIndices`).
open Lean in
run_cmd Elab.Command.liftCoreM do
  let type ← Meta.MetaM.run' (Meta.inferType (mkConst ``goodJob))
  let n := `Evidentc.Realization.Evidence.ExamplesUnsafeRec.unsafeRecJob._unsafe_rec
  addDecl (.defnDecl (mkDefinitionValEx n [] type (mkConst ``goodJob) .opaque .safe [n]))

/-- The kernel's value is the failing job; the compiler runs the good one in its place. -/
def unsafeRecJob : Job scale needSmall wordConvention := failJob

example : unsafeRecJob = failJob := rfl
-- Compiled code chooses an offer, which the failing job's judgement would not.
#guard unsafeRecJob.choose matches .ok _

/--
error: refuse Evidentc.Realization.Evidence.ExamplesUnsafeRec.unsafeRecJob: not verified: printed text unchecked: substitution marks unsafe_rec Evidentc.Realization.Evidence.ExamplesUnsafeRec.unsafeRecJob
-/
#guard_msgs in
#generate_with_evidence unsafeRecJob

-- The same pair with the `_unsafe_rec` of safety `partial`, the shape Lean gives a generated
-- one, added by one `addDecl`: refused, since `partialRecJob` carries no recursion tag.
open Lean in
run_cmd Elab.Command.liftCoreM do
  let type ← Meta.MetaM.run' (Meta.inferType (mkConst ``goodJob))
  let n := `Evidentc.Realization.Evidence.ExamplesUnsafeRec.partialRecJob._unsafe_rec
  addDecl (.defnDecl (mkDefinitionValEx n [] type (mkConst ``goodJob) .opaque .partial [n]))

def partialRecJob : Job scale needSmall wordConvention := failJob

/--
error: refuse Evidentc.Realization.Evidence.ExamplesUnsafeRec.partialRecJob: not verified: printed text unchecked: substitution marks unsafe_rec Evidentc.Realization.Evidence.ExamplesUnsafeRec.partialRecJob
-/
#guard_msgs in
#generate_with_evidence partialRecJob

-- Tagged as recursive by hand as well: still refused, since the body calls no member of its
-- block.
open Lean in
run_cmd Elab.Command.liftCoreM do
  let type ← Meta.MetaM.run' (Meta.inferType (mkConst ``goodJob))
  let n := `Evidentc.Realization.Evidence.ExamplesUnsafeRec.taggedRecJob._unsafe_rec
  addDecl (.defnDecl (mkDefinitionValEx n [] type (mkConst ``goodJob) .opaque .partial [n]))

def taggedRecJob : Job scale needSmall wordConvention := failJob

open Lean in
run_cmd Elab.Command.liftCoreM <|
  Meta.markAsRecursive `Evidentc.Realization.Evidence.ExamplesUnsafeRec.taggedRecJob

/--
error: refuse Evidentc.Realization.Evidence.ExamplesUnsafeRec.taggedRecJob: not verified: printed text unchecked: substitution marks unsafe_rec Evidentc.Realization.Evidence.ExamplesUnsafeRec.taggedRecJob
-/
#guard_msgs in
#generate_with_evidence taggedRecJob

-- A body that calls itself, with no recursion tag: refused, since Lean tags every safe
-- definition whose `_unsafe_rec` it generates from a recursive pre-definition.
open Lean in
run_cmd Elab.Command.liftCoreM do
  let type ← Meta.MetaM.run' (Meta.inferType (mkConst ``goodJob))
  let n := `Evidentc.Realization.Evidence.ExamplesUnsafeRec.untaggedRecJob._unsafe_rec
  let body := mkApp (.lam `x type (mkConst ``goodJob) .default) (mkConst n)
  addDecl (.mutualDefnDecl [mkDefinitionValEx n [] type body .opaque .partial [n]])

def untaggedRecJob : Job scale needSmall wordConvention := failJob

/--
error: refuse Evidentc.Realization.Evidence.ExamplesUnsafeRec.untaggedRecJob: not verified: printed text unchecked: substitution marks unsafe_rec Evidentc.Realization.Evidence.ExamplesUnsafeRec.untaggedRecJob
-/
#guard_msgs in
#generate_with_evidence untaggedRecJob

-- Tagged, with a block it names for itself: the body calls `goodJob`, which the block lists.
-- Refused, since a block of Lean's lists the `_unsafe_rec` itself and only `_unsafe_rec`
-- members of tagged safe definitions.
open Lean in
run_cmd Elab.Command.liftCoreM do
  let type ← Meta.MetaM.run' (Meta.inferType (mkConst ``goodJob))
  let n := `Evidentc.Realization.Evidence.ExamplesUnsafeRec.blockRecJob._unsafe_rec
  addDecl (.defnDecl (mkDefinitionValEx n [] type (mkConst ``goodJob) .opaque .partial
    [``goodJob]))

def blockRecJob : Job scale needSmall wordConvention := failJob

open Lean in
run_cmd Elab.Command.liftCoreM <|
  Meta.markAsRecursive `Evidentc.Realization.Evidence.ExamplesUnsafeRec.blockRecJob

/--
error: refuse Evidentc.Realization.Evidence.ExamplesUnsafeRec.blockRecJob: not verified: printed text unchecked: substitution marks unsafe_rec Evidentc.Realization.Evidence.ExamplesUnsafeRec.blockRecJob
-/
#guard_msgs in
#generate_with_evidence blockRecJob

end Evidentc.Realization.Evidence.ExamplesUnsafeRec
