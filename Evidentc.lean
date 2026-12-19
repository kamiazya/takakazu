import Evidentc.StringEq
import Evidentc.Sha256
import Evidentc.Json
import Evidentc.Claim
import Evidentc.Report
import Evidentc.Fingerprint
import Evidentc.Template
import Evidentc.Target.Binary32
import Evidentc.Target.Loop
import Evidentc.Target.Memory
import Evidentc.Target.Rust
import Evidentc.Target.Wgsl
import Evidentc.Target.WgslPredeclared
import Evidentc.Target.Identifier
import Evidentc.Target.RustIndexed
import Evidentc.Target.WgslIndexed
import Evidentc.Target.RustF32Indexed
import Evidentc.Target.WgslF32Indexed
import Evidentc.Target.Cost
import Evidentc.ContractTarget
import Evidentc.Ir
import Evidentc.Ir.Loop
import Evidentc.Ir.Let
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Ir.SelectLe
import Evidentc.Ir.MixSmoothstep
import Evidentc.Ir.Indexed
import Evidentc.Ir.IndexedLower
import Evidentc.Ir.F32Indexed
import Evidentc.Ir.F32IndexedLower
import Evidentc.Ir.Storage.Kernel
import Evidentc.Ir.Storage.Lower
import Evidentc.Ir.Storage.Frame
import Evidentc.Ir.Storage.Fold
import Evidentc.Ir.Storage.Theorem
import Evidentc.Ir.Storage.Uniform
import Evidentc.Ir.Storage.UniformTheorem
import Evidentc.Ir.Horner
import Evidentc.Ir.Rewrite
import Evidentc.Ir.F32Rewrite
import Evidentc.Ir.F32DivRecip
import Evidentc.Ir.F32ArrayProgram.Defs
import Evidentc.Ir.F32ArrayProgram.ToArray
import Evidentc.Ir.F32ArrayProgram.Target
import Evidentc.Ir.F32ArrayProgram.Lower
import Evidentc.Ir.F32ArrayProgram.Share
import Evidentc.Ir.F32ArrayProgram
import Evidentc.Ir.IndexedRewrite
import Evidentc.Ir.U64
import Evidentc.Ir.U64Native.Rust
import Evidentc.Ir.U64Native
import Evidentc.Ir.Rename
import Evidentc.Ir.Exp
import Evidentc.Ir.ExpTotal
import Evidentc.Wesl.Package
import Evidentc.Outcomes
import Evidentc.Outcomes.Dsl
import Evidentc.Outcomes.Execution.Lang
import Evidentc.Outcomes.Execution.Props
import Evidentc.Outcomes.Execution.Facts
import Evidentc.Outcomes.Execution.Analysis
import Evidentc.Outcomes.Execution.Bound
import Evidentc.Outcomes.Execution.Certify
import Evidentc.Outcomes.Execution.Examples
import Evidentc.Outcomes.Batch.Batch
import Evidentc.Outcomes.Batch.Scope
import Evidentc.Outcomes.Batch.Laws
import Evidentc.Outcomes.Batch.Aggregate
import Evidentc.Outcomes.Batch.Layout
import Evidentc.Outcomes.Batch.Lowering
import Evidentc.Outcomes.Batch.Controls
import Evidentc.Outcomes.Batch.LoweringControls
import Evidentc.Assumed
import Evidentc.Assumed.Target
import Evidentc.Assumed.Lower
import Evidentc.Ir.Params
import Evidentc.Ir.Params.Target
import Evidentc.Ir.Params.Lower
import Evidentc.Ir.Params.U32
import Evidentc.Ir.Params.U32Target
import Evidentc.Ir.Params.U32Lower
import Evidentc.Transform.Pass
import Evidentc.Transform.Program
import Evidentc.Transform.Negative
import Evidentc.Transform.After
import Evidentc.Transform.RewriteLower
import Evidentc.Transform.Repr
import Evidentc.Transform.Refusal
import Evidentc.Transform.NonVacuous
import Evidentc.Frontend.Term
import Evidentc.Frontend.Translate
import Evidentc.Frontend.Reify
import Evidentc.Frontend.Negative
import Evidentc.Backend.Split
import Evidentc.Backend.RustLegal
import Evidentc.Backend.WgslLegal
import Evidentc.Backend.Capability
import Evidentc.Backend.Adapter
import Evidentc.Backend.Difference
import Evidentc.Backend.Negative
import Evidentc.Backend.Array
import Evidentc.Backend.ArrayDifference
import Evidentc.Backend.Declarations
import Evidentc.Backend.Open
import Evidentc.Backend.ToChecked
import Evidentc.Backend.Status

/-!
# evidentc

The shared library of the takakazu generators, named evidentc (a working name until the
final public name is chosen). It holds what generators share regardless of their model:

* `Evidentc.Sha256`: SHA-256 (FIPS 180-4), checked against standard test vectors;
* `Evidentc.Json`: the small JSON writer used for manifests;
* `Evidentc.Claim`: claims with a status, evidence and scope, their manifest rendering,
  and the requirement checker, over the assurance model of evident
  (`Evident.Verification.Assurance`);
* `Evidentc.Report`: manifest claims with a target, a layer and further independent
  supports, read from a manifest (with `Lean.Json`), and the assurance report that counts
  their supports by status for each kernel, target and layer;
* `Evidentc.Fingerprint`: layers with a canonical text, their SHA-256 fingerprints and
  their manifest rendering;
* `Evidentc.Template`: `$name` placeholder templates, used by the printers;
* `Evidentc.Target.Binary32`: an interface to binary32 arithmetic (`Binary32Ops`), over
  which the `f32` parts of the IR and of the target ASTs get their semantics; a finite model
  of IEEE 754 binary32 with round-to-nearest-even on bit patterns (`Binary32.rne`), with
  exactness predicates and the theorems that an exact operation gives the same bits under
  every rounding function that keeps representable values (`Binary32.KeepsRepresentable`,
  `Binary32.mulWith_eq_of_exact` and its siblings), all defined in evident
  (`Evident.Numerics.Binary32`) and named here by their former names; how a target's NaN
  results compare with the model, the literals every target accepts, and the text
  of decimal literals;
* `Evidentc.Target.Loop`: the iteration of a step a constant number of times by structural
  recursion on the count (`forRange`) and the block scope of a loop body (`dropScope`), which
  the semantics of the IR and of both target ASTs share;
* `Evidentc.Target.Memory`: a read and a write of one element of an array by a run-time
  index, and the behavior of an access out of range as a parameter (`Oob` for words, `OobOf`
  for elements of any type), which the indexed programs of the IR and both target ASTs share;
* `Evidentc.Target.Rust` (namespace `Evidentc.Rust`): a Rust AST for small `u32` and
  `f32` subsets, their semantics (on `BitVec 32`, and on any `Binary32Ops`) and its
  printer;
* `Evidentc.Target.Wgsl` (namespace `Evidentc.Wgsl`): a WGSL AST for small `u32` and
  `f32` subsets, their semantics (on `BitVec 32`, and on any `Binary32Ops`, with the
  differences from WGSL's floating point rules listed) and its printer;
* `Evidentc.Target.RustIndexed` and `Evidentc.Target.WgslIndexed`: functions that update an
  array in place, `&mut [u32; N]` and `ptr<function, array<u32, N>>`, by reading and writing
  single words at run-time indices, with their semantics (Rust panics out of range; WGSL's
  out-of-bounds outcomes are the parameter) and printers;
* `Evidentc.Target.RustF32Indexed` and `Evidentc.Target.WgslF32Indexed`: functions that read
  and write single `f32` values of several arrays, `&[f32; N]` or `&mut [f32; N]` and
  `ptr<function, array<f32, N>>`, at run-time indices, with their semantics over every
  binary32 interface and printers;
* `Evidentc.Target.Cost`: a static cost measure of the functions printed from these ASTs, the
  number of operations of each kind written in each function and evaluated by one call, for
  the member `cost` of the manifests; a static measure, not a benchmark;
* `Evidentc.Target.WgslPredeclared`: the predeclared identifiers of WGSL
  (`Wgsl.predeclared`), which every check of the IR (`Ir.Program.checked`,
  `Ir.F32Program.checked`, `Ir.ArrayProgram.checked` and `inPlaceChecked`,
  `Ir.IndexedProgram.checked` and `stateChecked`, `Ir.F32IndexedProgram.checked`) refuses as
  names of parameters, declarations and arrays, and why it refuses the whole list;
* `Evidentc.Target.Identifier`: the rule `Target.validName` on every name that the checks of
  the IR print: a lower snake case ASCII identifier that is not a keyword or reserved word of
  Rust or WGSL, nor a predeclared WGSL identifier, with the sources and the reasons;
* `Evidentc.ContractTarget`: how each predicate of the contract language
  (`Evident.Verification.StatePred`) is represented in Rust and in WGSL;
* `Evidentc.Ir` (namespace `Evidentc.Ir`): an IR over several `u32` variables (`^`, `&`,
  `|`, complement, `<<` and `>>` by constants and by an amount proven below `32`, wrapping `+`
  and `*`, rotations, `/` and `%` by a divisor proven non-zero, and `select` on an unsigned comparison `==` or `<`), with the constant-bound loop
  `for i in 0..N { ... }` (a literal `N`, no `break`, a readable `u32` counter, block-scoped
  declarations), its
  `BitVec 32` semantics, and `Ir.Program.checked`; programs with several result words
  (`Ir.ArrayProgram`), with `Ir.ArrayProgram.checked` and, for a state update,
  `Ir.ArrayProgram.inPlaceChecked`; and programs with an `f32` result
  (`Ir.F32Program`: `f32` `+`, `-`, `*`, `/`, negation, decimal literals, the conversion from
  `u32`, truncation toward zero, floor (toward negative infinity), a bit cast from a `u32` word converted from an `f32` and
  shifted (`Ir.FWord`) and the biased exponent field of an `f32` variable (`Ir.FExpr.exponentField`),
  defined only where Rust and WGSL agree, and `f32` declarations, each
  evaluated once), whose semantics is `Binary32.rne`, with `Ir.F32Program.checked`;
* `Evidentc.Ir.Loop`: a loop of assignments is its body unrolled, with the counter replaced
  by each value (`Ir.Stmt.exec_loop_unroll`), and a loop whose body does not read the
  counter is the body repeated (`Ir.unroll_of_not_reads`);
* `Evidentc.Ir.Let`: a declaration that no later statement of its block assigns
  (`Ir.assigned`, `Ir.iAssigned`) bound immutably, as the lowerings print it (`let` in Rust
  and WGSL), changes no value (`Ir.execLet_rel`, `Ir.execILet_rel`);
* `Evidentc.Ir.RustLower` and `Evidentc.Ir.WgslLower`: its lowerings to the Rust and WGSL
  ASTs, proven to preserve the value of every checked program on every list of arguments
  (`Ir.Program.toRust_eval`, `Ir.Program.toWgsl_eval`; for programs with several result
  words, as an array, `Ir.ArrayProgram.toRust_eval` and `Ir.ArrayProgram.toWgsl_eval`, and as
  an update of the state in place, through `&mut [u32; N]` in Rust and
  `ptr<function, array<u32, N>>` in WGSL, `Ir.ArrayProgram.toRustInPlace_run` and
  `Ir.ArrayProgram.toWgslInPlace_run`; and for `f32` programs, over every
  binary32 interface, `Ir.F32Program.toRust_evalF32`, `Ir.F32Program.toWgsl_evalF32`);
* `Evidentc.Ir.SelectLe`: `a ≤ b` (IEEE 754 compareQuietLessEqual, `Binary32.le`) and WGSL's
  `step`, written with `selectLt` and literals (`Ir.FExpr.selectLe`, `Ir.FExpr.step`), through
  both lowerings (`Ir.FExpr.selectLe_toRust`, `Ir.FExpr.selectLe_toWgsl`), with a sufficient
  condition for them to be checked and kernel-decided controls;
* `Evidentc.Ir.MixSmoothstep` (namespace `Evidentc.Ir.MixSmoothstep`): `mix` and `smoothstep`
  as fixed formulas on `Ir.FExpr` with the operations the IR already has
  (`Ir.MixSmoothstep.mix`: `a * (1 - t) + b * t`; `Ir.MixSmoothstep.smoothstep`:
  `u * u * (3 - 2 * u)` with `u = clamp((x - lo) / (hi - lo), 0, 1)`), lowered by the
  lowerings above as any expression, and the theorems that a NaN operand gives `Binary32.nan`
  in `Binary32.rne` (`Ir.MixSmoothstep.mix_nan`, `Ir.MixSmoothstep.smoothstep_nan`). Incubated
  in experiments/f32-mix-smoothstep, removed when it moved here;
* `Evidentc.Ir.Horner`: polynomials in one `u32` variable (sums and products of the variable
  and literals) recognized with their coefficients in `BitVec 32` (`Ir.Expr.polyIn`) and
  written in Horner's form, `x * (...) + c`, where that has fewer operations (`Ir.Expr.horner`),
  proven to keep the value in every environment (`Ir.Expr.eval_horner`), since wrapping `+`
  and `*` form a commutative ring;
* `Evidentc.Ir.Rewrite`: rewrites of `u32` programs before lowering, constant folding,
  shared subexpressions computed once, and Horner's form (`Evidentc.Ir.Horner`) where the
  static cost of the lowered functions is lower with it than with sharing alone
  (`Ir.ArrayProgram.shareHorner`), each proven to keep the value of the program on every
  list of arguments in `BitVec 32` (`Ir.ArrayProgram.rewrite_eval`, `Ir.Program.rewrite_eval`)
  and applied only where the result stays checked (`Ir.ArrayProgram.rewrite_checked`), so
  that the lowered functions return the value of the original program
  (`Ir.ArrayProgram.rewrite_toRust?_eval` and its siblings); with the record of what was
  applied, for the member `rewrites` of the manifests;
* `Evidentc.Ir.F32Rewrite`: rewrites of `f32` programs before lowering, powers written as
  their product trees and shared subexpressions computed once by an `f32` declaration, proven
  to return the same value over every binary32 interface, and so the same bits in
  `Binary32.rne` on every argument (`Ir.F32Program.rewrite_evalWith`,
  `Ir.F32Program.rewrite_eval`), composed with the checked lowerings
  (`Ir.F32Program.rewrite_toRust?_eval`, `Ir.F32Program.rewrite_toWgsl?_eval`); and,
  separately, the division by a power of two as a multiplication by its reciprocal
  (`Ir.F32Program.rewriteDivPow2`), proven to return the same bits in `Binary32.rne` on every
  argument (`Ir.F32Program.rewriteDivPow2_eval`, from `Binary32.div_eq_mul_of_isReciprocal`)
  but not over every interface; on WGSL, where division is within 2.5 ULP and multiplication
  correctly rounded, it can only narrow the results allowed (an argument by hand in the
  module); the rewrites that change the rounding in `Binary32.rne` are in
  `Evidentc.Ir.F32DivRecip`;
* `Evidentc.Ir.F32ArrayProgram`, with `.Defs`, `.ToArray`, `.Target`, `.Lower` and `.Share`
  (namespace `Evidentc.Ir`, and `Evidentc.Rust`, `Evidentc.Wgsl` for the target ASTs): `f32`
  programs with several results (`Ir.F32ArrayProgram`), beside `Ir.F32Program`, with their
  check and their semantics over every binary32 interface (`Ir.F32ArrayProgram.checked`,
  `Ir.F32ArrayProgram.evalWith`, `Ir.F32ArrayProgram.length_evalWith`; a program with no
  result is not checked), `Ir.F32Program.toArray`, which keeps the value and the check
  (`Ir.F32Program.toArray_evalWith`, `Ir.F32Program.toArray_checked`), the Rust function that
  returns `[f32; N]` and the WGSL function that returns `array<f32, N>`
  (`Rust.F32ArrayFnDef`, `Wgsl.F32ArrayFnDef`) with the lowerings proven to return the list the
  program returns over every binary32 interface (`Ir.F32ArrayProgram.toRust?_eval`,
  `Ir.F32ArrayProgram.toWgsl?_eval`, `Ir.F32ArrayProgram.toWgsl?_noConstArith`), and the
  sharing of a subexpression across the results and the trailing declarations with the
  powers expanded first (`Ir.F32ArrayProgram.rewrite`), proven to keep the value over every
  binary32 interface and the check (`Ir.F32ArrayProgram.rewrite_evalWith`,
  `Ir.F32ArrayProgram.rewrite_checked`, `Ir.F32ArrayProgram.rewrite_toRust?_eval`,
  `Ir.F32ArrayProgram.rewrite_toWgsl?_eval`). Incubated in experiments/f32-array-program,
  removed when it moved here;
* `Evidentc.Ir.F32DivRecip`: the division by a literal constant `c` as a multiplication by the
  literal of `rne(1/c)` (`Ir.F32Program.rewriteDivRecip`), opt-in and separate from the
  exact rewrites, because it changes the rounding: proven to return in `Binary32.rne` the bits
  of the program with each replaced `x / c` computed as `x * rne(1/c)`
  (`Ir.F32Program.rewriteDivRecip_eval`), with a record of every replaced division; its change
  of the error bound is proven over ℝ in `experiments/binary32-real`
  (`Binary32Real.mul_recip_rel`, `Binary32Real.mul_recip_err`, composed through
  `Binary32Real.recipModel` for a program with any parameters whose declarations and result
  translate to `Binary32Real.Expr`, the declarations inlined, `Binary32Real.rewriteDivRecip_allowed_decls`);
  there is no `f32` Horner's form: it changes the rounding, and the error analysis of
  `Binary32Real.Expr` composes no `+` or `-` (docs/horner-form.md);
* `Evidentc.Ir.IndexedRewrite`: the same constant folding and shared subexpressions for
  indexed programs (`Ir.IndexedProgram.rewrite`: sharing within a run of declarations, loads
  and stores, which never merges loads, proven to leave the same words under every behavior
  out of range, `Ir.IndexedProgram.rewrite_runWith`), the folding of the indices of `f32`
  indexed programs (`Ir.F32IndexedProgram.rewrite_runWith`) and the division of their stored
  values by a power of two (`Ir.F32IndexedProgram.rewriteDivPow2_run`), and the rewrite of a state update
  lowered in place (`Ir.ArrayProgram.rewriteInPlace_eval`), each kept only where the program
  passes the check of its lowering, and composed with the checked lowerings;
* `Evidentc.Ir.U64`: `u64` values as pairs of `u32` words, a modelling pattern rather than a
  type of the IR (the reasons are in the module): IR expressions for `^`, wrapping `+` with
  carry, wrapping `*` (the upper word of a 32-bit product from 16-bit halves, as WGSL has no
  32 × 32 → 64 product), shifts by constants and the halves, each proven to compute the
  `BitVec 64` operation (`Ir.U64.Pair.eval_add`, `Ir.U64.Pair.eval_mul`, ...); a program built
  from them is lowered by the lowerings above, whose theorems cover it unchanged;
* `Evidentc.Ir.U64Native` (namespace `Evidentc.Ir.U64Native`): a second Rust lowering of such a
  pair program, a lowering option (`Ir.U64Native.U64Repr`, pairs or native), to the `u64`
  subset of Rust of `Evidentc.Ir.U64Native.Rust` (its AST, semantics and printer,
  `Ir.U64Native.Rust.FnDef`): `Ir.U64Native.toNative?` reads the program back as a `u64`
  function and accepts it only where the pair program built back from it is the given program,
  with the theorem that the halves of its values are the words of the pair program on every
  list of arguments (`Ir.U64Native.Rust.FnDef.toPairProgram_eval`, `Ir.U64Native.toNative?_eval`,
  `Ir.U64Native.toNative?_eval_of`); it takes the pair program before the rewrites and refuses
  the rewritten one, and WGSL keeps the pairs. Incubated in experiments/u64-native, removed when
  it moved here;
* `Evidentc.Ir.Rename`: the renaming of the `f32` variables of expressions and declarations
  (`Ir.FExpr.rename`, `Ir.renameDecls`, with a prefix `Ir.prefixDecls`), proven to keep the
  value of declarations that read only names in scope, for an injective renaming
  (`Ir.execFDecls_rename`), so that a list of declarations can be spliced more than once;
* `Evidentc.Ir.Exp`: `exp` on binary32 as an `f32` program (`Ir.Exp.program`): argument
  reduction by `ln 2` with a two-part constant, a polynomial in Horner form and a scale built by
  a bit cast; its value is stated over every binary32 interface (`Ir.Exp.program_evalWith`);
  its error bound against the real exponential is proven in experiments/binary32-real;
  `Ir.Exp.decls p x` and `Ir.Exp.result p` are its declarations and result with the prefix `p` on
  the argument expression `x`, of value `Ir.Exp.value` (`Ir.Exp.decls_evalWith`);
* `Evidentc.Ir.ExpTotal` (namespace `Evidentc.Ir.ExpTotal`): `exp` on every binary32 bit
  pattern as a checked `f32` program (`Ir.ExpTotal.program`, `Ir.ExpTotal.program_checked`), a
  renamed splice of `Ir.Exp.program`'s declarations at `x` on `|x| ≤ 87` and at `x / 2`, squared,
  outside it, with the scale clamped and the thresholds as `selectLt`; its value is stated over
  every binary32 interface (`Ir.ExpTotal.program_evalWith`), it has a value on every bit pattern
  (`Ir.ExpTotal.total`), returns a NaN unchanged, `+∞` from `H = 88.72283935546875` up and `+0`
  where `0 - x` exceeds `103.972076416015625` (`Ir.ExpTotal.value_of_isNaN`,
  `Ir.ExpTotal.value_of_not_lt_H`, `Ir.ExpTotal.value_of_lt_nx`), and its Rust and WGSL
  lowerings return that value (`Ir.ExpTotal.rust_evalF32`, `Ir.ExpTotal.wgsl_evalF32`); the guard
  `x` on `|x| ≤ 87`, `+0` otherwise, followed by `Ir.Exp.program`, is the program
  `Ir.ExpTotal.guarded` (`Ir.ExpTotal.guarded_evalWith`). The bounds over ℝ need mathlib and are
  not here. Incubated in experiments/exp-total, removed when it moved here;
* `Evidentc.Ir.Indexed`: indexed programs (`Ir.IndexedProgram`), which update one array of
  words in place with `load` and `store` at index expressions, and loops over them; every index
  of a checked program is proven within the length of the array, from an interval computed
  from the loop bounds (and from the declarations before it in its run of declarations, loads
  and stores), whose lower end lets an index go below a value, as `c - 1` for
  `c ≥ 1` (`Ir.Expr.bound_sound`), so the result does not depend on what an access out of
  range would do (`Ir.IndexedProgram.runWith_eq_run`);
* `Evidentc.Ir.IndexedLower`: their lowerings to Rust and WGSL, proven to leave the same words
  in every array (`Ir.IndexedProgram.toRust_run`; `Ir.IndexedProgram.toWgsl_run`, for every
  out-of-bounds outcome that WGSL allows);
* `Evidentc.Ir.F32Indexed`: `f32` indexed programs (`Ir.F32IndexedProgram`), which read and
  write single `f32` values of several arrays at checked indices, as a stencil reads the
  current and previous fields of a grid and writes the next one; their semantics is over
  every binary32 interface, the IR's being `Binary32.rne`, and the result does not depend on
  what an access out of range would do (`Ir.F32IndexedProgram.runWith_eq_run`);
* `Evidentc.Ir.F32IndexedLower`: their lowerings to Rust and WGSL, proven to leave the same
  arrays over every binary32 interface (`Ir.F32IndexedProgram.toRust_runWith`;
  `Ir.F32IndexedProgram.toWgsl_runWith`, for every out-of-bounds outcome);
* `Evidentc.Ir.Storage` (namespace `Evidentc.Ir.Storage`): a WGSL compute entry point over
  storage buffers with one cell per invocation (`Kernel`, its printer and a modelled semantics
  of a dispatch as some sequential order of whole invocations), the checked per-cell lowering
  of an `f32` indexed program to it (`Lower`, `toKernel?`), and the theorem that a dispatch of
  every id of the grid once, in any order, leaves the arrays the loop program leaves
  (`Frame`, `Fold`, `Theorem`: `toKernel?_dispatch`, `toKernel_valid`); the same with `f32`
  and `u32` scalar parameters in one uniform binding (`Uniform`, `UniformTheorem`:
  `toUKernel?_dispatch`). Moved from experiments/storage-lowering, which keeps the wave
  step, its generator and its negative controls;
* `Evidentc.Wesl.Package` (namespace `Evidentc.Wesl`): a model of a WESL package
  (modules, declarations, imports, exports), its layout rule `Layout` with the checker
  `checkLayout` (`checkLayout_iff`), and a model of linking (resolution, stripping,
  renaming), with the theorems that every module of a package that follows the rule
  links on its own (`link_standalone`), that renaming is injective (`QName.mangle_inj`),
  and that stripping keeps the value of every kept function (`strip_eval`). That
  the real `wesl` linker links like this model is an assumption;
* `Evidentc.Outcomes` (namespace `Evidentc.Outcomes`): declared success and failure outcomes
  of a function (`Outcomes.Decl`: the input space, the failures in order of precedence with
  their kind, payload and witness, and the success relation), a requirement stated apart
  (`Outcomes.Requirement`), and a Boolean check proven to imply every property of
  `Outcomes.Satisfies` (`Outcomes.satisfies_of_check`, `Outcomes.satisfies_of_checkAll`),
  whose pointwise obligation is also necessary (`Outcomes.checkAt_of_satisfies`); it imports
  Lean core only. Moved from experiments/failure-outcomes, which keeps the examples and the
  falsification controls;
* `Evidentc.Outcomes.Dsl`: the notation `declare_outcomes`, a macro that writes an
  `Outcomes.Decl`; that it gives the intended object is shown per declaration, by `rfl`;
* `Evidentc.Outcomes.Execution` (namespace `Evidentc.Outcomes.Execution`): a small language
  of `u32` programs (`Lang`) whose runs keep a returned outcome of `Evidentc.Outcomes`, an
  abnormal event and exhausted fuel apart, with the abnormal events' treatment a parameter
  (`Policy`); the properties safety, termination and a fuel bound, kept apart (`Props`); the
  facts the analysis tracks and the soundness of its reading of expressions (`Facts`,
  `eval_sound`); a decidable safety analysis proven sound against the strict semantics
  (`Analysis`, `exec_sound`, `run_safe`) and a static fuel bound (`Bound`, `exec_bound`); and
  the end-to-end link to a declaration (`Certify`, `Realizes.exec`): an accepted program whose
  outcomes are `Certified` returns, for every declared input, every policy and every fuel at
  least the bound, one outcome the declaration admits; and concrete programs the analysis
  accepts and rejects, decided by the kernel, so that it is not vacuous (`Examples`). It has no
  lowering to the IR or the target ASTs. Moved from experiments/failure-execution;
* `Evidentc.Outcomes.Batch` (namespace `Evidentc.Outcomes.Batch`): a batch of scalar outcomes
  of `Evidentc.Outcomes` and its observation (`Batch`): agreement with the sequential reference
  under every schedule that covers the batch (`observe_run`), each cell admitted by a
  declaration the scalar function satisfies (`run_admits`); invalidation scopes and dependent
  stages with no silent drop (`Scope`, `stage_no_silent_drop`); aggregates independent of the
  schedule (`Laws`, `schedule_independent`) and the failure aggregates of a batch (`Aggregate`,
  `failureSet_bit`, `minSentinel_decode`); the batch lowered to one `u32` array of
  the indexed IR, with status and value words, a bit mask and a sentinel, preserved by the Rust
  and WGSL lowerings (`Layout`; `Lowering`: `Layout.run_batch`, `Layout.lowered_batch`); and
  falsification controls decided by the kernel (`Controls`, `LoweringControls`). Concurrent
  execution is modelled only as orders of whole invocations. Moved from
  experiments/batch-failures;
* `Evidentc.Assumed` (namespace `Evidentc.Assumed`): `f32` programs with calls of assumed
  operations (`Assumed.AssumedOp`, `Assumed.Decl`, `Assumed.AProgram`), operations such as `exp`
  whose result a target provides and is only assumed to lie within a stated bound; their check
  (`Assumed.AProgram.checked`), contracts (`Assumed.Contract`, the results an operation permits)
  and a relational semantics (`Assumed.AProgram.Permits`, each call returning any permitted
  result), a conservative extension of `Ir.F32Program` (`Assumed.AProgram.checked_ofCore`,
  `Assumed.permits_ofCore`); `Evidentc.Assumed.Target`: Rust and WGSL functions with such calls,
  their relational semantics and printers; `Evidentc.Assumed.Lower`: the lowerings, whose
  results under every contract are, for every checked program, exactly those the program permits
  (`Assumed.AProgram.toRust_results_iff`, `Assumed.AProgram.toWgsl_results_iff`), so a target
  contract within the IR's gives only permitted results (`Assumed.AProgram.toRust_sound`,
  `Assumed.AProgram.toWgsl_sound`). Moved from experiments/assumed-ops, which keeps the
  operation `exp`, its Beer–Lambert channel and its claims;
* `Evidentc.Ir.Params` (namespace `Evidentc.Ir`): `f32` indexed programs with `f32` and `u32`
  scalar parameters bound once per run (`Ir.ParamProgram`, its semantics `runWith` and check
  `checked`), with no parameters the core program (`Ir.ParamProgram.runWith_nil`,
  `Ir.ParamProgram.checked_nil`); `Evidentc.Ir.Params.Target`: the Rust and WGSL `f32` indexed
  functions with scalar parameters after the arrays (`Rust.PFnDef`, `Wgsl.PFnDef`, in the
  namespaces `Evidentc.Rust` and `Evidentc.Wgsl`), their semantics and printers;
  `Evidentc.Ir.Params.Lower`: the lowerings, proven for every checked program
  (`Ir.ParamProgram.toRust_runWith`, `Ir.ParamProgram.toWgsl_runWith`); `Evidentc.Ir.Params.U32`,
  `.U32Target` and `.U32Lower`: the same for `u32` indexed programs with `u32` parameters
  (`Ir.U32ParamProgram`, `Rust.U32PFnDef`, `Wgsl.U32PFnDef`). Moved from
  experiments/scalar-params, which keeps the wave, gather and heat programs, the mutated
  lowerings and the claims;
* `Evidentc.Transform` (namespace `Evidentc.Transform`): a contract for semantics-preserving
  passes (`Pass`: source and target languages, a precondition, the postcondition it
  establishes, and relations of inputs and of observations, with its soundness) whose
  composition needs only the bridge from one postcondition to the next precondition
  (`Pass.comp`), and checked passes that return a program or a diagnostic and compose with no
  bridge (`Checked.comp`); the shared `u32` `Ir.Program` rewrite and the Rust and WGSL
  lowerings as instances (`Program`, `rewritePass_exact`, `rustLower_exact`,
  `wgslLower_exact`), the end-to-end theorems obtained by composition (`rustChain_eval`,
  `wgslChain_eval`, `rustChecked_run`, `wgslChecked_run`), and the existing
  `Ir.Program.rewrite_toRust?_eval` and `Ir.Program.rewrite_toWgsl?_eval` derived from it
  (`rewrite_toRust?_eval'`, `rewrite_toWgsl?_eval'`); and negative controls (`Negative`).
  Moved from experiments/transform-composition;
* `Evidentc.Transform.After`: a checked pass after a transformation of source programs that
  computes a chosen reference program (`Checked.sound_after`, `Checked.eval_after`), keeping
  the pass's own relations; with a reference other than the program itself, correctness
  relative to that reference, not equivalence to the original program;
* `Evidentc.Transform.RewriteLower`: the checked `f32` lowerings to Rust and WGSL, generic over
  `Binary32Ops` (`f32Rust`, `f32Wgsl`), and the indexed lowerings (`indexedRust`, and
  `indexedWgsl`, whose input carries the behaviour out of range), as instances; the eight
  rewrite-then-lower theorems of `Ir.F32Program` (`rewrite`, `rewriteDivPow2`,
  `rewriteDivRecip`) and `Ir.IndexedProgram` (`rewrite`) rederived from `Checked.eval_after`
  with identical statements (`F32Program.rewrite_toRust?_eval'` and the others); and the
  refutation of `rewriteDivRecip` with the program itself as reference
  (`divRecip_id_hr_refuted`, `divRecip_id_refuted`: `x / 3` at `x = 5` in `Binary32.rne`);
* `Evidentc.Transform.Repr`: two lowerings whose correctness is not equality, as instances of
  `Checked`: `u64Native`, the native `u64` Rust lowering `Ir.U64Native.toNative?`, a change of
  representation (inputs and observations related through `Ir.U64Native.halves`), and
  `assumedRust`, `assumedWgsl`, the lowerings `Assumed.AProgram.toRust?` and `toWgsl?`, a
  refinement relative to the assumed contract `C` (every result under the target's contract
  `B` is permitted under `C`, given `B.Sub C`; nothing about a real `exp` or hardware);
  `Ir.U64Native.toNative?_eval`, `toNative?_eval_of`, `Assumed.AProgram.toRust_sound` and
  `toWgsl_sound` rederived from them with identical statements (`U64Native.toNative?_eval'`
  and the others); and the refutations of the halves read lower first
  (`ReprControl.u64Native_loHi_refuted`) and of the lowering without `B.Sub C`
  (`ReprControl.assumedRust_without_sub_refuted`);
* `Evidentc.Transform.Refusal`: the kinds of a compile-time refusal (`Refusal.Kind`:
  capability, precondition, evidence, internal; run-time outcomes such as traps, `Oob`, `Abn`
  and NaN are observations, not refusals), checked passes whose diagnostics have a type `E`
  (`CheckedE`, `CheckedE.comp`) and their rendering to `Checked`, which accepts the same
  programs (`CheckedE.toChecked_run_ok`, `toChecked_accepts`, `toChecked_ensures`) and commutes
  with composition (`CheckedE.toChecked_comp`); and acceptance of at least one program
  (`Checked.AcceptsSome`, `CheckedE.AcceptsSome`, from `Accepts` and a witness);
* `Evidentc.Transform.NonVacuous`: each checked lowering of `Evidentc.Transform` (`u64Native`,
  `assumedRust`, `assumedWgsl`, `rustChecked`, `wgslChecked`, `f32Rust`, `f32Wgsl`,
  `indexedRust`, `indexedWgsl`) accepts a small concrete program (`u64Native_acceptsSome` and
  the others), so their soundness is not vacuous;
* `Evidentc.Frontend` (namespace `Evidentc.Frontend`): a bounded frontend from ordinary Lean
  functions on `BitVec 32` to the shared `u32` `Ir.Program`: a well-scoped term language whose
  variables cannot leave their scope (the module `Term`: `Exp`, `Body`, `Model` and its
  denotation); a translation to `Ir.Program` that refuses a name bound twice and keeps the value
  (`Translate`, `Model.toProgram_eval`), a checked translation that returns only programs
  `Ir.Program.checked` accepts, composed with the Rust and WGSL lowerings
  (`Model.toChecked_lowerings`, `Model.toRust_eval`, `Model.toWgsl_eval`); the command
  `model_frontend M from f` that reads a Lean definition into a model and adds the theorem
  `M.denote_eq`, checked by the kernel, so the reader is not trusted (`Reify`), and that holds
  each literal as the numeral of its value, obtained by reduction, not by compiled code; and
  negative controls for wrong bindings, scope and type mismatches, a silently narrowed domain,
  unsupported Lean terms, a failed command that leaves no model without its theorem, and
  literals whose compiled value is not their value (`Negative`). Each refusal of
  `model_frontend` has a kind of refusal (`Refusal.Kind`, the mapping in `Reify`), says what is
  expected where that can be said exactly, and names where the definition is declared, not a
  position inside it. Moved from
  experiments/model-frontend;
* `Evidentc.Backend` (namespace `Evidentc.Backend`): the check of the shared `u32` IR split
  per target. Every conjunct of `Ir.Program.checked` becomes an issue with a reason code that
  says whose restriction it is and whether a lowering theorem needs it, and the check is
  exactly the absence of issues (`Split`, `Program.checked_iff_split`). The Rust and WGSL
  lowering theorems need only the IR's validity and their own target's legality (`RustLegal`,
  `WgslLegal`, `Program.toRust_eval_of_legal`, `Program.toWgsl_eval_of_legal`). A capability interface
  says what a backend realizes, with which relation to the IR and which assurance, and a
  legalization accepts a program with a proof of the target's legality or rejects it with
  explicit diagnostics (`Capability`, `legalize_ok`). The Rust and WGSL adapters reuse the
  shared lowerings unchanged (`Adapter`), and their prerequisites are declared exactly
  (`Declarations`). The same split is made for `Ir.ArrayProgram` (`Array`). Open adapters
  carry their own legality and issue type (`Open`). Controls show the capability differences
  between the targets (`Difference`, `ArrayDifference`) and reject wrong declarations
  (`Negative`). Each diagnostic has a kind of refusal (`ToChecked`, `Diagnostic.kind`, with a
  concrete refusal of each kind), and an adapter is a checked pass with its diagnostics as the
  error (`Adapter.toCheckedE`) that accepts every checked program for the Rust and WGSL
  adapters (`rustAdapter_toCheckedE_accepts`, `wgslAdapter_toCheckedE_accepts`). A capability's
  assurance is read as a claim's status by the greatest monotone map below the map by name,
  which sends `assumed` to `unknown`, since the backend's order puts `assumed` below `tested`
  and the order of statuses does not (`Status`, `Assurance.toStatus`,
  `Assurance.status_not_monotone`). Moved from
  experiments/target-capabilities, whose demonstration on two models is archived as
  target-capabilities-models.

Other lowerings from a model to a target AST stay with the generator that defines the model.

It depends on Lean core and on evident (`Evident`, in `std/`), which depends on
Lean core only.
-/
