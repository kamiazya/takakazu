# Research: removing unobserved computation from `u32` IR programs (candidate)

This note belongs to the candidate module `Evidentc.Ir.Prune`. It is research on a scoped branch,
not a guarantee: the module is not imported by `Evidentc.lean` nor by an entry module, changes no
existing pass, pipeline, capability table or backend target, and makes no claim about the
generated code beyond its theorems.

## Pre-registration (written before the module; not edited afterwards)

### What was known before writing the pass

Read from `Evidentc/Ir.lean` before any code was written:

* `Program.checked` and `ArrayProgram.checked` already contain `valuesRead`: the value of every
  declaration and every assignment must be possibly read later (a may-read liveness, `live`).
  A checked program therefore has no declaration that no later statement or result reads.
* A declaration of `x` may be followed by assignments to `x`. Removing only `decl x e` leaves an
  assignment to an unbound name, which the IR gives no value. The unit of removal must be the
  variable: its declaration and every assignment to it.
* `valuesRead` counts a read of `x` by an assignment to `x` itself (`x = x + 1` in a loop), so a
  checked program can contain a variable whose value reaches neither a result nor any other
  variable ("faint" variable). Whether rustc reports such a variable is not known here.
* `Expr.eval` has no trap: division and remainder by zero and oversized shifts have values; the
  only failures of `Program.eval` are an unbound name, an assignment to an immutable or unbound
  name, duplicate parameters and a wrong number of arguments.

### Hypotheses

* **H1 (semantics).** Removing a set `D` of variables (every `decl` and `assign` of a name in
  `D`, at every depth), where no kept statement and no result reads a name of `D`, no parameter
  and no loop counter is in `D`, keeps `eval` exactly on every program that passes the scope
  check (`Ir.inScope`, part of `checked`), and on every program refines it: an original value
  `some w` is kept, and an original `none` may become `some`. Which of these two happens on
  unchecked programs is to be decided by a proof or a concrete counterexample, not assumed.
* **H2 (composition).** The pass is a `Transform.Checked` instance (exact where H1 is exact) that
  composes with the existing checked Rust and WGSL lowerings (`Checked.comp`, `Pass.toChecked`
  of `rustLower` / `wgslLower`), giving end-to-end theorems: the lowered pruned program returns
  what the original program returns.
* **H3 (cost).** The pass never increases the number of statements (counted with loop bodies),
  and strictly decreases it when the dead set it computes is non-empty.

### Acceptance criteria

* `Program.prune_eval` and `ArrayProgram.prune_eval` (exact, under the scope check) and the
  refinement theorems without it; the `Checked` instances; the Rust and WGSL corollaries for
  `Program` and `ArrayProgram`.
* Non-vacuity, by `decide` or `rfl`: the pass removes something from a model program of the
  repository (or a realistic one), including at least one checked program if such a program
  with a dead variable exists, and the pruned program is `checked`.
* Axioms only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`.

### Negative controls (each proven)

* (a) Removing a declaration that is read changes the result (a concrete program): a naive
  "remove any declaration" is refuted.
* (b) The unchecked case: a concrete program whose `eval` is `none` and whose pruned `eval` is
  `some`, or a proof that none exists.
* (c) A declaration whose expression would fail if evaluated: state what removing it does in
  the IR semantics, and what it would mean if failures were observable.
* (d) A checked program with nothing dead is left unchanged.

### Out of scope

`F32Program`, indexed and `f32` array programs; removal of dead assignments to live variables
(statement-level liveness); the choice of observations (which results a specialization keeps)
is the input, not part of this pass; emitted and compiled cost beyond the statement count.

## Findings

(Appended after the work; the pre-registration above is unchanged.)

Revision: base `298993e`, Lean `v4.36.0`, no mathlib. Modules `Evidentc.Ir.Prune` and
`Evidentc.Ir.Prune.Chain`; axiom shards `tests/library/axioms/Evidentc.Ir.Prune.txt` and
`tests/library/axioms/Evidentc.Ir.Prune.Chain.txt` (96 theorems, each on `propext`,
`Classical.choice`, `Quot.sound` or fewer; no `sorry`, no native evaluation).

### H1: supported, with the stated split

* Proven: `Ir.Program.pruneWith_eval_of_some`, `Ir.ArrayProgram.pruneWith_eval_of_some`
  (refinement on every program, for every dead set accepted by `pruneOk`), and
  `Ir.Program.pruneWith_eval`, `Ir.ArrayProgram.pruneWith_eval`, `Ir.Program.prune_eval`,
  `Ir.ArrayProgram.prune_eval` (equality under the scope check alone, which is weaker than
  `checked`; `prune_eval_of_checked` for checked programs).
* The exactness rests on a new totality lemma: a program that passes the scope check has a value
  on every list of arguments of the right length with distinct parameters
  (`Ir.Program.eval_isSome_of_scoped`, `Ir.ArrayProgram.eval_isSome_of_scoped`, through
  `Ir.execStmts_total`). It was not in the library before.
* Refuted for unscoped programs: `unscoped_refined` (`none` becomes `some`). The other
  direction never happens (refinement theorem).
* The literal form of H1 ("remove a `decl x e` that nothing later reads") never fires on a
  checked program, since `valuesRead` rejects such a declaration; the pass that does fire on
  checked programs removes a variable (declaration and assignments), as pre-registered.

### H2: supported for what the chains accept; the chains do not accept every pruned program

* Proven: `pruneChecked`, `arrayPruneChecked` (exact checked passes), composed with
  `(rustLower name).toChecked`, `(wgslLower name).toChecked` and the array lowerings by
  `Checked.comp`; `prunedRust_eval`, `prunedWgsl_eval`, `arrayPrunedRust_eval`,
  `arrayPrunedWgsl_eval`; acceptance is characterized (`prunedRust_ok_iff`,
  `arrayPrunedRust_ok_iff`, `arrayPrunedWgsl_ok_iff`).
* Refuted: "pruning keeps `checked`". `partial_not_checked`: a checked program whose pruned
  form leaves the initial value of a kept variable unread, which `valuesRead` rejects, and the
  chain refuses it (`partial_rust_refused`). A statement-level dead-store removal would be
  needed for that; it is not part of this pass.

### H3: supported

`Ir.Program.size_prune`, `Ir.ArrayProgram.size_prune` (never more statements, loop bodies
included) and `Ir.Program.size_prune_lt`, `Ir.ArrayProgram.size_prune_lt` (strictly fewer when
the dead set is not empty). Emitted and compiled cost were not measured.

### Non-vacuity

* `lowLane` (the `u64` prefix XOR of `experiments/prefix-xor`, `program64`, copied, observing
  only its lower mask word): not checked as written; the pass removes 7 of 13 statements
  (`lowLane_dead`, `lowLane_prune`, `lowLane_size`), the result is checked and both chains accept
  it (`lowLane_rust_ok`, `lowLane_wgsl_ok`), and the emitted functions return the second word of
  `program64` on every input (`lowLane_rust_eval`, `lowLane_wgsl_eval`). This is the shape of a
  lane specialization: choosing the observed results is the input; removing the work that only
  the other lanes need is the pass.
* `faint`: a checked program with a variable read only by its own updates in a loop; the pass
  removes it and the result is checked (`faint_prune`, `faint_pruned_checked`). Tested, not
  proven: a hand-written Rust equivalent of `faint` (not the emitted code) compiles with
  `rustc 1.97.0 -D warnings` without a report, so `valuesRead` agrees with rustc there.
* `program64_prune`: nothing is removed from a checked program without dead variables.

### Negative controls

* (a) `readDecl_refuted` (value lost), `shadowDecl_refuted` (value changed, 7 to 3),
  `declOnly_refuted` (removing the declaration but not the assignments loses the value);
  `pruneOk` rejects the first two sets.
* (b) `unscoped_refined`, `unscoped_refused`.
* (c) The IR has no trap: `Ir.Expr.eval_isSome` (every expression whose names are bound has a
  value; `a / 0 = 0`). `trapping`: a dead `a / 0`; the removal is exact in the IR
  (`trapping_eval`), the original is not checked and the pruned program is
  (`trapping_checked`). If failures were observations (in Rust, `u32` division by zero panics in
  every build profile; only overflow checks depend on the profile), removing an unobserved trapping computation would change the observable
  failure: the original program would fail where the pruned one returns. These theorems do not
  cover such a semantics; a pass for it would have to keep, or prove free of failure, every
  computation it removes.

### Limitations

* `F32Program`, indexed and `f32` array programs are not covered.
* The dead set is per name and flow-insensitive: a dead store to a live variable stays.
* The full library suite (`tests/library/check.sh`, which builds every module) was not run;
  the shards were generated with the same `Axioms.lean` command over the new modules and their
  imports, and the other 14 shards that this produced equal the committed ones.
* Not started: a small-effect counterexample (a removed computation with an effect other than
  failure, for the issue's effect requirement; the IR has no effects to remove).
* Not started: preservation of security observations (#558); only functional equivalence of
  `eval` is proven.
* Not started: the mask-fixed kernel of #564 (`lowLane` is a lane projection of an existing
  model, not that kernel).
* Not started: emitted and compiled code cost (#147); only the IR statement count is measured.
* The pass removes possibly failing work without justification (negative result (e) below).

## Findings, second revision (after an independent review)

Appended; the pre-registration is unchanged. The first revision's sections were edited in place
in two ways only: the panic wording of control (c) was corrected (division by zero panics in Rust
in every build profile, not only in debug builds), and lines were added to its Limitations (the
four items not started and the pointer to negative result (e) below). The count of 96 theorems
above is that of the first revision.

### Negative result: possibly failing work is removed without evidence

The chain accepts and lowers `trapping` (a dead `a / 0`), whose original the ordinary checked
lowering refuses: `trapping_rust_ok`, `trapping_wgsl_ok`, `trapping_toRust_refused`
(`Evidentc.Ir.Prune.Chain`). The pass removes the division only because the IR gives `a / 0` a
value; in Rust that division panics. In WGSL, u32 division by zero yields a defined value and
does not fail, so `trapping_wgsl_ok` shows only that the chain accepts the program, not a lost failure. The issue asks to refuse removing possibly failing work
without justification, and this pass does not: it does not meet that requirement. A fix would
be a side condition on every removed expression (for example the operand rules of
`Expr.checked`: non-zero divisor, shift amount below 32), so that only work that cannot fail in
the targets is removed. This is about the targets' failure, not a claim about the declared
failure semantics of #360, which this work does not model.

### Control labels

The pre-registered control (d), "a checked program with nothing dead is left unchanged", is
`program64_prune`. The control found afterwards, a checked program whose pruned form is not
checked (`partial_not_checked`, `partial_rust_refused`), is labelled (f), and the negative result
above (e). `prunedWgsl_ok_iff` was added, so all four chains have their acceptance
characterized (`prunedRust_ok_iff`, `prunedWgsl_ok_iff`, `arrayPrunedRust_ok_iff`,
`arrayPrunedWgsl_ok_iff`). `Evidentc.Transform.Prune.irArray` repeats
`Evidentc.Transform.irArray` (`Evidentc/Transform/Repr.lean`) so as not to import that module
and its dependencies.

### Reproducing

From the repository root, with Lean from `lean-toolchain` (v4.36.0) on the path:

```bash
lake build Evidentc.Ir.Prune.Chain
# The axiom reports of the new modules: tests/library/Axioms.lean with its imports replaced.
{ echo "import Evidentc.Ir.Prune.Chain"; sed '/^import Evident/d' tests/library/Axioms.lean; } > /tmp/ax/Axioms.lean
lake env lean /tmp/ax/Axioms.lean > /tmp/ax/out.txt
python3 -I tests/library/axioms_shards.py run --output /tmp/ax/out.txt --shards /tmp/ax/shards \
  --aggregate /tmp/ax/agg.txt --update
# Every shard other than Evidentc.Ir.Prune*.txt must equal the committed one (cmp); then:
cp /tmp/ax/shards/Evidentc.Ir.Prune.txt /tmp/ax/shards/Evidentc.Ir.Prune.Chain.txt tests/library/axioms/
cat tests/library/axioms/Evidentc.Ir.Prune*.txt > /tmp/ax/mine.txt
python3 -I scripts/check-axioms.py check --count 100 /tmp/ax/mine.txt
python3 -I tests/library/boundary.py check .
```

Result at the second revision: 100 theorems in the two shards, all accepted (axioms within
`propext`, `Classical.choice`, `Quot.sound`); the other 14 shards that the command produced equal
the committed ones; `boundary.py check` passes.

The rustc check of `faint` used this hand-written source (not code emitted by the lowering),
compiled with `rustc --edition 2021 --crate-type lib -D warnings faint.rs` (rustc 1.97.0), which
exited with status 0 and no diagnostic:

```rust
pub fn faint(a: u32) -> u32 {
    let mut s = a;
    let mut y = a;
    for k in 0..4u32 {
        s = s.wrapping_add(k);
        y = y ^ s;
    }
    s
}
```

### Baseline

The reference for every equality is the IR's own semantics (`Ir.Program.eval`,
`Ir.ArrayProgram.eval`) of the program before the pass, and the existing lowering theorems
(`Ir.Program.toRust_eval`, `Ir.Program.toWgsl_eval`, and their array forms). For `lowLane`, the
old-body oracle is the unmodified `program64` (a copy of the model of `experiments/prefix-xor`):
`lowLane_rust_eval` and `lowLane_wgsl_eval` compare the emitted function with its second word.
No emitted code was executed, and no baseline outside Lean (rustc or a GPU) was compared.

### Resources

One Linux machine, 4 CPUs, 15 GiB of memory, about 2 GiB of free disk. `lake build
Evidentc.Ir.Prune.Chain` from a build of its imports: about 65 s for `Evidentc.Ir.Prune.Chain`
(mostly `decide` on `program64`) and a few seconds for `Evidentc.Ir.Prune`. The build of the
imports (`Evidentc.Transform.Program`, `Evidentc.Ir.IndexedRewrite`) took 1 min 22 s. The memory
bound of the library suite (`scripts/lean-mem.py`) was not applied, and peak memory was not
measured.

### Status of the claims

* **Proven** (theorems named above and in the module documentation): refinement on every
  program; exactness under the scope check; totality under the scope check; the four checked
  chains and their end-to-end equalities and acceptance; statement count never increases and
  decreases when the dead set is not empty; the witnesses (`lowLane_*`, `faint_*`,
  `program64_prune`); the controls (a) to (f), including the negative result (e).
* **Tested**: rustc 1.97.0 accepts the hand-written `faint` source above with `-D warnings`
  (one input, Linux).
* **Assumed**: the Rust and WGSL target semantics of `Evidentc/Target/` describe the targets
  (the existing trust boundary of the lowering theorems); the copy of `program64` equals the
  model of `experiments/prefix-xor` (copied by hand, not checked mechanically).
* **Unknown**: whether the emitted code for `lowLane` and `faint` compiles without warnings and
  runs faster; compiled cost; behaviour under a semantics with observable failure; the full
  library suite (`tests/library/check.sh`) at this revision.
* **Refuted**: exactness without the scope check (`unscoped_refined`); "pruning keeps
  `checked`" (`partial_not_checked`); removal of only the declaration (`declOnly_refuted`);
  removal of read declarations (`readDecl_refuted`, `shadowDecl_refuted`); the requirement to
  refuse removing possibly failing work (`trapping_rust_ok`).

## Third round: refusing to remove possibly failing work

### Pre-registration (written before the code of this round; not edited afterwards)

Appended; the sections above are unchanged. Starting point: negative result (e), the chain
removes a dead `a / 0` (`trapping`) and lowers a program that the ordinary checked lowering
refuses.

**What is known before writing the code.** `Expr.checked` (`Evidentc/Ir.lean`) is the rule on
expressions that the lowering theorems use: `Ir.Expr.toRust_eval` and `Ir.Expr.toWgsl_eval` give
a lowered checked expression the IR's value in the Rust and WGSL AST semantics, in which `/` and
`%` by zero and a shift by an expression of 32 or more have no value. Its operand rules are a
non-zero divisor (`Expr.nonZero`), a shift amount by an expression below 32 (`Expr.below32`),
literal shift and rotation amounts in range, a left operand that reads a variable, and the rule
on comparisons. A checked program has every statement expression checked (`stmtsChecked`).

**Hypothesis H4.** A pass `pruneSafe` that removes a variable only if every declaration and
every assignment of it, at every depth, has an expression that satisfies `Expr.checked` (the
side condition reuses `Expr.checked`; it does not restate its rules) satisfies:

* (i) the chain built on it refuses `trapping`, or `pruneSafe` keeps its dead variable;
* (ii) H1 to H3 hold for what it removes: equality of `eval` on scoped programs, refinement
  (`some w` kept) on every program, statement count never larger and strictly smaller when its
  dead set is not empty;
* (iii) it is an exact `Transform.Checked` pass and composes with the Rust and WGSL lowerings
  of `Program` and `ArrayProgram` as `prune` does, with end-to-end equalities and acceptance
  characterized;
* (iv) on checked programs it removes exactly what `prune` removes (expected: equality of the
  dead sets on every block whose statements are all checked, which is weaker than `checked`);
  if not, the precise relation is stated and proven;
* (v) on `lowLane` it still removes 7 of 13 statements.

**Justification of a removal.** Each removed expression is `Expr.checked`, so by
`Ir.Expr.toRust_eval`, `Ir.Expr.toWgsl_eval` and `Expr.eval_isSome` its lowered form has a value
in the Rust and WGSL AST semantics wherever its names are bound. This is to be proven as a
theorem on the removed expressions, not argued in prose. It is a statement about the target AST
semantics of `Evidentc/Target/` (the existing trust boundary), not about compiled code.

**Negative control (g), expected incompleteness.** A dead declaration whose expression cannot
fail for the inputs where it runs but that `Expr.checked` cannot show so (a division by a
variable, `a / b`): `pruneSafe` keeps it, `prune` removes it. Recorded as a known
incompleteness, not as a failure of H4.

**Refuting outcomes.** H4 is refuted in part if `trapping` is still accepted by the new chain, if
any of (ii) to (v) cannot be proven, or if the dead sets differ on a checked program.

**Kept as the record.** `prune`, its chains and the theorems of negative results (b), (e), (f)
are not changed.

**Out of scope of this round.** A removed loop whose body becomes empty carries no expression;
its count is not checked by the side condition (the count is a literal and nothing in the
loop runs). Failure semantics of #360 and the security observations of #558 are not modelled.

### Findings of the third round

Appended after the work; the pre-registration of this round is unchanged. Base `23142db`, Lean
`v4.36.0`. The new definitions are `Ir.Stmt.safeToRemove`, `Ir.safeToRemove` (the side
condition: every declaration and assignment of the name, at every depth, has an `Expr.checked`
expression), `Ir.deadNamesSafe` (`deadNames` with every name that is not `safeToRemove` counted
as observed), `Ir.Program.deadSafe`, `Ir.Program.pruneSafe` and the array forms. `prune` and
every earlier theorem are unchanged.

* **(i) Supported.** `trapping_safe_kept` (`trapping.deadSafe = []`, `trapping.pruneSafe =
  trapping`) and `trapping_safe_refused` (the Rust and WGSL chains on `pruneSafe` refuse
  `trapping`). The side condition is a theorem: `Ir.Program.deadSafe_safe`,
  `Ir.ArrayProgram.deadSafe_safe`; and each expression that satisfies it has, wherever its names
  are bound, the IR's value in the Rust and WGSL AST semantics (`Ir.Expr.checked_targets_isSome`,
  from `Ir.Expr.toRust_eval`, `Ir.Expr.toWgsl_eval` and `Ir.Expr.eval_isSome`). This is a
  statement about the target AST semantics, not about compiled code.
* **(ii) Supported.** `Ir.Program.pruneSafe_eval`, `Ir.ArrayProgram.pruneSafe_eval` (equality
  under the scope check), `Ir.Program.pruneSafe_eval_of_some`,
  `Ir.ArrayProgram.pruneSafe_eval_of_some` (refinement), `Ir.Program.size_pruneSafe`,
  `Ir.Program.size_pruneSafe_lt` and the array forms. Each is a corollary of the existing
  `pruneWith` and size lemmas through `Ir.Program.deadSafe_ok`, `Ir.ArrayProgram.deadSafe_ok`
  (from `Ir.deadNamesSafe_ok`, which reuses `deadNames_ok`).
* **(iii) Supported.** `pruneSafeChecked`, `arrayPruneSafeChecked` (exact), the chains
  `safeRust`, `safeWgsl`, `arraySafeRust`, `arraySafeWgsl` by `Checked.comp`, their `_exact`,
  `_eval` and `_ok_iff` theorems (acceptance: scoped and `pruneSafe` checked).
* **(iv) Supported in the expected form.** `Ir.deadNamesSafe_of_checked`,
  `Ir.Program.pruneSafe_of_checked`, `Ir.ArrayProgram.pruneSafe_of_checked`: when every
  statement of the body is checked (`stmtsChecked`, a part of `checked`), the dead sets and the
  pruned programs are equal. So on checked programs the new pass inherits control (f): it is the
  same program as `prune` there. `faint_safe` is an instance.
* **(v) Supported.** `lowLane_safe` (`stmtsChecked lowLane.body`, `lowLane.pruneSafe =
  lowLane.prune`, 6 statements left of 13), `lowLane_safe_rust_ok`, `lowLane_safe_wgsl_ok`,
  `lowLane_safe_rust_eval`, `lowLane_safe_wgsl_eval`.
* **(g) Known incompleteness, proven.** `oddDivisor`: a dead `a / (b | 1)`. The divisor is never
  zero (`oddDivisor_nonZero`), but `Expr.nonZero` admits only literals and guarded `select`s, so
  `pruneSafe` keeps the division while `prune` removes it (`oddDivisor_kept`). The original is
  therefore refused by the new chains (it is not checked), where removing the division would be
  justified.

The justification is weaker than pre-registered. The pre-registration promised a theorem about
the removed expressions themselves. `Expr.checked_targets_isSome` is a general lemma: any
expression that is checked and `within vars` has a value in the Rust and WGSL semantics in every
environment that binds `vars`. The step from a removed statement to that lemma is made by
`deadSafe_safe` and by prose, not by a theorem. Two gaps remain unproven: (a) that each removed
expression is `within` the names bound where it runs (which should follow from `Scoped`), and
(b) for an expression inside a loop, that the counter's name is bound there.

Not covered by the side condition: a loop whose body becomes empty is removed without a check of
its count (as pre-registered). The consequence was observed and not proven:
`.loop "i" (2^32) [.decl "y" (.lit 0)]` is not checked (its count cannot be printed), but its
`deadSafe` is `["y"]`, the pruned program is checked, and by `safeRust_ok_iff` the new chain
accepts it. This is an acceptance of the same shape as (e), caused by a count that cannot be
printed rather than by a possible failure. A loop whose body declares the counter's name is kept
(`deadSafe = []`); `Expr.checked` includes rules that are not about failure (a left
operand that reads a variable, the comparison rule), so some removals are refused for reasons of
the printed text, not of failure; that is a second source of incompleteness, not proven by a
separate witness.

Verification at this round: `lake build Evidentc.Ir.Prune.Chain` (about 70 s for the module,
mostly `decide`); the axiom shards regenerated by the command of "Reproducing" above: 143
theorems in the two Prune shards (76 and 67), `scripts/check-axioms.py check --count 143`
accepts all (`propext`, `Classical.choice`, `Quot.sound` or fewer); the other 14 shards that the
command produced equal the committed ones; `tests/library/boundary.py check .` passes. Not run:
the full library suite (`tests/library/check.sh`), rustc or a GPU on emitted code.

## Fourth round: the removed expressions in the execution, and empty loops

### Pre-registration (written before the code of this round; not edited afterwards)

Appended; the sections above are unchanged. Starting points: the paragraphs "The justification is
weaker than pre-registered" (gaps (a) and (b)) and "Not covered by the side condition" (a loop
whose body becomes empty is removed without a check of its count) of the third round.

**What is known before writing the code.** `Stmt.exec` runs a loop `.loop i c body` as
`forRange (loopIter i body) c`; the `k`-th iteration runs `body` from `(i, false, k) :: a`, where
`a` is the environment after the first `k` iterations. `Ir.Stmt.exec_total` and
`Ir.execStmts_total` (second round) already show, under `inScope` and `Bound`, that each statement
runs and that `Bound` is kept; their loop case binds the counter. `Stmt.checked` contains the
count rule `decide (n < 2 ^ 32)` of a loop together with two rules on its body. `pruneStmts D`
removes every loop whose body becomes empty, also when `D = []`.

**H5 (gaps (a) and (b)).** A relation `Runs E ss F t` ("while running the block `ss` from `E`,
the statement `t` starts in the environment `F`"), defined by the execution itself (`Stmt.exec`
for the statements before `t`; for a statement inside a loop, the environment after `k`
completed iterations, `k` below the count, with the counter bound to `k`), and a theorem: for a
scoped program, distinct parameters and arguments of the right length, if `Runs (paramEnv params
args) body F t` and `t` is `decl m e` or `assign m e` with `m ∈ deadSafe`, then `e` has a value
`w` in the IR at `F`, and its Rust and WGSL lowerings have the value `w` at `F`
(`Expr.checked_targets_isSome` at `F`). Both `Program` and `ArrayProgram`. The theorem is about
the environments that the execution reaches, not about every environment.

**H6 (empty loops).** A variant `pruneSafe'` (keeping `pruneSafe` and its theorems unchanged as
the record) that removes nothing from a body containing, at any depth, a loop whose count the
count rule of `Stmt.checked` rejects (the rule is reused by evaluating `Stmt.checked` on the loop
with an empty body, not restated), and otherwise is `pruneSafe`. Expected:

* (i) `.loop "i" (2^32) [.decl "y" (.lit 0)]` (in a program returning a parameter): the
  third-round chain accepts it (proven, turning the third round's observation into a theorem),
  `pruneSafe'` keeps it unchanged, and the chains on `pruneSafe'` refuse it;
* (ii) H1 to H3 for `pruneSafe'`: equality under the scope check, refinement, statement count
  never larger, and strictly smaller when the counts pass and `deadSafe` is not empty;
* (iii) exact checked passes and the four chains on `pruneSafe'`, with `_eval` and `_ok_iff`;
* (iv) on `lowLane` (no loops) `pruneSafe'` is `pruneSafe`: 7 of 13 statements removed, both
  array chains accept it, with the end-to-end equalities to the second word of `program64`.

**Expected incompleteness.** `pruneSafe'` is coarse: one loop with a rejected count anywhere
stops every removal, also of variables outside that loop. Since such a loop, kept, makes the
pruned program unchecked, the chains on `pruneSafe'` lose no program that they could accept
without the gap; the IR pass alone does lose removals. Recorded, not counted as a failure.

**Refuting outcomes.** H5 is refuted in part if only a weaker statement (for example one over all
environments, or without the loop case) can be proven; H6 if the example is still accepted, or
any of (ii) to (iv) cannot be proven.

**Out of scope of this round.** Other rules of `Stmt.checked` and `Program.checked` that a
removed loop or declaration escapes (the counter's name being a valid, distinct name; a body that
declares the counter) are not about the count; they are noted if observed, not closed. Failure
semantics of #360 and the security observations of #558 are not modelled.

### Findings of the fourth round

Appended after the work; the pre-registration of this round is unchanged. Base `5e5b14b`, Lean
`v4.36.0`. `prune`, `pruneSafe`, their chains and every earlier theorem are unchanged.

**H5: supported in the pre-registered form.**

* Fact (proven). `Ir.Runs` is an inductive relation whose three rules follow `Stmt.exec`: `here`
  (the first statement starts in the current environment), `next` (after `s.exec E = some E'`),
  `inLoop` (iteration `k < c`, after `forRange (loopIter i body) k E = some a`, from
  `(i, false, k) :: a`). `Ir.Runs.inScope`: under `inScope` and `Bound`, every statement that
  `Runs` reaches is `Stmt.inScope` for names bound where it starts; the loop case uses
  `Ir.forRange_inv` and `Ir.loopIter_bound` (an iteration keeps the names bound before it). The
  binding of a loop counter is part of the environment that `inLoop` gives.
* Fact (proven, completeness of `Runs` level by level). `Ir.Runs.append`: if a prefix `pre` runs
  from `E` to `E'` (`execStmts E pre = some E'`) and `Runs E' rest F t`, then
  `Runs E (pre ++ rest) F t`. `Ir.Runs.of_execStmts`: `execStmts E pre = some F` gives
  `Runs E (pre ++ t :: post) F t`. `Ir.Runs.of_loop`: `k < c`,
  `forRange (loopIter i (pre ++ t :: post)) k E = some a` and
  `execStmts ((i, false, k) :: a) pre = some F` give
  `Runs E (.loop i c (pre ++ t :: post) :: ss) F t`. A start point at any depth is reached by
  composing these with the rule `inLoop` (one application per enclosing loop, `Runs.append` for
  the statements before each loop). So gaps (a) and (b) are closed for every start point so
  described. Not proven: one theorem over every depth at once (for example over a path of loop
  indices and prefixes); the composition is by these lemmas, not by a single statement.
* Fact (proven). `Ir.Runs.removed_targets_isSome` (blocks), `Ir.Program.deadSafe_runs_isSome`,
  `Ir.ArrayProgram.deadSafe_runs_isSome`: for a scoped program and arguments of the right length,
  if `Runs (paramEnv params args) body F t` and `t` is `decl n e` or `assign n e` with
  `n ∈ deadSafe`, then `e.eval F = some w`, `Rust.Expr.eval F e.toRust = some w` and
  `Wgsl.Expr.eval F e.toWgsl = some w` for one `w`. The hypothesis on parameters is only their
  number; distinct parameters are not needed.
* Fact (proven, non-vacuity of `Runs` inside a loop). `counterRead` (a dead `y = k` in a loop
  over `k`): `counterRead_dead`, `counterRead_runs` (the declaration starts in the third
  iteration, with `k` bound to `2`), `counterRead_removed_isSome`.
* Judgement. `Runs` is a definition written for this round, not a part of the existing
  semantics. Its soundness (that it reaches only places where the execution starts a statement)
  is checked by reading its three rules against `Stmt.exec`, `execStmts` and `loopIter`, not
  proven. Its completeness is proven at the top level and one loop level at a time, as above.

**H6: supported for the count rule only; the name rules give negative result (i).**

* Fact (proven, negative result (h), the third round's observation turned into theorems).
  `emptyLoop` (`.loop "i" (2^32) [.decl "y" (.lit 0)]`, result the parameter): scoped, not
  checked, `deadSafe = ["y"]`, `pruneSafe` leaves an empty body which is checked
  (`emptyLoop_gap`), and both third-round chains accept it (`emptyLoop_safe_accepted`).
* Fact (proven). `Ir.countsChecked` reuses the count rule through `Stmt.checked` of the loop with
  an empty body; `Ir.Stmt.checked_loop_nil` states that this is `decide (c < 2 ^ 32)`, and
  `Ir.countsChecked_of_checked` that a block of checked statements passes it.
  `Ir.Program.pruneSafe'` (and the array form) is `pruneSafe` when `countsChecked` holds and the
  program itself otherwise (`pruneSafe'_of_counts`, `pruneSafe'_of_not_counts`, the latter also
  giving that the result is not checked).
* Fact (proven). (i) `emptyLoop_kept`, `emptyLoop_refused`; in general `safe'_refuses_counts`,
  `arraySafe'_refuses_counts`: the chains on `pruneSafe'` refuse every program with a rejected
  count. (ii) `Ir.Program.pruneSafe'_eval`, `pruneSafe'_eval_of_some`, `size_pruneSafe'`,
  `size_pruneSafe'_lt` (under `countsChecked` and `deadSafe ≠ []`) and the array forms. (iii)
  `pruneSafeChecked'`, `arrayPruneSafeChecked'` (exact), `safeRust'`, `safeWgsl'`,
  `arraySafeRust'`, `arraySafeWgsl'` with `_exact`, `_eval`, `_ok_iff`. (iv) `lowLane_safe'`
  (`pruneSafe' = prune`, 6 statements left of 13), `lowLane_safe'_rust_ok`,
  `lowLane_safe'_wgsl_ok`, `lowLane_safe'_rust_eval`, `lowLane_safe'_wgsl_eval`; also
  `trapping_safe'_kept`. The pre-registration states (iv) as `pruneSafe' = pruneSafe`;
  `lowLane_safe'` states `pruneSafe' = prune`, and its proof goes through
  `ArrayProgram.pruneSafe'_of_counts` (`= pruneSafe`) and `lowLane_safe.2.1`
  (`pruneSafe = prune`), so both equalities hold. Since the item-1 theorem is about `deadSafe`, and `pruneSafe'` removes
  either what `pruneSafe` removes or nothing, it covers `pruneSafe'` too (by the definition; not
  restated as a separate theorem).
* Judgement (pre-registered incompleteness). `pruneSafe'` removes nothing from a body with one
  rejected count anywhere. For the chains this loses nothing: such a loop, kept, leaves the
  pruned program unchecked. For the IR pass alone it does lose removals.
* Fact (proven, negative result (i), of the same shape as (e) and (h): a chain accepts programs
  whose originals are not checked). `counterParam` (a counter named like the parameter `"a"`),
  `counterKeyword` (a counter `"fn"`, not a valid name) and `counterTwice` (two loops with the
  same counter `"i"`), each with loops of count 3 around dead declarations: scoped, not checked,
  `countsChecked`, and `pruneSafe'` leaves an empty, checked body (`nameEscapes`, by `decide`);
  the Rust and WGSL chains on `pruneSafe'` accept all three (`nameEscapes_accepted`). They escape
  rules of `Program.checked` on declared names, not the count rule; none is about a failure of
  the targets. They were declared out of scope of this round, and are not closed.

**Open.**

* A proof of the soundness of `Runs` against `execStmts`, and a single completeness theorem over
  every depth (see H5).
* Negative result (i): the name rules of `Program.checked` that a removed loop escapes; the same
  reuse would apply (for example refusing when a removed loop's counter fails those rules), not
  attempted.
* `Expr.checked` rules that are not about failure still refuse some removals (third round); the
  incompleteness (g) (`oddDivisor_kept`) remains.
* As before: compiled code, rustc or a GPU on emitted code, the failure semantics of #360, the
  security observations of #558.

Verification at this round: `lake build Evidentc.Ir.Prune.Chain` (about 96 s for the module
at the final revision of this round);
the axiom shards regenerated by the command of "Reproducing" (with a scratch directory in place
of `/tmp/ax`): 199 theorems in the two Prune shards (101 and 98), `scripts/check-axioms.py check
--count 199` accepts all (`propext`, `Classical.choice`, `Quot.sound` or fewer; no `sorry`, no
native evaluation); the other 14 shards that the command produced equal the committed ones;
`tests/library/boundary.py check .` passes. Not run: the full library suite
(`tests/library/check.sh`), rustc or a GPU on emitted code.

## Fifth round: checking the original first

### Pre-registration (written before the code of this round; not edited afterwards)

Appended; the sections above are unchanged. Starting point: negative results (e), (h) and (i).
Each time, a chain accepted a program whose original `Program.checked` rejects, because the
removal took away the part that the check rejected. Each fix (`pruneSafe`, `pruneSafe'`) closed
one rule and the next escape came from another rule of `Program.checked`.

**What is known before writing the code.** `Program.checked` contains `stmtsChecked` of the body
(`Program.checked_parts`), so on a checked original `Program.pruneSafe_of_checked` gives
`pruneSafe = prune` and `deadSafe = dead`, and `countsChecked_of_checked` gives
`pruneSafe' = pruneSafe`. `Program.prune_eval_of_checked` gives exactness on checked programs.
The ordinary lowerings are `(rustLower name).toChecked Ir.Program.uncheckedMessage` and the WGSL
form, which refuse with `Ir.Program.uncheckedMessage` a program that is not checked.
`partial_not_checked` (control (f)): a checked original whose `prune` is not checked.

**Hypothesis H7.** A checked pass that refuses with `Ir.Program.uncheckedMessage` every program
whose original is not checked (the test is `Program.checked` itself, not a restatement of its
rules), and otherwise removes dead variables with the plain `prune` of the first round, composed
by `Checked.comp` with the existing Rust and WGSL lowerings of `Program`, satisfies:

* (a) it refuses every program whose original is not checked; in particular `trapping`,
  `emptyLoop`, `counterParam`, `counterKeyword` and `counterTwice` (each proven, Rust and WGSL);
* (b) it is exact, its end-to-end Rust and WGSL `eval` equals the original IR `eval`, and on a
  checked original whose pruned form is checked its result equals that of the third-round and
  fourth-round chains (`safeRust`, `safeWgsl`, `safeRust'`, `safeWgsl'`), through the existing
  `*_of_checked` lemmas;
* (c) decision for control (f): when the pruned form of a checked original is not checked, the
  pass keeps the original (no removal) instead of refusing. Expected and to be proven: the chains
  accept exactly the checked programs (the same acceptance as the ordinary lowering, read from its definition, not proven as a
  theorem), and on
  `partialProgram` the output is the lowering of the original, so the removal of `y` is lost
  (the cost, stated as a statement count); the earlier chains refuse that program;
* (d) the new code is compared, in lines, with the code that `pruneSafe` and `pruneSafe'` needed
  (in `Evidentc.Ir.Prune` and in the chain module), as a judgement on which design to recommend.

**Justification of a removal.** On a checked original, `dead = deadSafe`, so the fourth-round
theorem `Program.deadSafe_runs_isSome` covers what this chain removes; this is to be stated as a
theorem, not argued.

**Refuting outcomes.** H7 is refuted in part if any of the five programs is accepted, if the
acceptance is not exactly the checked programs, or if (b) cannot be proven.

**Out of scope of this round.** `ArrayProgram` chains (the same construction would apply; not
written in this round unless cheap); the incompleteness (g) (`oddDivisor` is not checked, so it
stays refused); compiled code, failure semantics and security observations.

### Findings of the fifth round

Appended after the work; the pre-registration of this round is unchanged. Base `17c5519`, Lean
`v4.36.0`. Only `Evidentc/Ir/Prune/Chain.lean` (a new section at its end and a paragraph of its
module documentation) and its axiom shard changed; `Evidentc.Ir.Prune` and every earlier theorem
are unchanged. Only `Program` is covered; the array form was not written.

* Fact (proven). `checkedPrune` (`Checked irU32 irU32`): refuses with
  `Ir.Program.uncheckedMessage` an original that `Program.checked` rejects; otherwise returns
  `prune` when it is checked and the original when it is not. Exact (`checkedPrune_exact`, from
  `Program.prune_eval_of_checked`). The chains `firstRust`, `firstWgsl` are `checkedPrune` composed
  by `Checked.comp` with `(rustLower name).toChecked Ir.Program.uncheckedMessage` and the WGSL form.
  `first_run`: on a checked original they are that lowering applied to `prune` or to the original.
* **(a) Supported.** `first_ok_iff`: each chain accepts a program if and only if it is checked.
  `first_refuses`: `trapping`, `emptyLoop`, `counterParam`, `counterKeyword`, `counterTwice` are
  not checked (by `decide`), and both chains refuse each. Unlike the third and fourth rounds, this
  does not depend on which rule of `Program.checked` a removal escapes.
* **(b) Supported.** `firstRust_eval`, `firstWgsl_eval` (`Checked.Exact.eval_eq`): what the chains
  emit returns, on every list of arguments, what the original IR program returns. `first_eq_safe`:
  on a checked original whose `prune` is checked, both chains give the same result as `safeRust`,
  `safeRust'`, `safeWgsl`, `safeWgsl'` (through `Program.pruneSafe_of_checked`,
  `countsChecked_of_checked`, `Program.pruneSafe'_of_counts`). `dead_runs_isSome_of_checked`: on a
  checked original `dead = deadSafe`, so every removed expression has, where the execution starts
  it, the same value in the IR, Rust and WGSL (the fourth-round `Program.deadSafe_runs_isSome`).
* **(c) Decision: keep the original.** `partial_first`: the Rust chain lowers `partialProgram`
  unchanged and accepts it, while `safeRust` refuses it (proven for `safeRust` only; the
  pre-registration said "the earlier chains", and the refusals by `safeWgsl`, `safeRust'` and
  `safeWgsl'`, and the WGSL side of `partial_first` and `faint_first`, are not proven). The cost is the lost removal of `y`: 5
  statements (loop bodies included) are kept where `prune` leaves 2. With this decision the
  acceptance is that of `(rustLower name).toChecked` (`first_ok_iff`); refusing instead would have
  lost a whole program that the ordinary lowering accepts. The comparison is with
  `(rustLower name).toChecked`, not with `rustChecked` (which runs `rewrite` first); the relation to
  `rustChecked` was not proven.
* Fact (proven, non-vacuity). `faint_first`: `faint` is accepted and the chain lowers `faint.prune`
  (the faint `y` is removed).
* **(d) Size.** The new pass, the two chains and the general theorems (`checkedPrune` to
  `first_ok_iff`) take 57 lines; the comparisons, the justification corollary and the witnesses 64
  more (121 lines in total, `Program` only, no new definition in `Evidentc.Ir.Prune`). For
  comparison, `pruneSafe` took 163 lines in `Evidentc.Ir.Prune` and 103 in the chain module
  (passes and chains) plus 65 of witnesses; `pruneSafe'` 131 and 126 plus 106 of witnesses. Those
  include the array forms, which would add to the 57 lines here a second pass and two chains of the
  same shape (not written, not counted).

**Cost found (judgement, not a theorem beyond what is cited).** A checked original has no
declaration that nothing later reads (`valuesRead`, first round), so on what this chain accepts,
`prune` can remove only faint variables (read only by their own updates), such as `y` of `faint`.
The lane specialization of the first round is lost: `lowLane` is not checked
(`lowLane_not_checked`) because its upper lane is unread, so the array form of this chain would
refuse it; this was not proven as a chain theorem, since the array form was not written. The
checked-first chain closes negative results (e), (h), (i) and any further escape of the same shape,
in fewer lines than `pruneSafe'`, but it keeps almost none of the optimisation that motivated the
pass.

**Judgement on the design.** For soundness against the ordinary lowering, checking the original
first is the smaller and complete design: it does not need `safeToRemove` or `countsChecked`, and
it removes the cause of (e), (h), (i) rather than one rule at a time. For the specialization use,
it is too strict, because the program that is checked is the one whose observations were already
chosen. Not tried: checking the program before the observations are chosen (for `lowLane`, the
checked `program64`), then choosing the results, then pruning; whether such a chain keeps the
refusals of (a) is open.

Verification at this round: `lake build Evidentc.Ir.Prune.Chain` (about 110 s for the module);
the axiom shards regenerated by the command of "Reproducing" (with a scratch directory in place of
`/tmp/ax`): 209 theorems in the two Prune shards (101 and 108, the first unchanged),
`scripts/check-axioms.py check --count 209` accepts all (`propext`, `Classical.choice`,
`Quot.sound` or fewer; no `sorry`, no native evaluation); the other 14 shards that the command
produced equal the committed ones; `tests/library/boundary.py check .` passes. Not run: the full
library suite (`tests/library/check.sh`), rustc or a GPU on emitted code.

## Sixth round: checking the wide program, then narrowing the observation

### Pre-registration (written before the code of this round; not edited afterwards)

Appended; the sections above are unchanged. Starting point: the judgement of the fifth round.
Checking the original first refuses every escape found so far, but removes almost nothing, since
`valuesRead` forbids unread declarations in a checked program; `lowLane` is not checked because
its observation was already narrowed. The untried option is to check the program before its
observation is narrowed.

**What is known before writing the code.** `lowLane` is `{ program64 with results := [.var
"m_lo"] }`, so it is `program64` with only its second result kept. `ArrayProgram.checked`
contains rules on the body and parameters only (`stmtsChecked`, which holds the expression
rules and the loop count and counter rules; distinct declared names; declared names not
parameters; valid names) and rules that read the results (`results.all checked`, a non-empty
result list, `valuesRead`, the scope check). Narrowing changes only the results. The five
escapes (`trapping`, `emptyLoop`, `counterParam`, `counterKeyword`, `counterTwice`) are
`Program`s; each fails a rule of the first kind, as far as read from their definitions (not yet
proven per rule).

**Hypothesis H8.** Define, in the chain module only, `narrow keep p` (an `ArrayProgram` with the
results at the positions `keep`, in that order, dropping positions out of range) and the
narrowed observation `narrowWords keep ws` (the words at the same positions). The chain
`narrowPrune keep` refuses with `Ir.ArrayProgram.uncheckedMessage` a wide program that
`ArrayProgram.checked` rejects, and otherwise returns `(narrow keep p).prune` (plain `prune`);
composed by `Checked.comp` with the existing `arrayRust`, `arrayWgsl` (which refuse an unchecked
result). Its output relation is not equality but "the target value is the narrowed observation
of the source value".

* (a) soundness: the chains accept exactly the wide programs that are checked and whose
  narrowed, pruned form is checked; what they emit returns, on every list of arguments,
  `(p.eval args).map (narrowWords keep)` for the wide original `p`. Expected to need: the
  narrowed program of a scoped program is scoped (results are a sub-list), and on a scoped
  program the narrowed program's `eval` is the narrowed observation (equality, not refinement:
  a wide result without a value is excluded by the scope check).
* (b) usefulness: `narrow [1] program64 = lowLane`; the chains on `program64` with `keep = [1]`
  give what `arrayPrunedRust`, `arrayPrunedWgsl` give on `lowLane`, accept it, and leave 6 of 13
  statements.
* (c) escapes: for each of the five, every wide `ArrayProgram` with the same parameters and body
  and any results is not checked, so the chains refuse it for every `keep`. Strongest attempted
  counterexample: a wide `trapping` whose dead `a / 0` is read only by a result that narrowing
  drops (`results := [a, y]`, `keep = [0]`); and a wide program whose failing expression is
  itself a dropped result. Expected: both refused by the new chains, while the first-round
  array chain on the narrowed program accepts them (so narrowing applied before the check would
  re-open the escape). Also: a justification theorem, that on an accepted wide program every
  removed expression has, where the execution starts it, the same value in the IR, Rust and
  WGSL (the fourth-round `ArrayProgram.deadSafe_runs_isSome`).
* (d) not covered, stated after the work.

**Refuting outcomes.** H8 is refuted in part if (a) holds only as a refinement, if the chains do
not accept `program64` with `keep = [1]` or remove fewer statements, or if any wide form of the
five escapes, or a counterexample of the kind above, is accepted.

**Out of scope of this round.** `Program` (one result; narrowing is the identity or empty);
narrowing that rewrites results (for example `m_hi >> 31` to a new expression) instead of
selecting them; the fallback to the unpruned narrowed program when the pruned one is not checked
(the narrowed program is then usually not checked either); compiled code, failure semantics and
security observations (as in the earlier rounds).

### Findings of the sixth round

Appended after the work; the pre-registration of this round is unchanged. Base `c595504`, Lean
`v4.36.0`. Only `Evidentc/Ir/Prune/Chain.lean` (a new section at its end and a paragraph of its
module documentation) and its axiom shard changed; `Evidentc.Ir.Prune` and every earlier theorem
are unchanged. Only `ArrayProgram` is covered.

* Fact (definitions). `narrowWords keep ws` is `keep.filterMap (ws[·]?)`; `narrow keep p` is `p`
  with results `keep.filterMap (p.results[·]?)`. `narrowPrune keep` (`Checked irArray irArray`)
  refuses with `Ir.ArrayProgram.uncheckedMessage` a wide program that `ArrayProgram.checked`
  rejects and otherwise returns `(narrow keep p).prune`; its output relation is
  `b = a.map (narrowWords keep)`. `narrowRust keep name`, `narrowWgsl keep name` are
  `narrowPrune keep` composed by `Checked.comp` with the existing `arrayRust`, `arrayWgsl`.
* **(a) Supported, as an equality.** "Narrowed observation" means: for the wide original `p` and
  the arguments `args`, `(p.eval args).map (narrowWords keep)`; `none` stays `none`, and a list of
  words is replaced by its words at the positions `keep` (out-of-range positions dropped).
  `narrow_eval`: on a scoped `p`, `(narrow keep p).eval args` is exactly that (for arguments of
  the wrong shape both are `none`; otherwise `ArrayProgram.eval_isSome_of_scoped` excludes a wide
  result without a value, and `mapM_filterMap` selects the words). `narrow_scoped` (through
  `inScope_after`, monotonicity of the scope check in its final predicate, and `mem_narrow`) lets
  `ArrayProgram.prune_eval` apply to the narrowed program. `narrowRust_eval`,
  `narrowWgsl_eval`: what the chains emit returns, on every list of arguments, the narrowed
  observation of the wide original's IR value. `narrow_ok_iff`: each chain accepts a program if
  and only if it is checked and its narrowed, pruned form is checked; in particular it accepts
  only checked wide originals.
* **(b) Supported.** `program64_narrow`: `narrow [1] program64 = lowLane` (by `rfl`; `decide`
  reached the maximum recursion depth). `program64_narrowed`: on `program64` with `keep = [1]`
  the two chains give the same result as `arrayPrunedRust`, `arrayPrunedWgsl` on `lowLane`, both
  accept, and 6 of 13 statements are left (the seven declarations of the upper lane removed,
  reusing `lowLane_rust_ok`, `lowLane_wgsl_ok`, `lowLane_size`). Unlike the fifth round, the
  specialization is kept, and unlike the first round, the program that is checked is the
  unspecialised one.
* **(c) Supported for the five escapes and for the two attempted counterexamples.**
  `escapes_wide_unchecked`: for every result list `rs`, the `ArrayProgram` with the parameters
  and body of `trapping`, `emptyLoop`, `counterParam`, `counterKeyword` or `counterTwice` and
  results `rs` is not checked. The rules that fail are on the body or the parameters only:
  `stmtsChecked` for `trapping` and `emptyLoop`; declared names that are parameters for
  `counterParam`; valid names for `counterKeyword`; distinct declared names for `counterTwice`
  (the pre-registration predicted only that each fails some rule of the first kind, which
  includes the naming rules; which rule fails was established by `decide`, as h1 to h5 in
  `escapes_wide_unchecked`; that `stmtsChecked` holds for the three name escapes is not proven).
  `escapes_wide_refused`: so both
  chains refuse each of them for every `keep` and every `rs`. `narrow_attempts` (the strongest
  attempts constructed): `trappingWide` (`trapping`'s body, results `[a, y]`, so the dead
  `a / 0` is read only by the result that `keep = [0]` drops) and `resultTrap` (the failing
  `a / 0` is itself the dropped result). Narrowing before any check re-opens the escape: the
  first-round `arrayPrunedRust` accepts `narrow [0] trappingWide` (removing `y`), and the
  ordinary `arrayRust` accepts `narrow [0] resultTrap`. This is narrower than pre-registered
  ("the first-round array chain accepts them"): `resultTrap` is shown accepted by the plain
  `arrayRust`, not the first-round chain, and only the Rust side of the earlier paths is proven.
  The chains of this round refuse both
  wide programs for every `keep`, because neither is checked. `narrow_runs_isSome`: on a checked
  wide program, every expression that the chains remove has, at every place where the execution
  starts it (`Runs`), one value in the IR, Rust and WGSL (via `ArrayProgram.deadSafe_runs_isSome`
  on the narrowed program, whose `deadSafe` equals `dead` because its body is the checked wide
  body).
* Judgement. The mechanism is the fifth round's, moved earlier: the check is `ArrayProgram.checked`
  itself on the wide program, not a list of rules, and narrowing changes only the results, so a
  removed statement was always part of a checked body. The re-opening shown by `narrow_attempts`
  happens only when narrowing is done before the check.
* Size. The definitions, the pass, the two chains and the general theorems take 139 lines; (b)
  22 lines; (c) 58 lines.

**(d) Not covered.**

* A program that exists only in narrowed form (no checked wide program is given) is refused;
  the chains need the wide program and `keep` as inputs. Whether a given narrowed program
  arises from a checked wide one is not decided by them.
* When `(narrow keep p).prune` is not checked (for example a `partialProgram`-like wide body),
  the chains refuse; there is no fallback. Not tried, and not counted in (b).
* Narrowing that rewrites results instead of selecting them, `Program` (one result), and an
  `ArrayProgram` analogue of `first_ok_iff`'s relation to the ordinary lowering.
* `narrowWords [1]` and the form `[ws[1]!]` of `lowLane_eval` are not related by a theorem (they
  agree when the list has at least two words, which `program64` has; not proven here).
* As before: the soundness of `Runs` against `execStmts` (read, not proven), compiled code, rustc
  or a GPU on emitted code, failure semantics and security observations. The dropped results
  are not emitted, so the theorems say nothing about their evaluation in the targets.

Verification at this round: `lake build Evidentc.Ir.Prune.Chain` (about 100 s for the module; no
warning in the Prune modules); the axiom shards regenerated by the command of "Reproducing" (with
a scratch directory in place of `/tmp/ax`): 224 theorems in the two Prune shards (101 and 123, the
first unchanged), `scripts/check-axioms.py check --count 224` accepts all (`propext`,
`Classical.choice`, `Quot.sound` or fewer; no `sorry`, no native evaluation); the other 14 shards
that the command produced equal the committed ones; `tests/library/boundary.py check .` passes.
Not run: the full library suite (`tests/library/check.sh`), rustc or a GPU on emitted code.
