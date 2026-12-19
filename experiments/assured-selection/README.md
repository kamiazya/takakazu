# Assured selection: the path from a request to code on the integrated assurance model

The question, the decisions taken as given (D1 to D5), the hypotheses G1 to G8 and P1 to P4,
the scenarios S1 to S8 and the controls C1 to C7 were written before the code, in
[PREREGISTRATION.md](PREREGISTRATION.md). Amendment 1 fixes the inputs and the expected
outcome of every scenario of the first phase, and Amendment 2 those of the second phase; each
was committed on its own before the phase it describes was evaluated. This file reports what
was built and what was observed.

## What is here

The path is a function of the shared library, not of this directory:

- `Evidentc/Realization/AssuranceAdapter.lean`: the adapter. It puts the path's question in the
  types of `Evident.Verification.Assurance` and returns the model's answer
  (`checkAllowing`, `checkAllowingComplete`, `Requirement.refusals`). It defines no rule that
  decides support, cover of a range, allowed assumptions or an applicable refutation. It has
  two rules of its own: an inventory that is required and absent refuses, and the further
  requirements of a profile are passed with nothing allowed;
- `Evidentc/Realization/Assured.lean`: `run request candidates`, the record and its text, and
  the theorems about `run` for every request and every list of candidates;
- `Evidentc/Realization/AssuredScenarios.lean`: the scenarios and the controls, each with its
  printed Rust and the text of its record pinned (`#guard_msgs`, `#guard`), and the controls
  that must not elaborate, with their errors pinned.

The assurance model (`std/Evident/Verification/Assurance.lean`, `Evidentc/Claim.lean`) and the
path of the previous experiment (`Evidentc/Realization/Pipeline.lean`, `Scenarios.lean`) are not
changed.

This directory holds the runs:

- `Emit.lean` writes the code and the record of every scenario;
- `main.rs` is the driver put after a printed function: it prints `x scale(x)` and nothing else;
- `oracle.py` computes the model `7 * x // 10` itself and compares; it does not read the Lean
  development;
- `check.sh` runs all of it.

`lean-toolchain` is a copy of the repository's. This experiment has no Lake package and no
`Axioms.lean` of its own: its Lean code is three modules of evidentc, whose theorems are listed
in the axiom inventory of the library (`tests/library/axioms/Evidentc.Realization.Assured.txt`
and its two neighbours).

## Reproduce

```sh
bash tests/library/check.sh                      # the library: build, boundary, axioms
bash experiments/assured-selection/check.sh      # scenarios, Rust, oracle, teeth
```

Recorded run: Lean 4.36.0, rustc 1.97.1 (8bab26f4f 2026-07-14), Python 3, on Linux x86-64.
`check.sh` calls `rustc`; the recorded run selected the toolchain with
`RUSTUP_TOOLCHAIN=1.97.1`.

## What a request and a candidate state, and what is computed

| | stated | computed, or owned by the compiler |
|---|---|---|
| request | the inputs of the use (a predicate), the guarantee, the level of evidence, the range asked of the evidence as data with a proof that the inputs are inside it, the allowed assumption names, the claims and an optional inventory, the objectives, the tie rule | the interface and the calling convention, from the name of a supported pair (`Calling`); the admissible site, from the generator |
| environment | a code generator (`Backend.Adapter`: any value of that type, so not only one of the compiler's; see the review below) and the target assumptions granted | whether a program is legal for it (`Backend.legalize`) |
| candidate | the realization with its proof, its lowering with the proof that it computes the realization, its fit with a proof either way, run costs with their measurement records | the subject of its claim (the site and the printed code); the operations it needs (`Backend.Program.ops`); its static costs (`staticCosts`); its accuracy (from the guarantee) |

`Calling` has two entries. `word` is used by every scenario. `pair` has no realization here: it
exists to show that a request selects a pair and does not write one.

## Results

"Proved" means for every request and every list of candidates, checked by the kernel, with the
axioms `propext`, `Classical.choice` and `Quot.sound` only. "Evaluated" means on the scenarios,
pinned by `#guard_msgs` or `#guard`; the outcome of a scenario is not checked by the kernel,
because `run` orders the candidates with `List.mergeSort`, which the kernel does not reduce.
"Measured" means the printed Rust, compiled and run against the oracle.

Every scenario gave the outcome its amendment expected, at the first evaluation. No expected
outcome was changed.

| | result | what excludes the wrong state |
|---|---|---|
| G1 subject | supported | type: a candidate has no field for a subject. Theorem `run_evidence`: a claim at hand has the chosen realization's claim id and is about the site and the printed code. Evaluated: S2, C1 |
| G2 range | supported, given a faithful encoding (review, 3) | theorem `run_evidence`: one claim reaches the level and states a range that contains the encoding of every input of the use. Evaluated: S3a, S3b (two ranges that cover only together) |
| G3 assumptions not allowed | supported | theorem `run_supporting`. Evaluated: S4a, with S4b as the positive case |
| G4 allowing does not raise the level | supported | theorem `run_supporting`: the level holds of every supporting claim whatever is allowed. Evaluated: S5 |
| G5 refutation | supported for a level other than `refuted`, in the model's sense of "applies" (review, 2) | theorem `run_no_refutation`. Evaluated: S6a; S6b records that the model sets aside a refutation over a range it proves disjoint |
| G6 inventory | supported | theorems `run_inventory`, `run_missing_inventory`, `missing_inventory_mem_reasons`, and `incomplete_mem_unmet` of the adapter. Evaluated: S7a, S7b, S7c |
| G7 chosen is printed | supported | theorems `run_planned_candidate`, `run_code`, `run_admissible`, `run_perm` |
| G8 no candidate | supported | theorems `run_no_admissible`, `run_entries`, `assurance_reason` (the reasons are the value of the model's `Requirement.refusals`). Evaluated: S8, S1-E |
| P1 readings | partly supported: the generator is written by the request (review, 1) | type: a request has no field for an interface, a reading or a convention (C2, pinned errors) |
| P2 capabilities derived | supported, for what the IR distinguishes | type: a candidate has no field for capabilities (C3a). Theorems `run_operations`, `unsupported_mem_reasons`, `entry_generated`. Evaluated: S1-E, C3c |
| P3 costs separated | supported for the types; the comparison key is not injective (review, 4) | types: `StaticCost` and `RunCost` are different, a run cost has a record, a candidate has no field for a static cost (C4a, C4b). Theorem `entry_generated`. Evaluated: C4c1 to C4c5 |
| P4 no change after selection | partly supported: the generator is written by the request (review, 1) | the code is `generator.print (generator.lower function p)` for the chosen candidate's own program `p` (`run_code`); `emit` takes the request and the candidate only |

P2 is limited to the IR: it distinguishes each operation of `Backend.Op` (division apart from
remainder, a shift by a constant apart from a shift by an expression, `select` and `loop`). It
does not distinguish a word width, since every value is 32 bits, and no target feature beyond
the capability table of the backend. Nothing is derived for those.

P3: an objective over a run cost is decided only among candidates whose records name the
objective's environment, method and unit; any other candidate has no value and the comparison
is undetermined (C4c2, C4c3, C4c4). This is evaluated, and follows from the comparison of
`select`; it is not a separate theorem. A record is referred to and not read, as the
preregistration states.

### Scenarios

The need of R is "within 2 on `x` in `[0, 65535]`", accuracy first, then divisions. S2 to S8 and
F change the evidence of R; C4 changes the objectives and the run costs.

| | outcome | excluded, with the reason |
|---|---|---|
| S1-A | `split` | `direct` by its domain, `fixed` by its guarantee |
| S1-B | `fixed`, decided by divisions | |
| S1-E, C3b | refusal | `split`: unsupported: rust, div |
| R | `direct`, decided by divisions | |
| S2 | `split` | `direct`: no claim with this id is about this subject |
| S3a, S3b | `split` | `direct`: no claim over a range that covers the range asked |
| S4a | `split` | `direct`: a claim carries no-overflow, which is not allowed |
| S4b | `direct` | |
| S5 | `split` | `direct`: a claim that applies is tested |
| S6a | `split` | `direct`: a claim that applies is refuted |
| S6b | `direct` | |
| S7a | refusal | all three: an inventory is required and none is supplied |
| S7b | `direct` | |
| S7c | `split` | `direct`: inventory: 2 stated, 1 at hand |
| S8 | refusal | `direct` no cover, `fixed` refuted, `split` assumption not allowed |
| C1 i | `split` | `impostor`: no claim with this id is about this subject |
| C1 ii | refusal | the same; the previous experiment printed the code of `direct` here |
| C1 iii | `impostor` accepted | residual, see below |
| C3c | `direct` | `fixed`: unsupported: rust, shr |
| C4c1 | `fixed`, decided by latency | |
| C4c2, C4c3, C4c4 | refusal: undetermined | |
| C4c5 | `direct` | the run costs are printed and decide nothing |
| C5 | the reversed lists give the same text and code | `run_perm` is the general statement |
| C6 | refusal: a tie between `direct` and `split` | |
| F | `split` | `direct`: a claim that applies is tested |

The run costs of C4 are fixtures written for the control. They are not measurements of
anything. The ids of their records say so, and the record of each run prints them.

Measured (`check.sh`, the versions above): S1-A agrees with the model exactly on 1048584
inputs: every `x < 2^20` (1048576) and eight boundary values up to `2^32 - 1`; C1 i and C1 iii exactly on every
`x < 65536`; the sixteen scenarios with a need within 2 on every `x < 65536`, with a largest
difference of 1 where `fixed` is printed and 0 elsewhere. C7: S1-A with its first `7u32` changed
to `8u32` is rejected (`scale(10) = 8, the model gives 7`).

## Independent review

An independent review, done after the results above were written, confirmed that the two files
of the assurance model are those of the snapshot, that each amendment was committed alone
before its evaluation, and that the oracle run reproduces. It found the following, none of
which the first version of this document stated. They are recorded and not repaired here.

1. The generator of a request is any `Backend.Adapter`. A request can copy the Rust adapter
   with another `print`, for example one that prints the identity function, and supply a
   proven claim about that text: the path then prints the identity as an exact realization of
   `scale`. The capability table of the adapter is writable in the same way. So "the compiler
   owns the convention and the printing" holds only if the generator is one of the compiler's.
   P1 and P4 are partly supported. The repair is the one used for `Calling`: a request names a
   generator from an enumeration and cannot write one.
2. `run_no_refutation` assumes that the level asked is not `refuted`. A request whose level is
   `refuted` or `unknown` is satisfied by a claim at that level, and the code is printed. The
   level a request may ask should be restricted to proven, tested or assumed.
3. `encode` need not be injective. With `encode := fun _ _ => 0` and a range of one point,
   evidence about one input satisfies a need over every input, and the record says "within x
   in [0, 0]". G2 holds only when the encoding is the intended one (item 5 of the list below).
4. The metric of a run cost is one formatted string of the target, environment, method and
   unit. It is not injective: environment `a, in b` with method `m` and environment `b` with
   method `m, in a` give the same string, so records from different environments compare. The
   key should be the structure and not its text.
5. The adapter has the two rules of its own named under "What is here".
6. Smaller: the record prints code on one line, so the subject text cannot be recovered from
   the record; `Request.subject` is a free string, not tied to the model; a candidate with two
   values for one metric drops out of the comparison and is still listed as admissible.

G3 and G4 are statements about supporting claims (same id, same subject, a covering range);
a claim outside that set is not constrained by them.

## Form A and form C of the range-aware check

The snapshot of the assurance model has one reading of a requirement over a range (form A):
some supporting claim exists, and every supporting claim reaches the level. Another reading
(form C) has been proposed in prose: a witness reaches the level, and only records over the
same range as the witness take part. This experiment evaluates form A and changes neither.

The two can differ only when a weaker record, or one that carries an assumption, is over
another covering range than the witness. Scenario F is such an input: under form A `direct` is
excluded (`a claim that applies is tested`). Form C as written would admit it; that was not
evaluated. S1 to S8 contain no such pair of claims, so they pin verdicts on which the two forms
agree.

Common to both: the inventory of the model is a total function, so "no inventory" cannot be
said in the model's type. The `Option` of the adapter is what carries the refusal of a required
and absent inventory.

## What must still be trusted

1. What a claim says. The inputs of the use are proved to be inside the range asked, and a
   satisfied requirement has a claim whose stated range contains the range asked. That the
   guarantee holds on the range a claim states is the issuer's statement.
2. The claim id. It says, by convention only, which guarantee and which model a claim is
   about. The subject fixes the code and nothing else. Whoever issues a claim with a
   candidate's id about a candidate's code makes it admissible (C1 iii). Two candidates with
   one id and the same printed code cannot be told apart by the evidence.
3. The printer. The subject is the site and the full text of the printed function. A change of
   the printer's output changes every subject, and evidence about the earlier text is no longer
   read.
4. The inventory: that it is the one the issuer issued (an assumption of the model itself).
5. The encoding of an input as an assignment of the range's variables, and the names of the
   variables: the request and the issuer of the claims must use the same.
6. The target assumptions of the generator (`rust_semantics_faithful`,
   `rust_printer_faithful`): granted by the request and printed in the record, not checked. The
   runs against the oracle test them on the inputs run.
7. A measurement record: referred to, not read. Nothing shows that it exists or says what the
   cost says.
8. The fit of a candidate is supplied with a proof; the path does not find it.
9. The outcome of each scenario is evaluated, not checked by the kernel.
10. The profile of a request beyond the requirement on the chosen claim is passed to the model
    with nothing allowed and as written; the scenarios leave it empty, so it is not evaluated.

## Gaps

- The model has no order between bounds and no derivation under assumptions for a claim with a
  subject or a range; the path does not derive claims, so neither was needed, and neither was
  filled.
- `Request.need` builds a `Need` whose interface comes from `Calling`. The type `Need` of the
  library still lets other code write any interface; the restriction is that of this path's
  request.
- The static costs are counts over the whole program. A loop body is counted once.
- Only the Rust adapter is evaluated. The path takes any `Backend.Adapter`; nothing was run on
  another.
- That an objective over a run cost never compares across environments is evaluated on the
  controls and is not stated as a theorem.
- A tie decided by the tie rule is still shown as a tie followed by the chosen name, without a
  line that names the rule as the reason.
