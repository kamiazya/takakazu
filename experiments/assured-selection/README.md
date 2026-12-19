# Assured selection: the path from a request to code on the integrated assurance model

The question, the decisions taken as given (D1 to D5), the hypotheses G1 to G8 and P1 to P4,
the scenarios S1 to S8 and the controls C1 to C7 were written before the code, in
[PREREGISTRATION.md](PREREGISTRATION.md). Amendment 1 fixes the inputs and the expected
outcome of every scenario of the first phase, and Amendment 2 those of the second phase; each
was committed on its own before the phase it describes was evaluated. Amendment 3 fixes what
is expected of the four inputs that an independent review found the path to accept; it was
committed on its own, then the inputs were pinned as accepted, then the path was repaired.
Amendment 4 does the same for two more inputs, found by a review of those repairs.
This file reports what was built and what was observed.

## What is here

The path is a function of the shared library, not of this directory:

- `Evidentc/Realization/AssuranceAdapter.lean`: the adapter. It puts the path's question in the
  types of `Evident.Verification.Assurance` and returns the model's answer
  (`checkAllowing`, `checkAllowingComplete`, `Requirement.refusals`). It defines no rule that
  decides support, cover of a range, allowed assumptions or an applicable refutation. It has
  two rules of its own: an inventory that is required and absent refuses, and the further
  requirements of a profile are passed with nothing allowed. It also has the type of the level
  that a request may ask (`Asked`: proven, tested or assumed), with its injection into the
  statuses of the model;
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
| request | the name of the function (a string, printed as written; code is generated only when it passes `Target.validName`), the inputs of the use (a predicate), the guarantee, the level of evidence (proven, tested or assumed), further requirements at those same three levels, one interval for each argument word with a proof that the arguments passed for every input of the use are inside them, the allowed assumption names, the claims and an optional inventory, the objectives, the tie rule | the interface and the calling convention, from the name of a supported pair (`Calling`); the admissible site, from the generator |
| environment | the name of a code generator of the compiler (`Generator`, which has Rust only), at most one operation that the environment lacks, and the target assumptions granted | the adapter (capability table, lowering, printer, proof of the lowering) and the generator's own target assumptions, from the name; whether a program is legal for it (`Backend.legalize`) |
| candidate | the realization with its proof, its lowering with the proof that it computes the realization, its fit with a proof either way, run costs with their measurement records | the subject of its claim (the site and the printed code); the range asked of its claim (the bounds of the request on the parameter names of its own lowered program); the operations it needs (`Backend.Program.ops`); its static costs (`staticCosts`); its accuracy (from the guarantee) |

`Calling` has two entries. `word` is used by every scenario. `pair` has no realization here: it
exists to show that a request selects a pair and does not write one.

## Results

"Proved" means for every request and every list of candidates, checked by the kernel, with the
axioms `propext`, `Classical.choice` and `Quot.sound` only. "Evaluated" means on the scenarios,
pinned by `#guard_msgs` or `#guard`; the outcome of a scenario is not checked by the kernel,
because `run` orders the candidates with `List.mergeSort`, which the kernel does not reduce.
"Measured" means the printed Rust, compiled and run against the oracle.

Every scenario of Amendments 1 and 2 gave the outcome its amendment expected, at the first
evaluation. No expected outcome was changed. The inputs of Amendment 3 were first evaluated on
the path as it was: H1, L1, L2, E1 and C4c6 each gave code, as the review said, and were
pinned so. After the repair each gave what Amendment 3 expects, at the first evaluation, and
the outcome of every earlier scenario is the same; in their records only the lines that state
the bounds, the range asked of each claim and the generator changed. The inputs of Amendment 4
went the same way: H2 and L4 each gave code on the path after the first repairs and were
pinned so; after the second repair H2 gives no code and the request of L4 is a type error,
and the pinned text of every earlier scenario is the same, character for character. The rows
below describe the path after both repairs.

| | result | what excludes the wrong state |
|---|---|---|
| G1 subject | supported | type: a candidate has no field for a subject. Theorem `run_evidence`: a claim at hand has the chosen realization's claim id and is about the site and the printed code. Evaluated: S2, C1 |
| G2 range | supported, given that the issuer reads a variable of the range as the parameter of that name in the printed code (review, 3) | type: a request has no field for an encoding or a range with names (E1, pinned errors). Theorem `run_evidence`: for one candidate and its program, one claim about the printed code reaches the level and states a range that contains, under the parameter names of that program, the arguments the calling convention passes for every input of the use, and on those same arguments the printed function meets the need. Evaluated: S3a, S3b (two ranges that cover only together), E1 (a one-point claim does not cover; the one-point bound is proved not to hold) |
| G3 assumptions not allowed | supported | theorem `run_supporting`. Evaluated: S4a, with S4b as the positive case |
| G4 allowing does not raise the level | supported | theorem `run_supporting`: the level holds of every supporting claim whatever is allowed. Evaluated: S5 |
| G5 refutation | supported, in the model's sense of "applies" (review, 2, 8) | type: the level of a request and the level of each of its further requirements is `proven`, `tested` or `assumed`; neither can be `refuted` or `unknown` (L1, L2, L4, pinned errors). Theorems `run_no_refutation`, now without a condition on the level, `run_further_no_refutation`, the same for the further requirements, and `run_level`: the claim that meets the level is neither unknown nor refuted. Evaluated: S6a, L3a, L3b, L4; S6b records that the model sets aside a refutation over a range it proves disjoint |
| G6 inventory | supported | theorems `run_inventory`, `run_missing_inventory`, `missing_inventory_mem_reasons`, and `incomplete_mem_unmet` of the adapter. Evaluated: S7a, S7b, S7c |
| G7 chosen is printed | supported | theorems `run_planned_candidate`, `run_code`, `run_admissible`, `run_perm` |
| G8 no candidate | supported | theorems `run_no_admissible`, `run_entries`, `assurance_reason` (the reasons are the value of the model's `Requirement.refusals`). Evaluated: S8, S1-E |
| P1 readings | supported for the generators enumerated, which is Rust only (review, 1) | type: a request has no field for an interface, a reading or a convention (C2, pinned errors), and none for an adapter, a printer or a capability table: it names a generator of `Generator` (H1, pinned errors) |
| P2 capabilities derived | supported, for what the IR distinguishes | type: a candidate has no field for capabilities (C3a). Theorems `run_operations`, `unsupported_mem_reasons`, `entry_generated`. Evaluated: S1-E, C3c |
| P3 costs separated | supported; the identity of a measurement is its name, environment, method and unit as written, and nothing more (review, 4) | types: `StaticCost` and `RunCost` are different, a run cost has a record, a candidate has no field for a static cost (C4a, C4b). Theorems `entry_generated`, `run_values_same_key` (the values compared for one run objective come from run costs whose record equals the objective as a structure), `run_ambiguous`. Evaluated: C4c1 to C4c7 |
| P4 no change after selection | supported for the generators enumerated and a function name that the printers may emit; the printer itself is trusted (review, 1, 7) | the code is the print, by the adapter of the named generator, of its lowering of the chosen candidate's own program `p` (`run_code`, `run_evidence`); the request cannot replace the printer (H1). The request still writes the name of the function, which the printer puts into the text as written: code is generated only for a name that passes `Target.validName` (`run_function_valid`, `run_invalid_function`; H2). `emit` takes the request and the candidate only |

P2 is limited to the IR: it distinguishes each operation of `Backend.Op` (division apart from
remainder, a shift by a constant apart from a shift by an expression, `select` and `loop`). It
does not distinguish a word width, since every value is 32 bits, and no target feature beyond
the capability table of the backend. Nothing is derived for those.

P3: an objective over a run cost is decided only among candidates whose records name the
objective's environment, method and unit; any other candidate has no value and the comparison
is undetermined (C4c2, C4c3, C4c4, C4c6). Whether a record names them is decided on the
structure (`RunCost.key?`), not on the formatted name. `run_values_same_key` states it for
every request whose objectives are not ambiguous, and a request whose objectives are ambiguous
gets no code (`run_ambiguous`, C4c7). A record is referred to and not read, as the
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
| H1 | cannot be written (before the repair: the identity function, called exact) | type mismatch: a `Backend.Adapter` is not a `Generator`; `adapter` and `backend` are not fields of a request |
| L1, L2 | cannot be written (before: the code of `direct`) | `refuted` and `unknown` are not levels that can be asked |
| L3a | refusal, the same before and after | `direct`: a claim carries scale.direct.realizes, which is not allowed |
| L3b | `direct`, the same before and after | |
| E1 | `encode` and `range` are not fields of a request; the bound `[0, 0]` for every word is proved false; with the honest bounds, refusal (before: `split`, "within x in [0, 0] (proved)") | `split`: no claim over a range that covers the range asked |
| C4c6 | refusal: undetermined (before: `fixed`, decided by the latency of another condition) | |
| C4c7 | refusal: two objectives have one name in the comparison | |
| H2 | refusal (before the second repair: the identity function printed first, the body of `split` under a second name, called exact) | `split`: the name of the function of the request is not a name that the printers may emit |
| L4 | with `refuted` asked of `bit_exact`: cannot be written (before: `direct`, with a refuted claim meeting it). With `proven` asked and the same refuted claim: refusal | all three: the claim bit_exact is required proven: a claim that applies is refuted |

The run costs of C4 are fixtures written for the control. They are not measurements of
anything. The ids of their records say so, and the record of each run prints them.

Measured (`check.sh`, the versions above): S1-A agrees with the model exactly on 1048584
inputs: every `x < 2^20` (1048576) and eight boundary values up to `2^32 - 1`; C1 i and C1 iii exactly on every
`x < 65536`; the seventeen scenarios with a need within 2 (the sixteen earlier ones and L3b)
on every `x < 65536`, with a largest
difference of 1 where `fixed` is printed and 0 elsewhere. C7: S1-A with its first `7u32` changed
to `8u32` is rejected (`scale(10) = 8, the model gives 7`).

## Independent review

An independent review, done after the results above were written, confirmed that the two files
of the assurance model are those of the snapshot, that each amendment was committed alone
before its evaluation, and that the oracle run reproduces. It found the following, none of
which the first version of this document stated. Items 1 to 4 were then fixed as expectations
in Amendment 3, pinned as accepted on the path as it was, and repaired. A review of those
repairs found items 7 and 8, which show that the repairs of items 1 and 2 said more than they
did; they were fixed as expectations in Amendment 4, pinned as accepted, and repaired. Each
item says what was found, what the repair is, and what remains.

1. Found: the generator of a request was any `Backend.Adapter`. A request could copy the Rust
   adapter with another `print`, for example one that prints the identity function, and
   supply a proven claim about that text: the path printed the identity as an exact
   realization of `scale` (H1). The capability table was writable in the same way.
   Repaired: a request names a generator of the enumeration `Generator` and, at most, one
   operation that the environment lacks; the adapter is computed (`Request.adapter`). The
   request of H1 is a type error, kept as a pinned error. A generator added to the
   enumeration does not compile until its adapter, with the proof of its lowering, its
   assumptions and the two theorems `Generator.consistent` and `Generator.assumptions_cover`
   cover it.
   Remains: the enumeration has Rust only. The target assumptions are still granted by the
   request and not checked; the record now also prints the generator's own. The two theorems
   are gates on a new entry and no more than that: `Generator.consistent` checks the
   declarations of its capability table, `Generator.assumptions_cover` that its stated
   assumptions hold those its capabilities name, and the field `sound` that the value of its
   lowered tree is the program's. None of them is about `print`: the printer of an added
   generator would be trusted, as the Rust printer is (`rust_printer_faithful`). And this
   repair did not stop a request from reaching the printed text: its function name still did
   (item 7).
2. Found: `run_no_refutation` assumed that the level asked is not `refuted`, and a request at
   `refuted` or `unknown` was satisfied by a claim at that level, with code (L1, L2).
   Repaired: the level of a request is `Asked` (proven, tested, assumed); the adapter injects
   it into the statuses of the model, which is unchanged. L1 and L2 are type errors, kept as
   pinned errors. `run_no_refutation` has no side condition, and `run_level` says the claim
   that meets the level is neither unknown nor refuted.
   Remains: "applies" is the model's sense (S6b). Asking `assumed` is still possible; it
   admits an assumed claim only when the request allows that claim by name (L3). This repair
   covered the level of the chosen claim only: the further requirements of a request still
   took any status (item 8).
3. Found: `encode` need not be faithful. With `encode := fun _ _ => 0` and a range of one
   point, evidence about one input satisfied a need over every input, and the record said
   "within x in [0, 0] (proved)" (E1).
   Repaired: a request has no encoding and no range with names. It states one interval for
   each argument word and proves that the arguments the calling convention passes for every
   input of the use are inside them; the range asked of a candidate's claim puts those
   intervals on the parameter names of the candidate's own lowered program. `run_evidence`
   joins the two: the arguments on which the code is shown to meet the need are, under those
   names, in the range the claim states. The request of E1 cannot be written; its one-point
   bound is proved not to hold; with the honest bounds the one-point claim is refused.
   Remains: that the issuer of a claim reads the variable `v` of its range as the parameter
   `v` of the printed code, with its unsigned value (item 5 of the list below). Bounds are
   intervals on single words; a relation between two arguments cannot be stated.
4. Found: the metric of a run cost was one formatted string of the name, environment, method
   and unit, which is not injective: environment `a, in b` with method `m` and environment `b`
   with method `m, in a` gave the same string, so records of another condition decided the
   selection (C4c6).
   Repaired: a run cost is a value for a run objective only when its record equals the
   objective as a structure (`RunCost.key?`); the formatted name is for the record of the
   comparison. A request whose objectives the formatted names cannot tell apart is refused
   (`Stop.ambiguousObjectives`, C4c7). `run_values_same_key` is the statement for every
   request. C4c6 is undetermined, without code.
   Remains: the strings are compared as written. Variance, classes of comparable
   environments, and an exhaustive run against a sample are not part of the key.
5. The adapter has the two rules of its own named under "What is here". Not changed.
6. Smaller, not changed: the record prints code on one line, so the subject text cannot be
   recovered from the record; `Request.subject` is a free string, not tied to the model; a
   candidate with two values for one metric drops out of the comparison and is still listed as
   admissible.

7. Found (review of the repairs): the name of the function is a free string of the request,
   and the printer puts it into the text as written. With the name
   `scale(x: u32) -> u32 {⏎ x⏎}⏎pub fn unused` (⏎ a line break) and a proven claim about the
   whole text, the path printed the identity function under the name `scale`, then the body of
   `split` under the name `unused`, and the record called `split` exact (H2). The statements
   "the code is the print of the lowering of the chosen program" were true and did not exclude
   this: the name is an argument of the lowering.
   Repaired: code is generated only when the name passes `Target.validName`, the rule that the
   IR already applies to every name it prints; no second rule was written. Any other name gives no
   code for any candidate, so the outcome is a refusal. The name is checked after the
   generator has accepted the program: a candidate that the generator refuses for another
   cause (an unsupported operation, a program that does not check) shows that cause and not
   `Reason.functionName`, and for a candidate refused for its name the evidence is neither
   evaluated nor shown. `run_function_valid`: an outcome with code has such a name.
   `run_invalid_function`: any other name gives no code. A valid name prints as before.
   Remains: `validName` is the IR's rule for both targets and is stricter than Rust alone
   needs: lower snake case ASCII, and no keyword, reserved word or predeclared name of WGSL
   either. A legitimate Rust name outside it is refused. The repair is a refusal at run time,
   not a type: the request can still be written, and its record shows the name as given. That
   a valid name cannot change the meaning of the text rests on the printer, which is trusted.
8. Found (review of the repairs): the further requirements of a request (`profile`) were
   requirements of the model, whose level is any status. A request with a further requirement
   `bit_exact` at `refuted` and a refuted claim `bit_exact` was satisfied, and the code of
   `direct` was printed (L4).
   Repaired: a further requirement is a `Further` of the adapter, whose level is `Asked`; the
   adapter converts it to the model's requirement, and the model is unchanged. The request of
   L4 is a type error, kept as a pinned error. `run_further_no_refutation`: for an outcome
   with code, no refutation applies to any further requirement.
   Remains: a further requirement is still passed with nothing allowed. It is evaluated on one
   scenario only (L4 with `proven` asked).

`run_tie_refused` (a tie without a tie rule is a refusal whose record holds the selection) has
the hypothesis that the objectives of the request are not ambiguous. The hypothesis is needed
and is not a way out: when the objectives are ambiguous, `run` refuses before any selection
is made, so there is no tie to record and the conclusion would be false as stated. That case
also gives no code (`run_ambiguous`), so "a tie without a tie rule never gives code" holds
with or without the hypothesis (`run_chosen_of_no_tie_rule`, which has none).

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

1. What a claim says. The arguments of the use are proved to be inside the bounds, and a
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
5. The issuer's reading of a range. The path asks for a range over the parameter names of the
   printed code, each with the bound of the argument at its position. That the issuer of a
   claim reads the variable `v` of the claim's range as the parameter `v` of that code, with
   its unsigned value, is not checked. The request no longer takes part in this: it writes
   neither a name nor an encoding.
6. The target assumptions of the generator (`rust_semantics_faithful`,
   `rust_printer_faithful`): stated by the generator, granted by the request and printed in the
   record, not checked. The runs against the oracle test them on the inputs run. The adapter
   of the generator, including its printer, is the compiler's and is trusted as such: nothing
   here proves that the text printed for a tree means what the tree evaluates to, for any
   function name or program.
7. A measurement record: referred to, not read. Nothing shows that it exists or says what the
   cost says. Its environment, method and unit are strings compared as written.
8. The fit of a candidate is supplied with a proof; the path does not find it.
9. The outcome of each scenario is evaluated, not checked by the kernel.
10. The further requirements of a request are converted to requirements of the model and
    passed with nothing allowed. Their level is one of the three that can be asked. What a
    claim with such an id says is the issuer's statement, as for any claim. One scenario
    evaluates them (L4), and it is a refusal: no scenario has a further requirement and code,
    so `run_further_no_refutation` is not shown on an instance. A further requirement that
    states no subject and no range reads, in the model, only the claims that state none: it
    is not "any subject". A refuted claim about the printed code under that id is therefore
    not read by it, and a proven claim that states no subject satisfies it whatever code is
    chosen. The record prints the id and the level of a further requirement and omits its
    subject and range. The run of L4 in `check.sh` is the writable form (level `proven`);
    the registered input (level `refuted`) is the pinned type error.
11. The text of the record. The subject of the request, the names of candidates, claim ids,
    the assumptions granted and allowed and the fields of a run cost are free strings printed
    as written, with line breaks. A string can therefore imitate lines of a record. This does
    not reach the printed code, whose names are checked; the verdict of `check.sh` is taken
    from the code files, not from the text of a record.

## Gaps

- The model has no order between bounds and no derivation under assumptions for a claim with a
  subject or a range; the path does not derive claims, so neither was needed, and neither was
  filled.
- `Request.need` builds a `Need` whose interface comes from `Calling`. The type `Need` of the
  library still lets other code write any interface; the restriction is that of this path's
  request.
- The static costs are counts over the whole program. A loop body is counted once.
- `Generator` has Rust only: nothing was evaluated on another adapter, so none is enumerated.
- A request can say that the environment lacks one operation, not several.
- The bounds of a request are one interval for each argument word. `pair` has no realization
  here, so bounds on two arguments are proved for every request and evaluated on none.
- The identity of a measurement is four strings. Variance, classes of comparable
  environments, and an exhaustive run against a sample are not addressed.
- The level `assumed` can be asked. Whether a use should be allowed to ask it is not decided
  here.
- The name of the function is checked when the path runs, not by its type, and by the rule of
  the IR for both targets, not by a rule of Rust.
- A tie decided by the tie rule is still shown as a tie followed by the chosen name, without a
  line that names the rule as the reason.
