# M9 pre-registration: kernel-derived dependency graphs vs. the compiler's final IR

Status: research experiment, not adoption. Written before any IR closure or comparison was computed.
What had been run before this file was fixed: a probe printing the IR count of `import Lean, Std`
(392,837 IR decls, 391,809 `fdecl`, 1,028 `extern`) and the IR of `List.map`, `List.mapTR`, `Nat.add`,
`String.splitOn` (to confirm that full bodies are readable from the `.ir` files). No closure, no
comparison, no name-shape statistics.

## Inputs
- Toolchain Lean v4.36.0, environment `importModules #[Lean, Std]` (same as M8).
- Kernel graph: M8's `out/full.jsonl.gz` (sha256 `631edd6f…5c7`), read only. Tags `csimp=<g>`,
  `extern`, `implemented_by=<g>`, `ir`, roles and kinds as M8 recorded them.
- Fixtures: M1's `out/<F>.jsonl` (kernel, module-local nodes only) and M1's compiled `Fixtures.*`
  modules (IR read from their `.olean`), roots from M1's `expected/<F>.txt` `closure` lines (17 sets).
- M8 roots: S1 `List.map`, S2 `String.splitOn`, S3 `Nat.toDigits`, S4 `Lean.Json.compress`,
  S5 `Std.HashMap.insert`, S6 = union.

## Graphs
- G_k: kernel value edges, follow class `runtime` (M8 view `rt`, without `_unsafe_rec`).
- G_ur: G_k with M1/M8's `_unsafe_rec` substitution (M8 `rt`).
- G_cs: G_ur plus, for every node n tagged `csimp=g`, an edge n -> g (runtime). Edges are added, not
  replaced (the source stays reachable).
- G_ir: nodes = IR decls; edges = the references Lean's C emitter follows (`IR.collectUsedDecls`):
  `fap`, `pap`, the `_boxed` version of a `pap` target when that IR decl exists, and the init function
  (`getInitFnNameFor?`). Constructor names (`ctor`, `reuse`) are recorded per decl but are leaves.
- Secondary (reported, no hypothesis): G_cs with the `rtty` view.

## Mapping IR names to source names (fixed now)
map(n) = the longest prefix of n (dropping trailing `Name` components) that is a kernel constant
in the M8 node set. If n has a component `_at_`, map(n) is computed on the part before `_at_` (the
specialised function); the part after is recorded as context. No prefix found: UNMAPPED.
I_ir(R) = { map(n) : n in closure_ir(R), mapped } ∪ { ctor names used by decls in closure_ir(R) }.
For fixtures, I_ir and C are both restricted to the fixture's module-local nodes (the M1 jsonl).

## Definitions
C_x(R) = closure of R in G_x. MISSING_x = I_ir \ C_x. EXCESS_x = C_x \ I_ir.

MISSING classes (first rule that applies):
1. M-CSIMP: m is the csimp target of a node in C_x.
2. M-UR: m is in the G_ur closure but not in the G_k closure (only for x = k).
3. M-IMPL: m is the `implemented_by` target of a node in C_x.
4. M-CTOR: kind ctor.
5. M-INST: tag `instance`.
6. M-AUX: role `aux:*`, tag matcher/auxrec/noconfusion, or name with component `_sparseCasesOn_*`,
   `recCompiled`, `_override`, `match_*`, `casesOn`.
7. M-INIT: role `init`, or the init function of some node.
8. M-UNMAPPED: IR closure name with no kernel prefix (reported in the IR-name count, not in I_ir).
9. M-OTHER: everything else (then examined by hand; the hand sub-classes are post hoc).

EXCESS classes (first rule that applies):
1. E-ERASED: kind inductive/theorem/axiom/quot/recursor-free type formers, tag prop/proofvalued.
2. E-CSIMPSRC: tag `csimp=*`.
3. E-IMPLSRC: tag `implemented_by=*` (the IR calls the implementation).
4. E-PROJ: tag `projection` or role `aux:projection`.
5. E-AUX: role `aux:*` (recursor, casesOn, matcher, noConfusion, ...), tag matcher/auxrec/noconfusion.
6. E-INST: tag `instance`.
7. E-NOIR: kind def/opaque without tag `ir` (no code at all: macro_inline, noncomputable, abbrev).
8. E-INLINED: has tag `ir` but is not reached in the IR closure (inlined or specialised away).
9. E-OTHER.

## Hypotheses (thresholds fixed now)
- H1 (kernel+csimp suffices for Lean's runtime modulo enumerated classes): for each of S1–S6,
  |MISSING_cs| <= 20% of |I_ir| and |MISSING_cs ∩ M-OTHER| <= 5% of |I_ir|.
  Refuted if either bound is exceeded for any set.
- H2 (negative control, csimp): for every S1–S6, MISSING_ur ⊇ MISSING_cs and MISSING_ur \ MISSING_cs ≠ ∅;
  `List.mapTR` ∈ MISSING_ur(S1) and ∉ MISSING_cs(S1).
- H3 (negative control, `_unsafe_rec`): fixture Recursion E: `Recursion.oddS` ∈ MISSING_k and ∉ MISSING_ur.
- H4 (excess): EXCESS_cs / |C_cs| >= 30% for S4, S5, S6, and E-OTHER <= 20% of EXCESS_cs for every S1–S6.
- H5 (independent recomputation): a Python BFS over the dumped IR edges equals the Lean IR closure for
  all 23 sets (17 fixture + 6), and Python's G_ur closure equals M8's Lean `rt` files for S1–S6.
  A Python copy with one IR edge dropped must report DIFFERENT.
- H6 (fixtures): restricted to module-local names, MISSING_cs = ∅ for at least 15 of the 17 fixture sets.
- H7 (non-Lean targets): every S1–S6 IR closure contains at least one `extern` decl (a dependency that
  Lean satisfies with C and that another target must satisfy with a realization table).

## Refutes the claim "G_cs is a safe tree-shaking graph for Lean's own runtime"
Any MISSING_cs item in M-OTHER or M-UNMAPPED whose source owner is not already in C_cs, in any set.

## Limits fixed now
- The Lean side computes only IR closures; G_k/G_ur/G_cs closures are computed in Python (G_ur is checked
  against M8's Lean files). No second implementation of G_cs.
- One run on a shared machine. No code is generated; "needed by Lean's runtime" means "referenced by
  the final IR", not "observed at run time".
