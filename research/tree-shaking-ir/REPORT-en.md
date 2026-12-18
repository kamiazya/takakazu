# M9: kernel-derived dependency graphs vs. the compiler's final IR (research record)

Status: research record, not an adoption. One run on a shared 4-core machine. Lean v4.36.0.
Pre-registration: `PREREG.md` (sha256 in `PREREG-SHA256.txt`, fixed at 2026-12-18T00:18:07Z, before any
IR closure or comparison was computed; only an IR count probe and four printed IR bodies preceded it).

Evidence labels: **[measured]** one run; **[exhaustive]** over every constant of this environment (not a
guarantee for other environments); **[sample]** only the 6 + 18 root sets; **[code]** read in the Lean
sources; **[inference]** not checked.

## 1. Method
- Environment: `importModules #[Lean, Std]` (2,419 modules) — same as M8. Fixtures: M1's ten compiled
  fixture modules (678 modules incl. `Init`).
- G_k, G_ur: M8's kernel graph (`full.jsonl.gz`, read only), views `rt` (runtime edges) and `rtty`.
  G_cs = G_ur plus an edge n -> g for each `@[csimp]` replacement (added, not redirected).
- G_ir: every IR decl (`declMapExt`: the `.ir` file entries first, then `.olean` entries, as
  `IR.findEnvDecl`; 0 kind mismatches with `findEnvDecl` over all 392,837 decls). Edges = what Lean's
  C emitter follows (`IR.collectUsedDecls`, **[code]**): `fap`, `pap`, the `_boxed` decl of a `pap` target,
  the init function. Constructor names (`ctor`/`reuse`) are leaves.
- IR names were mapped to source names by the longest kernel-constant prefix (part before `_at_` for
  specialisations). I_ir = mapped IR closure ∪ constructor leaves. MISSING_x = I_ir \ C_x,
  EXCESS_x = C_x \ I_ir. Classes as fixed in `PREREG.md`.
- IR bodies behind X1/X2 (`tools/Show.lean` output): `out/show-x1x2.txt`.
- Tools: `tools/IRDump.lean` (dump + Lean-side IR closures, run with `lean --run`, no build),
  `tools/compare.py` (independent BFS, comparison, classes), `tools/extra.py` (post-hoc second negative
  control, per-class examples), `tools/why.py` and `tools/Show.lean` (post-hoc: why each MISSING item is
  missing; IR bodies).

Reproduce (Lean in `PATH`, from this directory; `M8` = the M8 directory, `M1` = the M1 directory):
```
lean --run tools/IRDump.lean Lean,Std roots.txt out/full-cl 2> out/full.err | gzip > out/ir-full.jsonl.gz
LEAN_PATH=M1/.lake/build/lib/lean lean --run tools/IRDump.lean Fixtures.Chain,...,Fixtures.Lib roots-fx.txt out/fx-cl 2> out/fx.err | gzip > out/ir-fx.jsonl.gz
python3 -I tools/compare.py M8/out/full.jsonl.gz out/ir-full.jsonl.gz roots.txt out/full-cl out/full --m8-closures M8/out/full-cl
python3 -I tools/compare.py M1/out out/ir-fx.jsonl.gz roots-fx.txt out/fx-cl out/fx --fixtures 1
python3 -I tools/extra.py out/ir-full.jsonl.gz roots.txt out/full-cl out/full.json
```
sha256: `out/ir-full.jsonl.gz` aa100adb…fe00, `out/ir-fx.jsonl.gz` d6437d52…78bf.
Time: import 2.7 s, dump 12.6 s, whole process 16.6 s wall; Python comparison 11 s.

## 2. Results

### IR [measured, exhaustive]
392,837 IR decls (391,809 `fdecl`, 1,028 `extern`). Every root of every set has an IR decl.

### Closures, `rt` view [measured, sample]
| set | IR decls | I_ir | C_k | C_ur | C_cs | MISSING k / ur / cs | EXCESS_cs (ratio) | externs in IR closure |
|---|---|---|---|---|---|---|---|---|
| S1 List.map | 2 | 3 | 13 | 8 | 14 | 0 / 0 / 0 | 11 (0.79) | 0 |
| S2 String.splitOn | 12 | 13 | 89 | 62 | 66 | 0 / 0 / 0 | 53 (0.80) | 7 |
| S3 Nat.toDigits | 8 | 10 | 83 | 82 | 88 | 1 / 1 / 1 | 79 (0.90) | 5 |
| S4 Lean.Json.compress | 110 | 87 | 11 | 540 | 556 | 81 / 11 / 7 | 476 (0.86) | 50 |
| S5 Std.HashMap.insert | 48 | 34 | 188 | 173 | 177 | 2 / 2 / 2 | 145 (0.82) | 18 |
| S6 union | 156 | 116 | 297 | 619 | 631 | 59 / 10 / 8 | 523 (0.83) | 61 |

IR closure composition, S6: 84 decls named like kernel constants, 44 `_closed_N`, 9 `_lam_N`,
9 `_redArg`, 4 `_boxed`, 6 specialisations (`f._at_.g.spec_N`); 0 unmappable names; 0 init edges;
0 `@[export]` decls; all extern entries `standard` (C symbol).
Fixtures (18 sets): MISSING_cs = ∅ in 18/18 (module-local comparison); EXCESS_cs 0–4 per set.

### MISSING classes
- G_k: S4 70 and S6 49 items are M-UR (only reachable through `_unsafe_rec`; `Lean.Json.compress.go` is
  `partial`, its kernel value is `default`); fixture Recursion E/U: `Recursion.oddS` (M-UR).
- G_ur -> G_cs: `@[csimp]` recovers `List.mapTR.loop`, `List.reverse`, `List.reverseAux`,
  `String.Pos.next` (S4), 2 of them in S6. In S1–S3, S5 csimp changes nothing.
- G_cs: every remaining item was M-OTHER (9 distinct over S3–S6). Hand sub-classes (post hoc, from the
  IR bodies, `out/full.why.txt`; bodies in `out/show-x1x2.txt`):
  | sub-class | items | what happened |
  |---|---|---|
  | X1 lowering to a primitive not named in the kernel term | `Nat.sub` (S3: `n+1` pattern in `Nat.toDigitsCore`), `Nat.shiftRight` (`n / 4096` became `Nat.shiftRight n 12` in `Json.escapeAux`), `Array.mkEmpty` (array literal), `Array.ugetBorrowed`, `Array.getInternalBorrowed` (borrowed accessor variants) | all 5 are `extern` |
  | X2 closed-term sharing across declarations | `Lean.Json.render` (`_closed_0` = `"null"` used by `compress.go`), `Lean.instHashableJsonNumber.hash` (`_closed_0` = `Int.ofNat 0`), `Std.DHashMap.Internal.computeSize` (`_closed_0` = `pap Id.instMonad._lam_0`), `Std.DTreeMap.Internal.Impl.foldlM` (specialised `_closed_0` = `":"`) | the IR decl is a shared constant; mapping it to its name owner is wrong |
  No item was a compiler auxiliary without kernel name (M-UNMAPPED = 0), an instance, a constructor or
  an init function.

### EXCESS classes, G_cs `rt` [measured, sample]
| set | AUX | PROJ | INST | ERASED | INLINED | NOIR | CSIMPSRC | IMPLSRC | OTHER |
|---|---|---|---|---|---|---|---|---|---|
| S1 | 6 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 |
| S2 | 19 | 7 | 9 | 7 | 7 | 2 | 2 | 0 | 0 |
| S3 | 30 | 11 | 14 | 11 | 6 | 4 | 3 | 0 | 0 |
| S4 | 162 | 68 | 65 | 64 | 99 | 9 | 6 | 3 | 0 |
| S5 | 48 | 27 | 20 | 26 | 16 | 5 | 3 | 0 | 0 |
| S6 | 177 | 77 | 74 | 73 | 105 | 9 | 5 | 3 | 0 |
Examples: AUX = structure constructors used by instances (`Add.mk`), matchers, `Bool.casesOn`, `List.rec`;
PROJ = class methods (`HAdd.hAdd`, `BEq.beq`); INST = `instDecidableEqNat`, `Nat.instDiv`; ERASED = class
and inductive types; INLINED = `List.mapTR` (S1: added by the csimp edge at the root, but the root's own
body does not call it), `Nat.mul`, `Function.comp`; NOIR = `ite`, `dite`, `cond`, `Id`, `cast`,
`Bool.Internal.and`, `_sparseCasesOn_N`; IMPLSRC = `Array.foldrM`, `Nat.repr`, `WellFounded.extrinsicFix₃`.
Fixtures: `Shared.K`, `Geo.Vec.scale`, `Unused.safeDiv` INLINED; `External.mixSpec` IMPLSRC;
`External.Scale.*` and the `Pt`/`State` projections.

### Independent recomputation [measured]
- Python IR closure = Lean IR closure: 24/24 sets. Python re-traverses the edges that the Lean tool wrote, so edge extraction is not independent; only the closure computation is. Python G_ur closure = M8's Lean files: 12/12 (6 sets × rt, rtty).
- Pre-registered negative control (drop the first sorted edge of the first root): detected in 21/24; not
  detected in S4, Recursion E, Recursion U, where the dropped edge was redundant (the target was still
  reached). Post-hoc second control (drop the only in-closure edge into a node): detected 23/23 (S1 has
  no such node).

## 3. Pre-registration vs. results
| hypothesis | result | verdict |
|---|---|---|
| H1 MISSING_cs <= 20% of I_ir, M-OTHER <= 5% | max 10% (S3); M-OTHER 10%, 8.0%, 5.9%, 6.9% in S3–S6 | **refuted** (second bound) |
| H2 csimp control: ⊇ and non-empty difference in every set; `List.mapTR` ∈ MISSING_ur(S1) | ⊇ holds 24/24; difference non-empty only in S4, S6; `List.mapTR` not in S1's IR closure | **refuted** — the root's own body is not changed by `@[csimp]` (measured on S1); that `@[csimp]` rewrites call sites is **[inference]** (consistent with S4's `Nat.reprArray._closed_1 → List.mapTR.loop._at_…`, but whether the source calls `List.map` was not checked) |
| H3 `_unsafe_rec` control | `Recursion.oddS` ∈ MISSING_k, ∉ MISSING_ur | holds |
| H4 excess ratio >= 30% (S4–S6), E-OTHER <= 20% | 0.86, 0.82, 0.83; E-OTHER 0 | holds |
| H5 independent recomputation and negative control | closures 24/24 and 12/12; control 21/24 | closures hold; control as pre-registered **failed** in 3 sets (redundant edge) |
| H6 fixtures MISSING_cs = ∅ in >= 15 of 17 | 18/18 | holds (the set count was mis-stated as 17; there are 18 `closure` lines) |
| H7 >= 1 extern in every S1–S6 IR closure | S1 has 0 | **refuted** for S1 |
| Refutation of "G_cs is a safe tree-shaking graph for Lean's runtime" | X1 items (e.g. `Nat.sub`) are absent from C_cs | **the claim is refuted** |

Deviations: the fixture set count (18, not 17); a second negative control and the X1/X2 sub-classes are
post hoc; `tools/why.py` and `tools/Show.lean` were written after the results. Fixture kernel data (M1)
has no `csimp` tags, so G_cs = G_ur there. No thresholds were changed.

## 4. Lean's runtime vs. generation for another language
| item | Lean's runtime | generator for another target |
|---|---|---|
| `extern` decls in the IR closure (0–61 per set) | provided by the C runtime / user C | must map to a realization table entry, or reject |
| X1 lowering primitives (`Nat.sub`, `Nat.shiftRight`, `Array.mkEmpty`, borrowed accessors) | needed | not needed as such; the generator's own lowering of `n+1` patterns, `/`, literals and indexing introduces its own primitives, visible in no Lean graph |
| X2 shared closed terms | needed (by IR name, not by owner) | not a dependency; owner mapping is wrong |
| INLINED (`Shared.K`, `List.mapTR`, `Nat.mul`) | not needed | needed unless the generator inlines too |
| PROJ, constructors, INST, AUX (matchers, casesOn, recursors), NOIR (`ite`, `dite`, `cond`) | no separate code | need a structural lowering (field access, match, resolved instance) or rejection |
| IMPLSRC (`mixSpec`, `Array.foldrM`) | not needed (the IR calls the implementation) | a policy is needed: generate from the specification or require a realization for the implementation |
| csimp targets reached from callers (`List.mapTR.loop`) | needed | not needed if the generator realizes the source definition |

## 5. Candidate safety conditions for export-rooted tree shaking
1. **For code compiled by Lean, tree-shake the IR graph (G_ir), never a kernel graph.** G_ir has the edges
   the C emitter follows **[code]**; G_cs missed 0–8 items per set (1–8 in S3–S6) **[measured, sample]**. If names are
   used, use IR names, not mapped owners (X2) **[measured, 4 items]**.
2. **A kernel graph without `_unsafe_rec` substitution is unsound** (S4 misses 81 of 87) **[measured]**;
   the substitution is mandatory for any kernel-based closure.
3. **`@[csimp]` must be applied at call sites (redirect the callee), and an exported root keeps its own
   body**; adding the edge at the root only adds excess (S1) **[measured, sample of one set (S1)]**. Redirecting was not measured
   **[inference]**.
4. **For another target, take the dependency set to be the kernel+ur closure ∪ the primitives the generator's
   own lowering introduces (condition 5), under a closed classification** **[inference]**. No code for another
   target was generated. Under the pre-registered classes, all 9 MISSING_cs items were M-OTHER; the
   classification closed only after the post-hoc X1/X2 sub-classes were added. Applying "reject if any node is
   unclassified" with the pre-registered classes would reject S3–S6 **[measured, sample]**. On the excess side
   the pre-registered classes did close (E-OTHER = 0; also no unmappable IR names, M-UNMAPPED = 0) **[measured, sample]**.
5. **Every `extern` and `implemented_by` in the closure needs a target realization or a rejection**, and
   the generator must also list the primitives its own lowering introduces (X1 shows Lean's lowering adds
   primitives absent from the kernel term) **[measured for Lean's lowering; inference for a generator]**.
6. **The target compiler/linker is the final check**: the generator's emitted references must be a
   subset of the shaken set plus the realization table, checked mechanically (as this report checks
   G_ir), and an unresolved symbol at target compile time is a closure failure, not a warning
   **[inference]**.
7. Shared closed terms and specialisations cross declaration boundaries (`compress.go` uses
   `Lean.Json.render._closed_0`); Layout must not split such IR decls from their users unless the
   backend re-creates them **[measured existence; consequence is inference]**.

## 6. Not checked
- Init functions and `@[export]` decls (0 in every closure here), `extern` entries other than `standard`.
- The csimp redirect variant; Mathlib or other environments; repeated timing.
- Whether every X1-type lowering is an `extern` in general (5/5 here).
- That reading `declMapExt` this way finds all IR the linker would use (it equals `findEnvDecl` for all decls).
