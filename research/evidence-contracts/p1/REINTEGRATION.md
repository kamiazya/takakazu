# P1-b: re-integration of the two accepted builds (BUILDER-BASE §7)

Run 2026-12-22, on the full tree of this package at commit `daab6e44`, toolchain `leanprover/lean4:v4.36.0`,
no mathlib. X = design B (`RealizationEvidence.DesignB`), Y = design C′ (`RealizationEvidence.DesignC2`).

## 0. Pre-registration

- Hypothesis [hyp]: each accepted build, with only the mechanical import rewrites of §7, builds in the full tree.
- Prediction: both builds succeed with zero qualification edits and zero other edits; every declaration's axioms
  are a subset of `propext`, `Classical.choice`, `Quot.sound`.
- Refutation: any build error that needs an edit other than an import rewrite or a §7 qualification
  (builder invalidation), or any declaration depending on another axiom (including `sorryAx`).

## 1. Method

- Each `builds/<X>/*.lean.txt` was copied byte for byte into a temporary directory of this package
  (`EvidenceContracts/ReintX/`, `EvidenceContracts/ReintY/`), with `.txt` stripped. The lakefile was not changed.
- Only `import` lines were edited. A `diff` of each copy against its accepted build shows exactly the lines in §2.
- Each design's four modules were built with `lake build EvidenceContracts.Reint<X>.<Mod> ...`.
- A temporary file per design ran `#print axioms` for every theorem, definition and inductive type that the
  build's modules add to the environment. The list was enumerated from the environment (the modules' own
  constants, internal details excluded) and cross-checked against a grep of the sources.
- Then the temporary directories, the temporary files and their build outputs were deleted.

Accepted builds (SHA-256):

```
166af9512a9cea1ff17fce25020f7080379423b22a666eaa33605cf82b57bf13  builds/X/Basic.lean.txt
20059c3ae00abb8fee4d55f5252167e56337f168fecff8d0f8f93acfe29572bc  builds/X/ControlsOwn.lean.txt
d5058fdd67f04a1062aec39a65e8b612732c21fe0261af9ff68f6c931b749479  builds/X/Examples.lean.txt
93a50837f84ca318554618c2edfe62ca5f6db4eaaa7608fde918573df70d6956  builds/X/Mutants.lean.txt
981ff1d9a831e131c18dd227c8db0520339c68e2b485da37aff8c09113849d2f  builds/Y/Basics.lean.txt
2e89bf9d88c9d5dbf0dadac2eed8f3e19f54d72fe158c30ef8bea7d040c15d6a  builds/Y/Controls.lean.txt
1a4a6aab08d8d9f4839c83b3046da2cc37633cced9c3242bae48ddc45bbae123  builds/Y/Examples.lean.txt
66c1966a5e200cef247e487983fcb9e1ca9f4244ce766ce3565f05df5c646552  builds/Y/Mutants.lean.txt
```

## 2. Import rewrites

Neither build imports `P1Design.Own` (or `P1Design.OwnFixtures`) directly; each imports only
`P1Design.OwnAdapter`, so the §7 design-module rewrite had no line to apply to. The design module reaches the
build through `EvidenceContracts.Adapters`, which imports both `DesignB` and `DesignC2`.

| design | file | from | to |
|---|---|---|---|
| X | `Basic.lean` | `import P1Design.OwnAdapter` | `import EvidenceContracts.Adapters` |
| X | `Examples.lean` | `import P1b.Basic` | `import EvidenceContracts.ReintX.Basic` |
| X | `ControlsOwn.lean` | `import P1b.Examples` | `import EvidenceContracts.ReintX.Examples` |
| X | `Mutants.lean` | `import P1b.Examples` | `import EvidenceContracts.ReintX.Examples` |
| Y | `Basics.lean` | `import P1Design.OwnAdapter` | `import EvidenceContracts.Adapters` |
| Y | `Examples.lean` | `import P1b.Basics` | `import EvidenceContracts.ReintY.Basics` |
| Y | `Controls.lean` | `import P1b.Examples` | `import EvidenceContracts.ReintY.Examples` |
| Y | `Mutants.lean` | `import P1b.Controls` | `import EvidenceContracts.ReintY.Controls` |

The `P1b.*` → `EvidenceContracts.Reint<X>.*` rewrites are the module-prefix change of the temporary location.
Other imports (X `Examples.lean`: `import RealizationEvidence.F32`) are unchanged. The namespace
`EvidenceContracts.P1b` is unchanged.

## 3. Qualification edits and other edits

- **Qualification edits: 0** for X, **0** for Y.
- **Other edits: 0** for X, **0** for Y. No builder invalidation.
- Name-capture check [exh, over the stated sets]: X's `Examples.lean` declares `EvidenceContracts.P1b.directB`,
  whose short name equals `RealizationEvidence.directB`, a declaration the prune deleted and the full tree holds.
  No declaration of X refers directly to `RealizationEvidence.directB`, `splitB`, `fixedB`, `fixedWideB`,
  `falseB`, `falseB_not`, `e2aB`, `e2kB`, `e2kB_statement` or `e2bB`, except X's `ControlsOwn` references to
  `fixedB`, `splitB` and `fixedWideB`, which are the declarations the builder received unchanged as the X tree's
  own fixtures (INTEGRATOR-LOG INT-D2). Y refers directly to none of them. No declaration of X refers directly to
  a constant of `RealizationEvidence.DesignC2`, and none of Y to a constant of `RealizationEvidence.DesignB`.
  So no short name of either build silently resolves to a declaration the builder's tree did not hold.

## 4. Build results [compiled]

| design | modules built | result | jobs |
|---|---|---|---|
| X | `Basic`, `Examples`, `ControlsOwn`, `Mutants` | `Build completed successfully` | 105 |
| Y | `Basics`, `Examples`, `Controls`, `Mutants` | `Build completed successfully` | 105 |

In each run only the four temporary modules were compiled; every other job was replayed from the existing
build (no product or package module was rebuilt). The four modules emitted no warning and no error.

## 5. Axioms [proof: `#print axioms`]

Full listings, one line per declaration: `reintegration-axioms-X.txt` (307 lines) and
`reintegration-axioms-Y.txt` (268 lines). "Source-level" counts the declarations written in the sources
(`theorem`, `def`, `abbrev`, `instance`, `inductive`, `structure`; grep count equals the environment count);
the rest are generated by Lean (structure projections, `mk.inj`, `mk.injEq`, `mk.sizeOf_spec`, and similar).

| design | declarations | source-level | `[propext, Classical.choice, Quot.sound]` | `[propext, Quot.sound]` | `[propext]` | none |
|---|---|---|---|---|---|---|
| X, all | 307 | — | 238 | 15 | 33 | 21 |
| X, source-level | 170 | 170 | 118 | 15 | 17 | 20 |
| Y, all | 268 | — | 217 | 3 | 33 | 15 |
| Y, source-level | 144 | 144 | 106 | 3 | 20 | 15 |

Axioms used: `propext`, `Classical.choice`, `Quot.sound` only. **No declaration of either build uses any other
axiom** (no `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, no study axiom).

The prediction of §0 holds; the refutation condition did not occur.

## 6. Cleanup

The temporary directories `EvidenceContracts/ReintX/` and `EvidenceContracts/ReintY/`, their build outputs under
`.lake/build` (only those), and the temporary enumeration and axiom files were deleted. What this step adds to the
repository is this file and the two axiom listings.

## 7. Not checked

- Whether the declarations' `#check` signatures in the full tree equal those in the builder trees (only build
  success and axioms were checked).
- Transitive (indirect) references to the other design through `EvidenceContracts.Adapters`; only direct
  references were checked in §3.
