# P1-b: the builder base and the builder worktrees

Written 2026-12-22T09:05Z, before any P1 build. For the integrator only; neither builder reads this file. It
implements `PREREG-P1-AMEND.md` §9 ("each runs in its own worktree, made from a builder-base commit that holds
only the product, P0's core modules, the spec and its own design file") under deviation P1D1 of
`P1-BRANCH.md`.

## 1. Why a neutral base is needed

P0's core imports one design transitively: `EvidenceContracts.Core` → `RealizationEvidence.Accuracy` →
`RealizationEvidence.F32` → `RealizationEvidence.DesignB`. `EvidenceContracts.Schemes` imports
`RealizationEvidence.Properties` → `RealizationEvidence.Fixtures`, which imports `DesignB`, `DesignC` and
`DesignD`. A tree holding P0's core unchanged therefore holds design B. `DesignC2` is reached only from
`EvidenceContracts.Adapters` and `RealizationEvidence.lean`.

The core uses no declaration of a design (P0's H5). The only declarations of these modules that P0's core,
schemes, fixtures and controls use are:

- from `Accuracy`: `Reference`, `UlpUnit`, `Distance`, `Specials`, `Encoding`;
- from `F32`: `envFloat32`;
- from `RealizationEvidence.Fixtures`: `fixedSubject`, `splitSubject`, `directSubject`, `refuted_93624`,
  `fixedWide_realizes`, and the claim and ask helpers;
- from `Properties`: `accuracyTag`, `contractId`;
- from `Common`: `Ask`, `adopts`, `adopts_one`, `rangeOf`, `proven_le`.

None of them names a design's type.

## 2. The neutral base (one tree, the same for both builders)

**Where.** A fresh directory outside every existing clone and worktree, holding a fresh repository made with
`git init` and one commit. It is not a `git worktree` of the main repository, so it shares no object store and
has no history to read.

**What it holds.**

1. The product tree at main `fee578ce`, with `research/` removed entirely.
2. A Lake package `research/p1b/` holding:
   - `RealizationEvidence/Common.lean`: unchanged.
   - `RealizationEvidence/Accuracy.lean`: unchanged.
   - `RealizationEvidence/F32.lean`: pruned (§3).
   - `RealizationEvidence/Fixtures.lean`: pruned (§3).
   - `RealizationEvidence/Properties.lean`: pruned (§3).
   - `EvidenceContracts/Core.lean`, `Schemes.lean`, `Fixtures.lean`, `Controls.lean`: unchanged, taken from
     P0's accepted commit. That is `1e436f8` as of this file, or its re-reviewed successor; record the commit used.
   - `P1Design/Own.lean` and `P1Design/OwnAdapter.lean`: per builder (§4).
   - `P1b/`: empty; the builder's output goes here.
   - `SPEC.md` (a copy of `p1/SPEC.md`) and `PROMPT.md` (a copy of that builder's prompt).
   - a lakefile whose libraries are exactly `RealizationEvidence`, `EvidenceContracts`, `P1Design` and `P1b`, on
     the product's toolchain.

**What it never holds.**

- `DesignB.lean`, `DesignC.lean`, `DesignC2.lean`, `DesignD.lean`, except the builder's own design as
  `P1Design/Own.lean`;
- `RealizationEvidence/Examples.lean`, `ExamplesC2.lean`, `Small.lean`, `Main.lean`, `records/`, and the
  previous study's `README.md` and `INVENTORY.md`;
- `EvidenceContracts/Adapters.lean` (it names both designs) and `EvidenceContracts/ValuedS2.lean`;
- `EvidenceContracts.lean`, `RealizationEvidence.lean`, `Axioms.lean`, `NegAxiom.lean`, `check.sh`;
- `README-P0.md`, every `PREREG*.md`, and every file of `p1/` other than `SPEC.md` and the builder's own prompt;
- the other builder's tree.

## 3. The prune: deletion only

The three pruned modules are changed only by deleting whole declarations and by re-pointing their `import` lines
from a design module to `RealizationEvidence.Common`, which every design module itself imports. So the product
modules in scope are unchanged. No declaration is added and no kept declaration is edited.

**Rule.** Delete every declaration whose statement or body names an identifier declared in a design module, or
a declaration already deleted. Repeat until nothing changes. Delete a module docstring only if it names a design.

What the rule deletes, predicted [code]:

- `F32`: `e2aB`, `e2kB`, `e2kB_statement`, `e2bB` and the theorems stated over them;
- `RealizationEvidence.Fixtures`: `splitB`, `directB`, `fixedB`, `fixedWideB`, `falseB`, `falseB_not`;
- `Properties`: every declaration over `Adopted`, `AdoptedD`, `Impl`, `Link`, `Assured` or a deleted fixture. The
  `Ask`-level declarations are kept only if the rule keeps them.

## 4. The per-builder files

- `P1Design/Own.lean`: byte-identical to that builder's design file (`DesignB.lean` or `DesignC2.lean` of the
  previous study, as copied in P0), except that its module path is neutral. Its namespace is unchanged.
- `P1Design/OwnAdapter.lean`: that design's half of `EvidenceContracts/Adapters.lean`, by deletion only. Its
  imports are `EvidenceContracts.Controls` and `P1Design.Own`. The other design's section, `adapters_agree`, the
  other design's restated controls and helpers, and the module docstring are deleted.

## 5. Acceptance, before either builder starts

The integrator records each of these, with the commit of the base:

1. The base builds, once per builder tree.
2. **Same statements.** For every declaration kept from P0 (`Core`, `Schemes`, `Fixtures`, `Controls`) and from
   the pruned modules, the `#check` signature and the `#print axioms` output in the base equal those in P0's full
   tree. The diff must be empty.
3. **No other design.** Grep each builder tree for the other design's tokens. For the B tree: `Impl'`,
   `Contract'`, `Link'`, `Assured'`, `LinkE`, `reqOfLink`, `implOf'`, `DesignC2`. For the C′ tree:
   `CandidateRealization`, `Adopted`, `CFit`, `toCandidate`, `reqOfCandidate`, `fixedB`, `DesignB`. For both:
   `DesignC`, `DesignD`, `8884eb3`, `C′`, `realization-evidence`. Every count must be 0, with one exception. (P0's
   id-scheme labels `B-prev`, `B-full` and `B-full′` in `Schemes.lean` and `Controls.lean` name id schemes, not
   designs, and are not searched for.) `realization-evidence` is allowed exactly 3 times: in the docstrings of `Schemes.lean` (twice) and
   `Fixtures.lean` (once), which since P0's D17 name the earlier study's directory by its path. That directory is
   absent from the tree.
4. The two trees differ only in `P1Design/` and `PROMPT.md`.

If any step fails, the base is corrected by the same deletion rule and re-accepted. This is not a builder
invalidation.

## 6. Running the builders

- Both builders are launched concurrently, each as a fresh-context agent whose working directory is its own
  tree.
- Neither is given a path outside its tree, network access, web search or GitHub access. The branch holding
  `PREREG-P1.md` is public, and it names both designs.
- The read audit of `PREREG-P1-AMEND.md` §9 applies. Its identifier list for each builder is the other design's
  list from §5.3. It also covers network and web tool calls, and any tool call whose path argument contains
  `realization-evidence`.

## 7. Re-integration, after the build

- Each builder's `P1b/` is copied into the full repository tree. Its `import P1Design.Own` and
  `import P1Design.OwnAdapter` are rewritten mechanically to the real module names: the design module, and
  `EvidenceContracts.Adapters`, whose declarations are a superset of `OwnAdapter`'s with the same names.
- The copy must build there.
- A name clash with a declaration that the prune had deleted is resolved by qualifying the name. Each such edit is
  recorded and is not counted in any measure.
- Any other edit needed to build is a builder invalidation (`PREREG-P1-AMEND.md` §9).
