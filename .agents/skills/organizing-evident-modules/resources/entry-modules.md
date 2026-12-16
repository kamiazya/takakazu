# Entry modules

An entry module is `Evident/<Name>.lean`, directly under `Evident/`. It gives a consumer one
short import and short names for a task (for example `Evident.Contract`, `Evident.Assurance`,
`Evident.Random`, `Evident.Checksum`).

## When to create one

Only when a concrete consumer, in this repository or downstream, imports it in the same change.
Do not create entry modules ahead of a consumer, and do not create one for every area.

## What it contains

```lean
-- Evident/Contract.lean
import Evident.Verification.Contract

/-!
# Contracts

Supported names: `Evident.StatePred`, `Evident.Contract` (and `Contract.Sound` through it).
Everything else is reached by its canonical name in `Evident.Verification`.
-/

namespace Evident
export Evident.Verification (StatePred Contract)
end Evident
```

- **Imports** of implementation modules only, never of another entry module.
- **The namespace to export into.** Export into `Evident` when the entry module offers one or
  two names that read on their own (`Evident.Contract`, `Evident.StatePred`). Export into
  `Evident.<Name>` when it offers a vocabulary whose names would be ambiguous at the top
  (`Evident.Assurance.Status`, `Evident.Assurance.check`). Say which in the docstring.
- **A docstring** naming the supported short names.
- **`export` of a curated set:** the main types and the operations a consumer calls. Do not export every theorem. Do not define anything new in an entry module; it holds no definitions or proofs.

## Rules that `tests/library/check.sh` enforces

- **No upward import:** an implementation module (`Evident.<Area>.<...>`) never imports an entry module (`Evident.<Name>`).
- **No import between entry modules:** an entry module imports implementation modules only.
- **The root imports every module of evident:** add both the implementation module and the entry module to `std/Evident.lean`. evidentc is built by the `globs` of its library in `lakefile.toml`, so a module under `Evidentc/` is built and its axioms checked without a root import; import it from `Evidentc.lean` only when it belongs to the public API.
- **Same definitions both ways, and none missing:** add `short => canonical` to the `#exports_are` list in `tests/library/EntryModules.lean` for each name you export. It fails when a short name resolves to another constant, and when an exported name is missing from the list.

## Light entries

An entry module must not pull in a heavy dependency (Mathlib, a large data set) that its
supported names do not need. When one name needs Mathlib, give it its own entry module rather
than adding the import to a light one.
