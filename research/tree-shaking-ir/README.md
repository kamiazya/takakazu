# Runtime dependencies: extracted graphs vs. Lean's compiler IR (M9)

Research record for #754. **Not adopted, not for merging.**

- `REPORT-en.md` (English) and `REPORT.md` (Japanese); `PREREG.md` fixed by `PREREG-SHA256.txt`.
- `tools/IRDump.lean` dumps the final IR references; `tools/compare.py`, `extra.py` and `why.py` compare them with
  graphs from kernel values, the `_unsafe_rec` substitution and `@[csimp]` rewrites.
- `out/`: results. `ir-fx.jsonl.gz` is the IR dump of the fixtures. The full-library dump (`ir-full.jsonl.gz`,
  20 MB) is left out; `tools/IRDump.lean` regenerates it.
