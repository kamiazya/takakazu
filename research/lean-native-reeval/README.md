# Re-evaluating the Lean-native frontend (research record)

Research only; nothing here is part of the product build, and this branch is not meant to be merged.
It re-evaluates the Lean-native frontend study (#689, #692) against newer requirements.

- `PREREG.md` — hypotheses, falsifiers and criteria, frozen before the experiments. Its SHA-256 is in
  `PREREG-SHA256.txt` and was anchored publicly in a comment on #689 before any experiment ran.
- `INVENTORY.md` — what the earlier research established and which conditions changed.
- `f1/` — F1, frontend approaches A, B and C′ on a fixed accept/reject corpus. `f1/REPORT.md` holds the
  verdicts, deviations and the independent review revisions; `f1/tools/reproduce.sh` rebuilds every table.

F2 (binding a model to several realizations), F3 (concrete cases) and F4 (dependency classes and tree
shaking) will be added when their reviews are complete.
