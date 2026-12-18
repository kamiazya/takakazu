# Execution plan fixtures (X1)

Research record for #759 (follow-up of #754 and #320). **Not adopted, not for merging.** Nothing here is an Evidentc
feature or carries an Evidentc guarantee: the Rust and WGSL come from research printers and a research generator.

- `REPORT-en.md` (English) and `REPORT.md` (Japanese): pre-registration, method, results, candidates.
- `PREREG.md` is fixed by `PREREG-SHA256.txt` and `PREREG-TIME.txt`.
- `Fixtures/Pipe.lean`: the model. `export.json`, `layouts/`, `plans/`: the inputs.
- `tools/x1gen.py`, `X1/Print.lean`: the generator. `gen/`: its output per fixture. `work/`: the harnesses.
- `out/`: logs and comparison results. Local paths in the logs are replaced by `<workdir>`.

Left out of the commit: `.lake/`, the built harness binaries, the mock `rlib`s and `__pycache__`.

## Not yet done

The GPU path was never run on a device: `gen/B`, `gen/F` and `gen/Bfb` were only type-checked, their WGSL
only validated by naga, and the host code exercised against a CPU test double (which cannot catch a wrong WGSL).
Running `work/B`, `work/F`, `work/Bfb` and the negative control `work/Bwrong` on a real adapter (for example lavapipe)
is the open step for H4.
