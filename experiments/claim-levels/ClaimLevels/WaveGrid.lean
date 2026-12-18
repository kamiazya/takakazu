import ClaimLevels.Subject

/-!
# wave-grid's claims as data, each with a subject

The 21 claims of the manifest of the experiment wave-grid (`WaveGrid.claims` in its
`Main.lean`, for its shipped parameters, where the Courant condition holds and every
tested claim is tested), copied with their ids and statuses. Evidence and scope are shortened
here; the manifest has them in full. They are copied rather than imported, so that wave-grid
gains no dependent.

The subject of each claim is a reading of its scope and evidence:

* `stability` and `exact_step_coefficients` are about the exact real-number step;
* `reference_matches_python` is about the IR program under round-to-nearest-even, which
  compiled Lean evaluates;
* `program_matches_stencil` is about the IR program over every binary32 interface;
* the AST claims of each target (`*_ast_denotes_model`, `indices_in_range_*`) are about that
  target's AST, over every binary32 interface;
* `rust_output_parses` and `wesl_output_validates` are about the printed text;
* `cpu_matches_reference`, `cpu_gpu_agreement_*` and `gpu_values_other_platforms` are about
  executions.

A bridge claim connects two subjects. It is placed at the subject it leads to:
`*_lowering_exact` at the AST, `*_printer_faithful` at the text, `*_semantics_faithful` at the
execution. `f32_error`, the missing bound between the exact step and the binary32 step, is
placed at `finite:rne`; it is not a link of the table, since no generic link leaves `exact`.
-/

namespace ClaimLevels.WaveGrid

open ClaimLevels

private def c (id : String) (status : Evidentc.Status) (subject : Subject) (evidence scope : String) :
    SubjectClaim :=
  { id, status, evidence, scope, subject }

def claims : List SubjectClaim := [
  c "indices_in_range_rust" .proven (.ast .rust)
    "Evidentc.Ir.Expr.bound_sound, Evidentc.Ir.F32IndexedProgram.toRust?_runWith"
    "every index of the Rust AST of wave_step is below the length of the arrays",
  c "indices_in_range_wesl" .proven (.ast .wgsl)
    "Evidentc.Ir.Expr.bound_sound, Evidentc.Ir.F32IndexedProgram.toWgsl?_runWith"
    "every index of the WGSL AST of wave_step is below the length of the arrays",
  c "rust_lowering_exact" .proven (.ast .rust)
    "Evidentc.Ir.F32IndexedProgram.toRust?_runWith"
    "the Rust AST leaves what the IR program leaves, over every binary32 interface",
  c "wgsl_lowering_exact" .proven (.ast .wgsl)
    "Evidentc.Ir.F32IndexedProgram.toWgsl?_runWith"
    "the WGSL AST leaves what the IR program leaves, over every binary32 interface",
  c "stability" .proven .exact
    "WaveEnergy.energy_step, WaveEnergy.energy_lower, WaveEnergy.energy_bound"
    "energy bound of the exact real-number step; says nothing about the f32 step",
  c "exact_step_coefficients" .proven .exact
    "WaveEnergy.step_coefficients"
    "the exact step solved for the next field",
  c "f32_error" .unknown (.finite .rne)
    "none"
    "no bound on the difference between the f32 step and the exact step",
  c "rust_semantics_faithful" .assumed (.env .rust)
    "Rust reference"
    "Evidentc's Rust semantics agrees with rustc on the emitted subset, round-to-nearest-even",
  c "rust_printer_faithful" .assumed (.text .rust)
    "none"
    "the printed Rust function is the AST that the proofs are about",
  c "wgsl_semantics_faithful" .assumed (.env .wgsl)
    "WGSL specification"
    "Evidentc's WGSL semantics agrees with WGSL on the emitted subset, over some binary32 interface",
  c "wgsl_printer_faithful" .assumed (.text .wgsl)
    "none"
    "the printed WESL function is the AST that the proofs are about",
  c "rust_output_parses" .tested (.text .rust)
    "check.sh, rustc"
    "the emitted Rust file parses and type-checks on the rustc used",
  c "wesl_output_validates" .tested (.text .wgsl)
    "check.sh, naga-cli"
    "the emitted WESL validates with the naga version used",
  c "program_matches_stencil" .proven (.finite .any)
    "WaveGrid.program_runWith"
    "the loop program computes WaveGrid.next, over every binary32 interface",
  c "rust_ast_denotes_model" .proven (.ast .rust)
    "WaveGrid.stepRust_next"
    "the Rust AST leaves WaveGrid.next, over every binary32 interface",
  c "wgsl_ast_denotes_model" .proven (.ast .wgsl)
    "WaveGrid.stepWgsl_next"
    "the WGSL AST leaves WaveGrid.next, over every binary32 interface",
  c "reference_matches_python" .tested (.finite .rne)
    "check_vectors.py"
    "the IR program under round-to-nearest-even equals a Python implementation on the vectors",
  c "cpu_matches_reference" .tested (.env .rust)
    "vectors_cpu.rs"
    "the compiled Rust equals the IR's values on the vectors, one platform",
  c "cpu_gpu_agreement_rust" .tested (.env .rust)
    "tests/gpu-conformance/run-wave.sh"
    "the WGSL on Mesa lavapipe equals the Rust on the CPU on the vectors run",
  c "cpu_gpu_agreement_wesl" .tested (.env .wgsl)
    "tests/gpu-conformance/run-wave.sh"
    "the WGSL on Mesa lavapipe equals the Rust on the CPU on the vectors run",
  c "gpu_values_other_platforms" .unknown (.env .wgsl)
    "none"
    "values on other drivers or GPU hardware are not tested"
  ]

#guard claims.length = 21
#guard (claims.map (·.id)).eraseDups.length = 21
-- How many claims each subject has: 2 exact, 2 finite:rne, 1 finite:any, 6 AST, 4 text and
-- 6 execution.
#guard Subject.all.map (fun σ => (claims.filter (·.subject = σ)).length) =
  [2, 2, 0, 1, 3, 3, 2, 2, 3, 3]

end ClaimLevels.WaveGrid
