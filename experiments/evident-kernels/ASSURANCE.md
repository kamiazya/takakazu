# Assurance report: crates/evident-kernels

<!-- Generated from the manifests crates/evident-kernels/manifests/<domain>/<model>.json by `lake exe generate report` of experiments/evident-kernels; do not edit. -->

Each claim of a manifest is a conclusion with one or more independent supports (its own status, evidence and scope, then its `further_supports`). The tables count supports, not claims: a claim with two supports is counted twice. The status of a support is the generator's record of its evidence, not a guarantee; the evidence and the scope of each support are in the manifest.

Target `shared` marks a claim about neither target alone (the model, or an IR that both targets are lowered from). The layers are the steps of the pipeline: `model`, `lowering` (model to IR or target AST), `printing` (AST to text, and what a compiler or validator accepts of it), `linking` (the text combined with other code) and `execution` (what the compiled code computes, and the semantics assumed for it). Every layer of `rust` and `wesl` has a row, so a layer without a claim shows as zeros.

## Claims with a refuted support

A claim with a refuted support meets no requirement, whatever its other supports (`Evident.Verification.Assurance.not_satisfied_of_refuted`).

None.

## `checksum/crc16_ccitt_false`

19 claims, 21 supports.

| Target | Layer | Claims | proven | tested | assumed | unknown | refuted |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| shared | model | 2 | 1 | 1 | 0 | 0 | 0 |
| shared | lowering | 1 | 1 | 0 | 0 | 0 | 0 |
| rust | model | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | lowering | 2 | 2 | 0 | 0 | 0 | 0 |
| rust | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| rust | linking | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | execution | 3 | 0 | 2 | 1 | 0 | 0 |
| wesl | model | 0 | 0 | 0 | 0 | 0 | 0 |
| wesl | lowering | 2 | 2 | 0 | 0 | 0 | 0 |
| wesl | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| wesl | linking | 1 | 0 | 1 | 0 | 0 | 0 |
| wesl | execution | 4 | 0 | 2 | 1 | 1 | 0 |
| total |  | 19 | 6 | 10 | 4 | 1 | 0 |

| Claim | Target | Layer | Supports |
| --- | --- | --- | --- |
| `reference_check_value` | shared | model | proven |
| `program_matches_reference` | shared | lowering | proven |
| `rust_lowering_exact` | rust | lowering | proven |
| `wgsl_lowering_exact` | wesl | lowering | proven |
| `rust_ast_denotes_model` | rust | lowering | proven |
| `wgsl_ast_denotes_model` | wesl | lowering | proven |
| `rust_semantics_faithful` | rust | execution | assumed |
| `rust_printer_faithful` | rust | printing | assumed, tested |
| `wgsl_semantics_faithful` | wesl | execution | assumed |
| `wgsl_printer_faithful` | wesl | printing | assumed, tested |
| `rust_output_parses` | rust | printing | tested |
| `wesl_output_validates` | wesl | printing | tested |
| `wesl_package_links` | wesl | linking | tested |
| `reference_matches_crc_hqx` | shared | model | tested |
| `cpu_matches_reference` | rust | execution | tested |
| `gpu_values` | wesl | execution | tested |
| `gpu_values_other_platforms` | wesl | execution | unknown |
| `rust_tests_detect_mutants` | rust | execution | tested |
| `wesl_tests_detect_mutants` | wesl | execution | tested |

## `image/tile_pattern`

55 claims, 58 supports.

| Target | Layer | Claims | proven | tested | assumed | unknown | refuted |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| shared | model | 5 | 2 | 3 | 0 | 0 | 0 |
| shared | lowering | 15 | 14 | 1 | 0 | 0 | 0 |
| rust | model | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | lowering | 5 | 5 | 0 | 0 | 0 | 0 |
| rust | printing | 4 | 0 | 4 | 1 | 0 | 0 |
| rust | linking | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | execution | 8 | 0 | 6 | 2 | 0 | 0 |
| wesl | model | 0 | 0 | 0 | 0 | 0 | 0 |
| wesl | lowering | 5 | 5 | 0 | 0 | 0 | 0 |
| wesl | printing | 4 | 0 | 4 | 1 | 0 | 0 |
| wesl | linking | 1 | 0 | 1 | 0 | 0 | 0 |
| wesl | execution | 8 | 0 | 5 | 3 | 1 | 0 |
| total |  | 55 | 26 | 24 | 7 | 1 | 0 |

| Claim | Target | Layer | Supports |
| --- | --- | --- | --- |
| `program_checked` | shared | lowering | proven |
| `bounds_sound` | shared | lowering | proven |
| `program_matches_reference_known` | shared | lowering | proven |
| `program_matches_vectors` | shared | lowering | tested |
| `program_matches_reference` | shared | lowering | proven |
| `rust_lowering_exact` | rust | lowering | proven |
| `wgsl_lowering_exact` | wesl | lowering | proven |
| `rust_ast_denotes_program` | rust | lowering | proven |
| `wgsl_ast_denotes_program` | wesl | lowering | proven |
| `little_endian_buffer` | wesl | execution | assumed |
| `rust_semantics_faithful` | rust | execution | assumed |
| `rust_printer_faithful` | rust | printing | assumed, tested |
| `wgsl_semantics_faithful` | wesl | execution | assumed |
| `wgsl_printer_faithful` | wesl | printing | assumed, tested |
| `rust_output_parses` | rust | printing | tested |
| `wesl_output_validates` | wesl | printing | tested |
| `wesl_package_links` | wesl | linking | tested |
| `reference_matches_python` | shared | model | tested |
| `cpu_matches_reference` | rust | execution | tested |
| `cpu_gpu_agreement_rust` | rust | execution | tested |
| `cpu_gpu_agreement_wesl` | wesl | execution | tested, tested |
| `masked_program_checked` | shared | lowering | proven |
| `masked_program_matches_model` | shared | lowering | proven |
| `masked_rust_ast_denotes_model` | rust | lowering | proven |
| `masked_wgsl_ast_denotes_model` | wesl | lowering | proven |
| `masked_all_ones_rust` | rust | lowering | proven |
| `masked_all_ones_wesl` | wesl | lowering | proven |
| `masked_unselected_unchanged` | shared | lowering | proven |
| `masked_known` | shared | lowering | proven |
| `masked_controls_refuted` | shared | lowering | proven |
| `masked_rust_output_parses` | rust | printing | tested |
| `masked_wesl_output_validates` | wesl | printing | tested |
| `masked_reference_matches_python` | shared | model | tested |
| `masked_cpu_matches_reference` | rust | execution | tested |
| `masked_gpu_values` | wesl | execution | tested |
| `pixel_program_checked` | shared | lowering | proven |
| `pixel_program_matches_model` | shared | lowering | proven |
| `pixel_rust_ast_denotes_model` | rust | lowering | proven |
| `pixel_wgsl_ast_denotes_model` | wesl | lowering | proven |
| `pixel_bridge_to_masked_word` | shared | model | proven |
| `pixel_unselected_unchanged` | shared | lowering | proven |
| `pixel_known` | shared | lowering | proven |
| `pixel_controls_refuted` | shared | lowering | proven |
| `pixel_host_reference_loop` | shared | model | proven |
| `pixel_host_iteration_rust` | rust | execution | assumed |
| `pixel_host_iteration_wesl` | wesl | execution | assumed |
| `pixel_rust_output_parses` | rust | printing | tested |
| `pixel_wesl_output_validates` | wesl | printing | tested |
| `pixel_reference_matches_python` | shared | model | tested |
| `pixel_cpu_matches_reference` | rust | execution | tested |
| `pixel_host_loop_matches_word` | rust | execution | tested |
| `pixel_gpu_values` | wesl | execution | tested |
| `gpu_values_other_platforms` | wesl | execution | unknown |
| `rust_tests_detect_mutants` | rust | execution | tested |
| `wesl_tests_detect_mutants` | wesl | execution | tested |

## `random/bounded_u32`

20 claims, 22 supports.

| Target | Layer | Claims | proven | tested | assumed | unknown | refuted |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| shared | model | 3 | 2 | 1 | 0 | 0 | 0 |
| shared | lowering | 1 | 1 | 0 | 0 | 0 | 0 |
| rust | model | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | lowering | 2 | 2 | 0 | 0 | 0 | 0 |
| rust | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| rust | linking | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | execution | 3 | 0 | 2 | 1 | 0 | 0 |
| wesl | model | 0 | 0 | 0 | 0 | 0 | 0 |
| wesl | lowering | 2 | 2 | 0 | 0 | 0 | 0 |
| wesl | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| wesl | linking | 1 | 0 | 1 | 0 | 0 | 0 |
| wesl | execution | 4 | 0 | 2 | 1 | 1 | 0 |
| total |  | 20 | 7 | 10 | 4 | 1 | 0 |

| Claim | Target | Layer | Supports |
| --- | --- | --- | --- |
| `reference_vectors` | shared | model | proven |
| `program_matches_reference` | shared | lowering | proven |
| `accepted_values_uniform` | shared | model | proven |
| `rust_lowering_exact` | rust | lowering | proven |
| `wgsl_lowering_exact` | wesl | lowering | proven |
| `rust_ast_denotes_model` | rust | lowering | proven |
| `wgsl_ast_denotes_model` | wesl | lowering | proven |
| `rust_semantics_faithful` | rust | execution | assumed |
| `rust_printer_faithful` | rust | printing | assumed, tested |
| `wgsl_semantics_faithful` | wesl | execution | assumed |
| `wgsl_printer_faithful` | wesl | printing | assumed, tested |
| `rust_output_parses` | rust | printing | tested |
| `wesl_output_validates` | wesl | printing | tested |
| `wesl_package_links` | wesl | linking | tested |
| `reference_matches_python` | shared | model | tested |
| `cpu_matches_reference` | rust | execution | tested |
| `gpu_values` | wesl | execution | tested |
| `gpu_values_other_platforms` | wesl | execution | unknown |
| `rust_tests_detect_mutants` | rust | execution | tested |
| `wesl_tests_detect_mutants` | wesl | execution | tested |

## `random/chip_word`

20 claims, 22 supports.

| Target | Layer | Claims | proven | tested | assumed | unknown | refuted |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| shared | model | 2 | 1 | 1 | 0 | 0 | 0 |
| shared | lowering | 1 | 1 | 0 | 0 | 0 | 0 |
| rust | model | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | lowering | 2 | 2 | 0 | 0 | 0 | 0 |
| rust | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| rust | linking | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | execution | 3 | 0 | 2 | 1 | 0 | 0 |
| wesl | model | 0 | 0 | 0 | 0 | 0 | 0 |
| wesl | lowering | 2 | 2 | 0 | 0 | 0 | 0 |
| wesl | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| wesl | linking | 1 | 0 | 1 | 0 | 0 | 0 |
| wesl | execution | 5 | 0 | 2 | 2 | 1 | 0 |
| total |  | 20 | 6 | 10 | 5 | 1 | 0 |

| Claim | Target | Layer | Supports |
| --- | --- | --- | --- |
| `reference_vectors` | shared | model | proven |
| `program_matches_reference` | shared | lowering | proven |
| `rust_lowering_exact` | rust | lowering | proven |
| `wgsl_lowering_exact` | wesl | lowering | proven |
| `rust_ast_denotes_model` | rust | lowering | proven |
| `wgsl_ast_denotes_model` | wesl | lowering | proven |
| `rust_semantics_faithful` | rust | execution | assumed |
| `rust_printer_faithful` | rust | printing | assumed, tested |
| `wgsl_semantics_faithful` | wesl | execution | assumed |
| `wgsl_uniform_control_flow` | wesl | execution | assumed |
| `wgsl_printer_faithful` | wesl | printing | assumed, tested |
| `rust_output_parses` | rust | printing | tested |
| `wesl_output_validates` | wesl | printing | tested |
| `wesl_package_links` | wesl | linking | tested |
| `reference_matches_python` | shared | model | tested |
| `cpu_matches_reference` | rust | execution | tested |
| `gpu_values` | wesl | execution | tested |
| `gpu_values_other_platforms` | wesl | execution | unknown |
| `rust_tests_detect_mutants` | rust | execution | tested |
| `wesl_tests_detect_mutants` | wesl | execution | tested |

## `random/xorshift32`

27 claims, 30 supports.

| Target | Layer | Claims | proven | tested | assumed | unknown | refuted |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| shared | model | 5 | 4 | 1 | 0 | 0 | 0 |
| shared | lowering | 1 | 1 | 0 | 0 | 0 | 0 |
| rust | model | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | lowering | 1 | 1 | 0 | 0 | 0 | 0 |
| rust | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| rust | linking | 1 | 0 | 0 | 1 | 0 | 0 |
| rust | execution | 8 | 0 | 7 | 1 | 0 | 0 |
| wesl | model | 0 | 0 | 0 | 0 | 0 | 0 |
| wesl | lowering | 1 | 1 | 0 | 0 | 0 | 0 |
| wesl | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| wesl | linking | 1 | 0 | 1 | 0 | 0 | 0 |
| wesl | execution | 5 | 0 | 2 | 2 | 2 | 0 |
| total |  | 27 | 7 | 15 | 6 | 2 | 0 |

| Claim | Target | Layer | Supports |
| --- | --- | --- | --- |
| `step_injective` | shared | model | proven |
| `zero_fixed` | shared | model | proven |
| `nonzero_preserved` | shared | model | proven |
| `ir_lowering_exact` | shared | lowering | proven |
| `rust_ast_denotes_model` | rust | lowering | proven |
| `rust_semantics_faithful` | rust | execution | assumed |
| `rust_printer_faithful` | rust | printing | assumed, tested |
| `rust_output_parses` | rust | printing | tested |
| `wesl_output_validates` | wesl | printing | tested |
| `wesl_package_links` | wesl | linking | tested |
| `wgsl_ast_denotes_model` | wesl | lowering | proven |
| `wgsl_semantics_faithful` | wesl | execution | assumed |
| `wgsl_printer_faithful` | wesl | printing | assumed, tested |
| `period_full` | rust | execution | tested |
| `cpu_matches_lean` | rust | execution | tested |
| `cpu_step_matches_oracle` | rust | execution | tested |
| `contract_output_nonzero` | shared | model | proven |
| `contract_input_enforced` | rust | linking | assumed |
| `contract_input_wgsl_direct` | wesl | execution | assumed |
| `host_helper_compiles` | rust | execution | tested |
| `generated_code_keeps_nonzero` | rust | execution | tested |
| `oracle_tests_detect_mutants` | rust | execution | tested |
| `mutants_change_only_model_layer` | shared | model | tested |
| `gpu_matches_lean` | wesl | execution | unknown, tested |
| `gpu_values_other_platforms` | wesl | execution | unknown |
| `rust_tests_detect_mutants` | rust | execution | tested |
| `wesl_tests_detect_mutants` | wesl | execution | tested |

## `random/xoshiro128_output`

19 claims, 21 supports.

| Target | Layer | Claims | proven | tested | assumed | unknown | refuted |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| shared | model | 2 | 1 | 1 | 0 | 0 | 0 |
| shared | lowering | 1 | 1 | 0 | 0 | 0 | 0 |
| rust | model | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | lowering | 2 | 2 | 0 | 0 | 0 | 0 |
| rust | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| rust | linking | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | execution | 3 | 0 | 2 | 1 | 0 | 0 |
| wesl | model | 0 | 0 | 0 | 0 | 0 | 0 |
| wesl | lowering | 2 | 2 | 0 | 0 | 0 | 0 |
| wesl | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| wesl | linking | 1 | 0 | 1 | 0 | 0 | 0 |
| wesl | execution | 4 | 0 | 2 | 1 | 1 | 0 |
| total |  | 19 | 6 | 10 | 4 | 1 | 0 |

| Claim | Target | Layer | Supports |
| --- | --- | --- | --- |
| `reference_vectors` | shared | model | proven |
| `program_matches_reference` | shared | lowering | proven |
| `rust_lowering_exact` | rust | lowering | proven |
| `wgsl_lowering_exact` | wesl | lowering | proven |
| `rust_ast_denotes_model` | rust | lowering | proven |
| `wgsl_ast_denotes_model` | wesl | lowering | proven |
| `rust_semantics_faithful` | rust | execution | assumed |
| `rust_printer_faithful` | rust | printing | assumed, tested |
| `wgsl_semantics_faithful` | wesl | execution | assumed |
| `wgsl_printer_faithful` | wesl | printing | assumed, tested |
| `rust_output_parses` | rust | printing | tested |
| `wesl_output_validates` | wesl | printing | tested |
| `wesl_package_links` | wesl | linking | tested |
| `reference_matches_python` | shared | model | tested |
| `cpu_matches_reference` | rust | execution | tested |
| `gpu_values` | wesl | execution | tested |
| `gpu_values_other_platforms` | wesl | execution | unknown |
| `rust_tests_detect_mutants` | rust | execution | tested |
| `wesl_tests_detect_mutants` | wesl | execution | tested |

## `random/xoshiro128_state`

19 claims, 21 supports.

| Target | Layer | Claims | proven | tested | assumed | unknown | refuted |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| shared | model | 2 | 1 | 1 | 0 | 0 | 0 |
| shared | lowering | 1 | 1 | 0 | 0 | 0 | 0 |
| rust | model | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | lowering | 2 | 2 | 0 | 0 | 0 | 0 |
| rust | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| rust | linking | 0 | 0 | 0 | 0 | 0 | 0 |
| rust | execution | 3 | 0 | 2 | 1 | 0 | 0 |
| wesl | model | 0 | 0 | 0 | 0 | 0 | 0 |
| wesl | lowering | 2 | 2 | 0 | 0 | 0 | 0 |
| wesl | printing | 2 | 0 | 2 | 1 | 0 | 0 |
| wesl | linking | 1 | 0 | 1 | 0 | 0 | 0 |
| wesl | execution | 4 | 0 | 2 | 1 | 1 | 0 |
| total |  | 19 | 6 | 10 | 4 | 1 | 0 |

| Claim | Target | Layer | Supports |
| --- | --- | --- | --- |
| `reference_vectors` | shared | model | proven |
| `program_matches_reference` | shared | lowering | proven |
| `rust_lowering_exact` | rust | lowering | proven |
| `wgsl_lowering_exact` | wesl | lowering | proven |
| `rust_ast_denotes_model` | rust | lowering | proven |
| `wgsl_ast_denotes_model` | wesl | lowering | proven |
| `rust_semantics_faithful` | rust | execution | assumed |
| `rust_printer_faithful` | rust | printing | assumed, tested |
| `wgsl_semantics_faithful` | wesl | execution | assumed |
| `wgsl_printer_faithful` | wesl | printing | assumed, tested |
| `rust_output_parses` | rust | printing | tested |
| `wesl_output_validates` | wesl | printing | tested |
| `wesl_package_links` | wesl | linking | tested |
| `reference_matches_python` | shared | model | tested |
| `cpu_matches_reference` | rust | execution | tested |
| `gpu_values` | wesl | execution | tested |
| `gpu_values_other_platforms` | wesl | execution | unknown |
| `rust_tests_detect_mutants` | rust | execution | tested |
| `wesl_tests_detect_mutants` | wesl | execution | tested |
