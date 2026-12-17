| id | build (guards on) | without guards | seed | existing steps | passed | mismatch | exec-failure | compile-failure | evaluator-refusal | missing | oracle verdict | prediction |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| base | ok | - | 1 | survived | 15985 | 0 | 0 | 0 | 0 | 0 | survived | - |
| base | ok | - | 2 | survived | 16009 | 0 | 0 | 0 | 0 | 0 | survived | - |
| base | ok | - | 3 | survived | 15974 | 0 | 0 | 0 | 0 | 0 | survived | - |
| r01-add-token | guard-failed(3) | ok, guards off in 4 files | 1 | survived | 15985 | 0 | 0 | 0 | 0 | 0 | survived | survives (f32, out of scope) |
| r01-add-token | guard-failed(3) | ok, guards off in 4 files | 2 | survived | 16009 | 0 | 0 | 0 | 0 | 0 | survived | survives (f32, out of scope) |
| r01-add-token | guard-failed(3) | ok, guards off in 4 files | 3 | survived | 15974 | 0 | 0 | 0 | 0 | 0 | survived | survives (f32, out of scope) |
| r02-wrapping-sub-as-add | guard-failed(1) | ok, guards off in 1 files | 1 | survived | 15921 | 64 | 0 | 0 | 0 | 0 | killed by a wrong value | killed by a wrong value |
| r02-wrapping-sub-as-add | guard-failed(1) | ok, guards off in 1 files | 2 | survived | 15919 | 90 | 0 | 0 | 0 | 0 | killed by a wrong value | killed by a wrong value |
| r02-wrapping-sub-as-add | guard-failed(1) | ok, guards off in 1 files | 3 | survived | 15881 | 93 | 0 | 0 | 0 | 0 | killed by a wrong value | killed by a wrong value |
| r03-rotate-right | guard-failed(1) | ok, guards off in 1 files | 1 | survived | 15901 | 84 | 0 | 0 | 0 | 0 | killed by a wrong value | killed by a wrong value |
| r03-rotate-right | guard-failed(1) | ok, guards off in 1 files | 2 | survived | 15916 | 93 | 0 | 0 | 0 | 0 | killed by a wrong value | killed by a wrong value |
| r03-rotate-right | guard-failed(1) | ok, guards off in 1 files | 3 | survived | 15915 | 59 | 0 | 0 | 0 | 0 | killed by a wrong value | killed by a wrong value |
| r04-lit-u64 | guard-failed(10) | ok, guards off in 5 files | 1 | killed (compile) | 70 | 0 | 0 | 15915 | 0 | 0 | killed | still killed (as in #697) |
| r05-no-bin-parens | guard-failed(3) | ok, guards off in 2 files | 1 | killed (compile) | 15858 | 80 | 47 | 0 | 0 | 0 | killed by a wrong value | killed (execution failure expected) |
| r05-no-bin-parens | guard-failed(3) | ok, guards off in 2 files | 2 | killed (compile) | 15891 | 78 | 40 | 0 | 0 | 0 | killed by a wrong value | killed (execution failure expected) |
| r05-no-bin-parens | guard-failed(3) | ok, guards off in 2 files | 3 | killed (compile) | 15845 | 98 | 31 | 0 | 0 | 0 | killed by a wrong value | killed (execution failure expected) |
| r06-no-semicolon | guard-failed(6) | ok, guards off in 2 files | 1 | killed (compile) | 10495 | 0 | 0 | 5490 | 0 | 0 | killed | still killed (as in #697) |
| r07-if-branches-swapped | guard-failed(3) | ok, guards off in 2 files | 1 | survived | 15705 | 232 | 48 | 0 | 0 | 0 | killed by a wrong value | killed (execution failure expected) |
| r07-if-branches-swapped | guard-failed(3) | ok, guards off in 2 files | 2 | survived | 15768 | 188 | 53 | 0 | 0 | 0 | killed by a wrong value | killed (execution failure expected) |
| r07-if-branches-swapped | guard-failed(3) | ok, guards off in 2 files | 3 | survived | 15713 | 218 | 43 | 0 | 0 | 0 | killed by a wrong value | killed (execution failure expected) |
| r08-method-args-swapped | guard-failed(3) | ok, guards off in 5 files | 1 | killed (compile) | 15822 | 144 | 19 | 0 | 0 | 0 | killed by a wrong value | killed by a wrong value |
| r08-method-args-swapped | guard-failed(3) | ok, guards off in 5 files | 2 | killed (compile) | 15798 | 179 | 32 | 0 | 0 | 0 | killed by a wrong value | killed by a wrong value |
| r08-method-args-swapped | guard-failed(3) | ok, guards off in 5 files | 3 | killed (compile) | 15825 | 129 | 20 | 0 | 0 | 0 | killed by a wrong value | killed by a wrong value |
| r09-as-f64 | guard-failed(3) | ok, guards off in 2 files | 1 | killed (compile) | 15985 | 0 | 0 | 0 | 0 | 0 | survived | still killed (as in #697) |
| r09-as-f64 | guard-failed(3) | ok, guards off in 2 files | 2 | killed (compile) | 16009 | 0 | 0 | 0 | 0 | 0 | survived | still killed (as in #697) |
| r09-as-f64 | guard-failed(3) | ok, guards off in 2 files | 3 | killed (compile) | 15974 | 0 | 0 | 0 | 0 | 0 | survived | still killed (as in #697) |
| r10-for-inclusive | guard-failed(2) | ok, guards off in 5 files | 1 | survived | 10608 | 5377 | 0 | 0 | 0 | 0 | killed by a wrong value | killed only if a drawn loop body changes a value (not a prediction either way) |
| r10-for-inclusive | guard-failed(2) | ok, guards off in 5 files | 2 | survived | 10814 | 5195 | 0 | 0 | 0 | 0 | killed by a wrong value | killed only if a drawn loop body changes a value (not a prediction either way) |
| r10-for-inclusive | guard-failed(2) | ok, guards off in 5 files | 3 | survived | 10625 | 5349 | 0 | 0 | 0 | 0 | killed by a wrong value | killed only if a drawn loop body changes a value (not a prediction either way) |
| r11-param-separator | guard-failed(5) | ok, guards off in 4 files | 1 | survived | 15985 | 0 | 0 | 0 | 0 | 0 | survived | survives (equivalent control) |
| r11-param-separator | guard-failed(5) | ok, guards off in 4 files | 2 | survived | 16009 | 0 | 0 | 0 | 0 | 0 | survived | survives (equivalent control) |
| r11-param-separator | guard-failed(5) | ok, guards off in 4 files | 3 | survived | 15974 | 0 | 0 | 0 | 0 | 0 | survived | survives (equivalent control) |
| c01-self-assign | guard-failed(1) | ok, guards off in 1 files | 1 | killed (compile) | 15986 | 0 | 0 | 0 | 0 | 0 | survived | unchanged (lint matter) |
| c01-self-assign | guard-failed(1) | ok, guards off in 1 files | 2 | killed (compile) | 16010 | 0 | 0 | 0 | 0 | 0 | survived | unchanged (lint matter) |
| c01-self-assign | guard-failed(1) | ok, guards off in 1 files | 3 | survived | 15974 | 0 | 0 | 0 | 0 | 0 | survived | unchanged (lint matter) |
| c02-live-end | guard-failed(3) | ok, guards off in 1 files | 1 | killed (compile) | 16090 | 0 | 0 | 0 | 0 | 0 | survived | still killed (as in #697) |
| c02-live-end | guard-failed(3) | ok, guards off in 1 files | 2 | killed (compile) | 16089 | 0 | 0 | 0 | 0 | 0 | survived | still killed (as in #697) |
| c02-live-end | guard-failed(3) | ok, guards off in 1 files | 3 | killed (compile) | 16051 | 0 | 0 | 0 | 0 | 0 | survived | still killed (as in #697) |
| c03-assign-immutable | guard-failed(2) | ok, guards off in 2 files | 1 | killed (teeth-generator) | 15985 | 0 | 0 | 0 | 185 | 0 | survived (the run fails on 185 evaluator refusals or missing outcomes) | still killed (as in #697) |
| c03-assign-immutable | guard-failed(2) | ok, guards off in 2 files | 2 | killed (teeth-generator) | 16009 | 0 | 0 | 0 | 159 | 0 | survived (the run fails on 159 evaluator refusals or missing outcomes) | still killed (as in #697) |
| c03-assign-immutable | guard-failed(2) | ok, guards off in 2 files | 3 | killed (teeth-generator) | 15974 | 0 | 0 | 8 | 146 | 0 | killed (8 compile failures; the run also fails on 146 evaluator refusals or missing outcomes) | still killed (as in #697) |
| c04-counter-mutable | ok | - | 1 | survived | 15985 | 0 | 0 | 0 | 0 | 0 | survived | unchanged (probably equivalent) |
| c04-counter-mutable | ok | - | 2 | survived | 16009 | 0 | 0 | 0 | 0 | 0 | survived | unchanged (probably equivalent) |
| c04-counter-mutable | ok | - | 3 | survived | 15974 | 0 | 0 | 0 | 0 | 0 | survived | unchanged (probably equivalent) |
| c05-cmp-lint | guard-failed(2) | ok, guards off in 1 files | 1 | killed (compile) | 15993 | 0 | 0 | 0 | 0 | 0 | survived | still killed (as in #697) |
| c05-cmp-lint | guard-failed(2) | ok, guards off in 1 files | 2 | killed (compile) | 16018 | 0 | 0 | 0 | 0 | 0 | survived | still killed (as in #697) |
| c05-cmp-lint | guard-failed(2) | ok, guards off in 1 files | 3 | killed (compile) | 15994 | 0 | 0 | 0 | 0 | 0 | survived | still killed (as in #697) |
| c06-rem-zero | guard-failed(4) | failed(12 errors, 0 guards), guards off in 1 files | - | not reached | | | | | | | not reached (build) | killed by the proofs before the fuzz |
| c07-keyword-dyn | guard-failed(1) | ok, guards off in 1 files | 1 | survived | 15985 | 0 | 0 | 0 | 0 | 0 | survived | survives (generator gap) |
| c07-keyword-dyn | guard-failed(1) | ok, guards off in 1 files | 2 | survived | 16009 | 0 | 0 | 0 | 0 | 0 | survived | survives (generator gap) |
| c07-keyword-dyn | guard-failed(1) | ok, guards off in 1 files | 3 | survived | 15974 | 0 | 0 | 0 | 0 | 0 | survived | survives (generator gap) |
| l01-sub-as-add | failed(3 errors, 2 guards) | - | - | not reached | | | | | | | not reached (build) | killed by the proofs before the fuzz |
| l02-f32-sub-as-add | failed(4 errors, 3 guards) | - | - | not reached | | | | | | | not reached (build) | killed by the proofs before the fuzz |
