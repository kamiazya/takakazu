| id | build (guards on) | without guards | seed | existing steps | orc lint | orc_* passed / mismatch / exec-failure / compile-failure / evaluator-refusal / checker-refusal / missing | orc_* verdict | phase-1 population verdict | E5 prediction |
|---|---|---|---|---|---|---|---|---|---|
| base | ok | - | 1 | survived | passed | 12963 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | - |
| base | ok | - | 2 | survived | passed | 12907 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | - |
| base | ok | - | 3 | survived | passed | 12937 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | - |
| r01-add-token+noguard | guard-failed(3) | ok, guards off in 4 files | 1 | survived | passed | 12963 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | survives the oracle (f32) |
| r01-add-token+noguard | guard-failed(3) | ok, guards off in 4 files | 2 | survived | passed | 12907 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | survives the oracle (f32) |
| r01-add-token+noguard | guard-failed(3) | ok, guards off in 4 files | 3 | survived | passed | 12937 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | survives the oracle (f32) |
| r02-wrapping-sub-as-add+noguard | guard-failed(1) | ok, guards off in 1 files | 1 | survived | passed | 9777 / 3186 / 0 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r02-wrapping-sub-as-add+noguard | guard-failed(1) | ok, guards off in 1 files | 2 | survived | passed | 9839 / 3068 / 0 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r02-wrapping-sub-as-add+noguard | guard-failed(1) | ok, guards off in 1 files | 3 | survived | passed | 9798 / 3139 / 0 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r03-rotate-right+noguard | guard-failed(1) | ok, guards off in 1 files | 1 | survived | passed | 28 / 12935 / 0 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r03-rotate-right+noguard | guard-failed(1) | ok, guards off in 1 files | 2 | survived | passed | 23 / 12884 / 0 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r03-rotate-right+noguard | guard-failed(1) | ok, guards off in 1 files | 3 | survived | passed | 20 / 12917 / 0 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r04-lit-u64+noguard | guard-failed(10) | ok, guards off in 5 files | 1 | killed (compile) | failed | 0 / 0 / 0 / 12963 / 0 / 0 / 0 | killed | killed | - |
| r05-no-bin-parens+noguard | guard-failed(3) | ok, guards off in 2 files | 1 | killed (compile) | passed | 7851 / 2238 / 2874 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value or an execution failure |
| r05-no-bin-parens+noguard | guard-failed(3) | ok, guards off in 2 files | 2 | killed (compile) | passed | 7986 / 2050 / 2871 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value or an execution failure |
| r05-no-bin-parens+noguard | guard-failed(3) | ok, guards off in 2 files | 3 | killed (compile) | passed | 7952 / 2093 / 2892 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value or an execution failure |
| r06-no-semicolon+noguard | guard-failed(6) | ok, guards off in 2 files | 1 | killed (compile) | failed | 7985 / 0 / 0 / 4978 / 0 / 0 / 0 | killed | killed | - |
| r07-if-branches-swapped+noguard | guard-failed(3) | ok, guards off in 2 files | 1 | survived | passed | 6584 / 3748 / 2631 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r07-if-branches-swapped+noguard | guard-failed(3) | ok, guards off in 2 files | 2 | survived | passed | 6628 / 3750 / 2529 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r07-if-branches-swapped+noguard | guard-failed(3) | ok, guards off in 2 files | 3 | survived | passed | 6577 / 3765 / 2595 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r08-method-args-swapped+noguard | guard-failed(3) | ok, guards off in 5 files | 1 | killed (compile) | failed | 0 / 12264 / 699 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r08-method-args-swapped+noguard | guard-failed(3) | ok, guards off in 5 files | 2 | killed (compile) | failed | 0 / 12219 / 688 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r08-method-args-swapped+noguard | guard-failed(3) | ok, guards off in 5 files | 3 | killed (compile) | failed | 0 / 12254 / 683 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r10-for-inclusive+noguard | guard-failed(2) | ok, guards off in 5 files | 1 | survived | passed | 8904 / 4059 / 0 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r10-for-inclusive+noguard | guard-failed(2) | ok, guards off in 5 files | 2 | survived | passed | 8796 / 4111 / 0 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r10-for-inclusive+noguard | guard-failed(2) | ok, guards off in 5 files | 3 | survived | passed | 8963 / 3974 / 0 / 0 / 0 / 0 / 0 | killed by a wrong value | killed by a wrong value | killed by a wrong value |
| r11-param-separator+noguard | guard-failed(5) | ok, guards off in 4 files | 1 | survived | passed | 12963 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | survives the oracle (equivalent) |
| r11-param-separator+noguard | guard-failed(5) | ok, guards off in 4 files | 2 | survived | passed | 12907 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | survives the oracle (equivalent) |
| r11-param-separator+noguard | guard-failed(5) | ok, guards off in 4 files | 3 | survived | passed | 12937 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | survives the oracle (equivalent) |
| c03-assign-immutable+noguard | guard-failed(2) | ok, guards off in 2 files | 1 | killed (teeth-generator) | passed | 12963 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived (185 evaluator refusals, 0 missing) | a refused orc_* is a checker-refusal outcome, not a kill |
| c03-assign-immutable+noguard | guard-failed(2) | ok, guards off in 2 files | 2 | killed (teeth-generator) | passed | 12907 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived (159 evaluator refusals, 0 missing) | a refused orc_* is a checker-refusal outcome, not a kill |
| c03-assign-immutable+noguard | guard-failed(2) | ok, guards off in 2 files | 3 | killed (teeth-generator) | passed | 12937 / 0 / 0 / 0 / 0 / 0 / 0 | survived | killed (146 evaluator refusals, 0 missing) | a refused orc_* is a checker-refusal outcome, not a kill |
| c04-counter-mutable | ok | - | 1 | survived | passed | 12963 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | survives the oracle (probably equivalent) |
| c04-counter-mutable | ok | - | 2 | survived | passed | 12907 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | survives the oracle (probably equivalent) |
| c04-counter-mutable | ok | - | 3 | survived | passed | 12937 / 0 / 0 / 0 / 0 / 0 / 0 | survived | survived | survives the oracle (probably equivalent) |
