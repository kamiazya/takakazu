# Records

Records of the placement policy (`docs/placement-policy.md`) applied by hand or by CI: inventories,
assessments and decisions, each pinned to the commit it read. A record states what was
found at that commit; it is not updated when the repository changes, and a later record
supersedes it. Unlike the policy document, a record may say what is open or pending.

| Record | Commit | Contents |
|---|---|---|
| [inventory-64fbd82.md](inventory-64fbd82.md) | `64fbd82` | The experiments, their dependencies and the results they appear to hold |
| [assessments-64fbd82.md](assessments-64fbd82.md) | `64fbd82` | Two assessments by hand, and the criteria they showed to be unclear |
| [baseline-9489730.md](baseline-9489730.md) | `9489730` | The baseline: the assessment of every unit by `lake exe assess`, the dependency closures and what the collection could not read, as CI printed them |
