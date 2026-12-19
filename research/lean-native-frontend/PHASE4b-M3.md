# Phase 4b, M3: one claim from a requirement to a Rust function (pre-registration)

Written after `phase4/RESULTS-M3.md` (`6078cf6`) and before any 4b code. It targets the first
remaining obstacle recorded there: the choice returns a classical tag, no theorem links the tag
to `r2Program`/`r3Program`, refusal does not reach the IR, and IR → Rust AST is not applied.
Results go to `phase4/RESULTS-M3b.md`; this file is not changed after the run starts. The same
limits as `PHASE4-M3.md` apply (research branch only; no IR construct, target, public API or
dependency; no `sorry`, `native_decide`, `bv_decide`, `grind`; axioms pinned; independent review
before reporting).

## Questions and expectations

| # | Question | Expected | Evidence kind |
| --- | --- | --- | --- |
| Q8 | A computable choice: given a requirement as input bounds (bit widths for the four inputs, so that Q7's lemmas apply), returns R2's `Ir.Program`, R3's `Ir.ArrayProgram`, or a refusal, without classical choice | yes, for the widths covered by Q7 (inputs ≤ 30 bits → one word, ≤ 62 bits → two words, else refusal) | `#eval`/`decide` on the choice; `#print axioms` shows no `Classical.choice` in the choice itself |
| Q9 | One theorem per outcome: if the choice returns a program, that program's `eval` on the encoded inputs reads back as `sum4` for every input within the bounds | yes | Proved |
| Q10 | The same theorem through the existing lowering: `toRust?` of the chosen program succeeds and the Rust AST evaluates to the same words (`Ir.Program.toRust?_eval`, `Ir.ArrayProgram.toRust?_eval`) | yes | Proved, using the existing theorems only |
| Q11 | Refusal: for bounds outside Q7's lemmas the choice refuses, and the refusal is a value of the result type, not a missing case | yes | Proved (by the definition) and pinned |
| Q12 | The Q6 run repeated on the program the choice returns, for one bound of each outcome | 114/114 or the same set as Q6 | Measured |

## Stop rules

- About 150 new lines; stop past 250.
- If Q10 needs a hypothesis that the existing lowering theorems do not give, stop and record it as
  the obstacle.
- Printed text → rustc stays measured only; it is not claimed as proved.
