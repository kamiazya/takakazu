# Layout and names

## Hybrid layout

- **Entry modules** sit at the top: `Evident.<Name>`, one file `Evident/<Name>.lean`. They are short and task-oriented.
- **Implementation modules** sit below, one level or more: `Evident.<Area>.<...>`. Canonical definitions and their proofs live here.

Candidate areas, used only when there is content for them:

| Responsibility | Implementation area |
| --- | --- |
| Contracts and evidence | `Evident.Verification` (Contract, Assurance, Certificate) |
| Number formats and their arithmetic | `Evident.Numerics` (Binary32) |
| Mathematical building blocks | `Evident.Math` (Types, Algebra, Numeric, ...), `Evident.Data` (Array, Sequence, Shape, Tensor, Graph, Stream) |
| Computation composition | `Evident.Computation` (Relation, State, Dataflow, Outcome), `Evident.Language` (Grammar, Automata, Parser) |
| Domain assets | `Evident.Algorithms` (Random, Scan, Sort, Search), `Evident.Coding` (Checksum, ErrorCorrection, Codec), `Evident.Signal`, `Evident.Image` |

Choose the area by what the main definition is about, not by who uses it first: a relation
between two representations is `Evident.Computation` (Relation), a law about numbers is
`Evident.Math`. When two areas fit, name the choice and the alternative in the pull request.

Do not create `Std`, `Models`, `Core`, `Foundations` or `Domains` directories. Do not create an
empty module or a directory that only holds the future.

## Declaration names follow the module

A declaration's canonical name is its implementation module's namespace. When a module's main
type has the module's last name, the type takes the module path, and the module's other
declarations sit in the parent namespace:

| Module | Declarations |
| --- | --- |
| `Evident.Verification.Assurance` | `Evident.Verification.Assurance.Status`, `...Assurance.check`, `...Assurance.check_met_iff` |
| `Evident.Verification.Contract` | `Evident.Verification.Contract` (the structure), `Evident.Verification.Contract.Sound`, `Evident.Verification.StatePred` |
| `Evident.Algorithms.Random.Xorshift32` | `Evident.Algorithms.Random.Xorshift32.step`, `...Xorshift32.step_eq` |

Keep a definition and the proofs about it in the same module. Split a module when it holds two
responsibilities, not because of its length.

## Import paths are not encapsulation

Module import paths, declaration namespaces and the names a consumer sees are three separate
choices. Importing through an entry module hides nothing: every declaration of the imported
implementation modules stays reachable by its canonical name. Document in the entry module
which names are supported for consumers.
