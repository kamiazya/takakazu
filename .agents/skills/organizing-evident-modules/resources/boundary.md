# Where a result belongs

## Evident or Evidentc

| Evident owns | Evidentc owns |
| --- | --- |
| Target-independent definitions and reference algorithms | Representation selection |
| Mathematical and observational semantics, laws | Compiler IR and checked transformations |
| Contracts and assurance (claims, statuses, requirements) | Target-specific semantics, lowering, code generation |
| Generic representation relations | Compiler-specific witnesses and bridges |

Keep these pairs apart. The first of each pair is Evident's, the second Evidentc's:

- logical shape and indexing, versus storage, layout and ownership;
- a graph as data, versus the compiler's graph IR;
- reactive update semantics, versus execution planning and runtime caching;
- grammar and codec laws, versus parser generation;
- mathematical failure semantics, versus a target's error representation. A failure is defined in Evident, not by how a target reports it.

Preserve scoped guarantees, not only value equality. Where a theorem holds only under stated
assumptions, the assumptions move with it.

## Evident, downstream, or an archived record

Put a definition or proof into Evident only when all of these hold:

1. **It has a consumer.** A concrete consumer uses it or will use it in the same change: Evidentc, a maintained test, or a downstream project.
2. **It is reusable.** It is target-independent and not specific to one application. An application's own mathematics stays downstream (for example a checksum over one product's record layout), even when a general algorithm underneath it belongs in Evident.
3. **No existing library has it.** Lean core, Std, Batteries, Mathlib, CSLib or PhysLean do not already provide it at the needed level. If one does, use it, through an isolated optional dependency if it is heavy.
4. **Its proofs pass the kernel.** They are checked by the kernel alone, with no native evaluation.

A result that fails 1 or 2 is not added. Keep it as an archived record at a pinned commit, with the question, the result, and why it stays out.

Extract a shared abstraction (algebra, numeric, data or relation components) only when two
independent consumers need it. Compare direct reuse, a parameterized law and an explicit
bridge before choosing one.

## New work

Incubate on a branch with a draft pull request, not in a new permanent experiment directory.
Name the destination module and the consumer in the pull request.
