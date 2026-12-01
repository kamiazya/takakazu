# crc16

Generate a CRC-16/CCITT-FALSE kernel over six bytes from a Lean model, as Rust and WESL functions:

```rust
pub fn crc16_ccitt_false_magic_id(magic: u32, id: u32) -> u32
```

The six bytes are the low 16 bits of `magic`, then the 32 bits of `id`, both big-endian. The CRC (polynomial `0x1021`, initial value `0xFFFF`, no reflection, final xor `0`) is returned in the low 16 bits; the high 16 bits are zero.

## Straight-line IR

The kernel is written in a small IR for straight-line programs over several named `u32` variables (`Evidentc.Ir`, in `Evidentc/Ir.lean` of the shared evidentc library, with its lowerings in `Evidentc/Ir/`): parameters, `decl v e` and `assign v e` statements, and a result expression. Expressions are variables, 32-bit literals, `a ^ b`, `a << k` and `a >> k` by constants, the wrapping `a + b` and `a * b`, a rotation by a constant, an unsigned comparison selecting one of two values (`select`), and `a % b` by a divisor proven non-zero. Masking and bit tests are written with shifts. The semantics is `BitVec 32`. This kernel uses `^`, the shifts and literals only.

`Ir.Program.checked` requires every shift amount to be below 32, every rotation amount to be between 1 and 31, the left operand of every shift, rotation, `+` and `*` to read a variable (so that none of them is a WGSL const-expression, and every Rust method call has a `u32` receiver), the divisor of every `%` to be non-zero by `Ir.Expr.nonZero` (CRC-16 has no `%`), every parameter and declared name to be a lower snake case ASCII identifier that is neither a keyword nor a reserved word of Rust or WGSL nor a predeclared WGSL identifier (`Evidentc.Target.validName`), and the value of every declaration and assignment to be one that a later statement or the result may read (`Ir.Program.valuesRead`). The lowerings to the shared Rust and WGSL ASTs (`Evidentc.Rust.U32FnDef`, `Evidentc.Wgsl.U32FnDef`) are checked with it, and proven for every checked program and every list of arguments:

```lean
theorem Ir.Program.toRust_eval (name : String) (p : Ir.Program) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.toRust name).eval args = p.eval args

theorem Ir.Program.toWgsl_eval (name : String) (p : Ir.Program) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.toWgsl name).eval args = p.eval args
```

`Crc16/Kernel.lean` restates these and the checked-lowering theorems as `Crc16.Ir.Program.toRust_eval` and so on, the names that the crate's manifest cites.

## Reference and equivalence

The reference (`Crc16/Model.lean`) is the textbook bitwise loop: xor each byte into the high byte of the register, then eight times shift left and xor the polynomial when the bit shifted out is set. `crc16_check` checks the standard check value `0x29B1` over `"123456789"` by evaluation in the kernel (`decide`).

The IR program `crcProgram` uses the branch-free byte update of the same CRC. `crcProgram_eval` proves that it returns the reference on every input:

```lean
theorem crcProgram_eval (magic id : BitVec 32) :
    crcProgram.eval [magic, id] = some (crcMagicId magic id)
```

Its proof evaluates the program block by block, and uses `bv_decide` for the byte update (`stepU32_eq`, over the 24 bits of a register and a byte) and for the byte extraction (`bytes_eq`). It therefore trusts the Lean compiler through `Lean.ofReduceBool`, as do `crcRust_eval` and `crcWgsl_eval` (`Crc16/Kernel.lean`), which compose it with the lowering theorems. The lowering theorems do not.

Not proven: that the AST semantics agree with rustc and with WGSL implementations on this subset (taken from the Rust reference and the WGSL specification), and that the printers print text that parses back to the same AST.

## Checks

`bash experiments/crc16/check.sh` builds the proofs, prints their axioms (and fails if a lowering theorem uses `Lean.ofReduceBool`), generates `out/crc16.rs`, `out/crc16.wesl` and `out/vectors.txt`, compiles the Rust with rustc and validates the WESL with naga through `scripts/check-generated.sh` (with a shift by 32 that must be rejected), checks the Lean reference vectors against Python's `binascii.crc_hqx`, and runs the compiled Rust function on a fixed vector (bytes `52 4B 00 00 00 01`, CRC `0x1872`) and on the reference vectors. The WESL function is validated, not run. Finally it runs `generate-crate.sh out/crate`, compiles the resulting `src/lib.rs` with rustc and runs its unit test, and checks that `scripts/required-bump` refuses the output with exit code 2, because its manifest has no layer fingerprints.

## Crate

`bash experiments/crc16/generate-crate.sh DIR` writes `src/lib.rs` (`generate rust`, then a unit test for magic `0x524B`, id `1`, CRC `0x1872`), `crc16_ccitt_false.wgsl` (`generate wesl`) and `manifest.json` (`generate manifest`, the claims) into `DIR`. `experiments/evident-kernels/generate-crate.sh` runs it and moves these files into `crates/evident-kernels/` (`checksum::crc16_ccitt_false`); `experiments/evident-kernels/check.sh` fails when the committed crate differs from that output.
