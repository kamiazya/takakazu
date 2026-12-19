"""Write the mutant patches of the ir-fuzz detection-power study.

Usage: python3 -I make-mutants.py TREE OUT_DIR

TREE is a git checkout of the base revision with a clean working tree (the study's scratch
copy); each mutant is one exact text substitution, which must match exactly once. The patch
is `git diff` of the substitution, written to OUT_DIR/<id>.patch, and the tree is restored.
The patches in mutants/ were written by this script; run.sh only applies them.
"""

import subprocess
import sys
from pathlib import Path

R = "Evidentc/Target/Rust.lean"
W = "Evidentc/Target/Wgsl.lean"
IR = "Evidentc/Ir.lean"
ID = "Evidentc/Target/Identifier.lean"
RL = "Evidentc/Ir/RustLower.lean"

# (id, class, file, old, new, intent)
MUTANTS = [
    # Rust printer
    ("r01-add-token", "printer-semantic", R,
     '  | .add => "+"\n  | .sub => "-"', '  | .add => "-"\n  | .sub => "-"',
     "Rust `+` printed as `-` (f32 addition)"),
    ("r02-wrapping-sub-as-add", "printer-semantic", R,
     '| .wrappingSub => "wrapping_sub"', '| .wrappingSub => "wrapping_add"',
     "Rust wrapping_sub printed as wrapping_add"),
    ("r03-rotate-right", "printer-semantic", R,
     '| .rotateLeft => "rotate_left"', '| .rotateLeft => "rotate_right"',
     "Rust rotate_left printed as rotate_right"),
    ("r04-lit-u64", "printer-type", R,
     '| .lit n => fill litTemplate [("digits", toString n), ("suffix", Ty.u32.token)]',
     '| .lit n => fill litTemplate [("digits", toString n), ("suffix", "u64")]',
     "Rust u32 literals printed with suffix u64 (wrong integer width)"),
    ("r05-no-bin-parens", "printer-precedence", R,
     '      | .bin .. | .ifElse .. | .asU32 .. => fill parenTemplate [("expr", s)]',
     '      | .ifElse .. | .asU32 .. => fill parenTemplate [("expr", s)]',
     "Rust binary operands that are binary operations lose their parentheses"),
    ("r06-no-semicolon", "printer-syntax", R,
     'def letMutTemplate : String := "let mut $name = $init;"',
     'def letMutTemplate : String := "let mut $name = $init"',
     "Rust `let mut` without its semicolon (blatant control)"),
    ("r07-if-branches-swapped", "printer-semantic", R,
     '"if $lhs $op $rhs { $if_true } else { $if_false }"',
     '"if $lhs $op $rhs { $if_false } else { $if_true }"',
     "Rust if/else branches swapped"),
    ("r08-method-args-swapped", "printer-semantic", R,
     'def methodTemplate : String := "$receiver.$method($arg)"',
     'def methodTemplate : String := "$arg.$method($receiver)"',
     "Rust method receiver and argument swapped"),
    ("r09-as-f64", "printer-type", R,
     'def asF32Template : String := "$expr as f32"',
     'def asF32Template : String := "$expr as f64"',
     "Rust `as f32` printed as `as f64` (wrong float width)"),
    ("r10-for-inclusive", "printer-semantic", R,
     'def forTemplate : String := "for $var in 0..$count$count_type {"',
     'def forTemplate : String := "for $var in 0..=$count$count_type {"',
     "Rust loop range inclusive (one iteration too many)"),
    ("r11-param-separator", "equivalent", R,
     'def paramSeparator : String := ", "',
     'def paramSeparator : String := ","',
     "Rust parameters separated by `,` without a space (equivalent text)"),
    # WGSL printer
    ("w01-shr-as-shl", "printer-semantic", W,
     '  | .shr => ">>"', '  | .shr => "<<"',
     "WGSL `>>` printed as `<<`"),
    ("w02-select-swapped", "printer-semantic", W,
     '"select($if_false, $if_true, $lhs $op $rhs)"',
     '"select($if_true, $if_false, $lhs $op $rhs)"',
     "WGSL select arguments swapped"),
    ("w03-lit-i", "printer-type", W,
     '  | .u32 => "u"\n  | .f32 => "f"', '  | .u32 => "i"\n  | .f32 => "f"',
     "WGSL u32 literal suffix `u` printed as `i` (wrong signedness)"),
    ("w04-for-le", "printer-semantic", W,
     '$var < $count; $var++', '$var <= $count; $var++',
     "WGSL loop condition `<=` (one iteration too many)"),
    ("w05-no-bin-parens", "printer-precedence", W,
     '      | .bin .. => fill parenTemplate [("expr", s)]\n      | _ => s\n    fill binTemplate',
     '      | _ => s\n    fill binTemplate',
     "WGSL binary operands that are binary operations lose their parentheses"),
    ("w06-neg-no-parens", "printer-syntax", W,
     '      | .bin .. | .neg .. => fill parenTemplate [("expr", a.print)]',
     '      | .bin .. => fill parenTemplate [("expr", a.print)]',
     "WGSL `-(-x)` printed as `--x` (the decrement token)"),
    ("w07-inverse-sqrt", "printer-semantic", W,
     'def sqrtTemplate : String := "sqrt($expr)"',
     'def sqrtTemplate : String := "inverseSqrt($expr)"',
     "WGSL sqrt printed as inverseSqrt"),
    ("w08-f32-suffix", "equivalent", W,
     '  | .u32 => "u"\n  | .f32 => "f"', '  | .u32 => "u"\n  | .f32 => "h"',
     "WGSL f32 literal suffix changed; the printer never uses it (equivalent: dead code)"),
    # Checker (text-only rules)
    ("c01-self-assign", "checker-accept", IR,
     '  | .assign m e => after m && e != .var m', '  | .assign m e => after m',
     "check accepts `x = x` (rustc self_assignment lint)"),
    ("c02-live-end", "checker-accept", IR,
     '  | [] => k\n  | s :: ss => s.live n (live n k ss)',
     '  | [] => true\n  | s :: ss => s.live n (live n k ss)',
     "check treats every value as read at the end of a block (unread values accepted)"),
    ("c03-assign-immutable", "checker-accept", IR,
     '  | .assign n e => muts.contains n && e.within vars',
     '  | .assign n e => e.within vars',
     "check accepts assignment to any name (parameter, counter, unbound)"),
    ("c04-counter-mutable", "checker-accept", IR,
     'inScope (i :: vars) (muts.filter (· != i)) (fun _ => true) body',
     'inScope (i :: vars) muts (fun _ => true) body',
     "check lets a loop counter that shadows a mutable variable be assigned"),
    ("c05-cmp-lint", "checker-accept", IR,
     '!(op == .lt && (b == .lit 0 || a == .lit 0xFFFFFFFF))', 'true',
     "check accepts `a < 0` and `0xFFFFFFFF < b` (rustc unused_comparisons)"),
    ("c06-rem-zero", "checker-accept", IR,
     '  | .rem a b => b.nonZero && a.checked && b.checked',
     '  | .rem a b => a.checked && b.checked',
     "check accepts `%` by a possibly zero divisor (a rule the lowering proofs use)"),
    ("c07-keyword-dyn", "checker-accept", ID,
     '"crate", "dyn", "else"', '"crate", "dyx", "else"',
     "Rust keyword `dyn` dropped from the reserved names (accepted as a name)"),
    # Lowering
    ("l01-sub-as-add", "lowering-semantic", RL,
     '  | .sub a b => .method .wrappingSub a.toRust b.toRust',
     '  | .sub a b => .method .wrappingAdd a.toRust b.toRust',
     "u32 `-` lowered to wrapping_add"),
    ("l02-f32-sub-as-add", "lowering-semantic", RL,
     '  | .sub a b => .bin .sub (.paren a.toRust) (.paren b.toRust)',
     '  | .sub a b => .bin .add (.paren a.toRust) (.paren b.toRust)',
     "f32 `-` lowered to `+`"),
]


def main() -> None:
    tree, out = Path(sys.argv[1]), Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    rows = []
    for mid, cls, rel, old, new, intent in MUTANTS:
        path = tree / rel
        text = path.read_text()
        n = text.count(old)
        if n != 1:
            sys.exit(f"{mid}: {n} matches of the substitution in {rel}")
        path.write_text(text.replace(old, new))
        diff = subprocess.run(["git", "-C", str(tree), "diff", "--", rel],
                              check=True, capture_output=True, text=True).stdout
        subprocess.run(["git", "-C", str(tree), "checkout", "--", rel], check=True)
        (out / f"{mid}.patch").write_text(diff)
        rows.append(f"{mid}\t{cls}\t{rel}\t{intent}")
    (out / "index.tsv").write_text("id\tclass\tfile\tintent\n" + "\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
