"""Check the vectors of the overflow policies against a direct Python implementation.

The implementation below follows the definitions of the policies on integers, not the Lean
model or the generated code: a word w is the u32 value w and the i32 value w - 2^32 when
w >= 2^31. Wrapping reduces the exact sum into the range modulo 2^32, saturating clamps it to
the range, checked is None outside the range, and widening is the exact sum. Results are
words: an i32 as its two's complement bits, a checked result as [value, ok] ([v, 1] or
[0, 0]), a widening result as [lo, hi], the words of the 64-bit two's complement value.

Usage: python3 check_vectors.py VECTORS_FILE (lines "name args... = results...", decimal).
Checks every vector, that every function has vectors, and that the vectors cover what the
policies distinguish: for each checked function a failing and a passing input, for each
saturating function both of its bounds reached by saturation (the upper one only for the
unsigned sums), and a sum whose 64-bit result has each upper word for the widening ones.
Exit code 0 if every check passed, 1 otherwise.
"""
import sys

M32 = (1 << 32) - 1
I32_MIN, I32_MAX = -(1 << 31), (1 << 31) - 1


def s32(w):
    return w - (1 << 32) if w >= 1 << 31 else w


def bits(v):
    return v & M32


def checked(v, lo, hi):
    return [bits(v), 1] if lo <= v <= hi else [0, 0]


def wide(v):
    return [v & M32, (v >> 32) & M32]


def clamp(v, lo, hi):
    return max(lo, min(v, hi))


POLICIES = {
    "u32_wrapping_add": lambda a, b: [(a + b) & M32],
    "u32_saturating_add": lambda a, b: [clamp(a + b, 0, M32)],
    "u32_checked_add": lambda a, b: checked(a + b, 0, M32),
    "u32_widening_add": lambda a, b: wide(a + b),
    "i32_saturating_add": lambda a, b: [bits(clamp(s32(a) + s32(b), I32_MIN, I32_MAX))],
    "i32_checked_add": lambda a, b: checked(s32(a) + s32(b), I32_MIN, I32_MAX),
    "i32_widening_add": lambda a, b: wide(s32(a) + s32(b)),
    "u32_to_i32_saturating": lambda x: [bits(clamp(x, I32_MIN, I32_MAX))],
    "i32_to_u32_saturating": lambda x: [clamp(s32(x), 0, M32)],
    "sign_cast_checked": lambda x: checked(x, I32_MIN, I32_MAX),
    "byte_checked_add": lambda a, b: checked((a & 255) + (b & 255), 0, M32),
    "byte_saturating_add": lambda a, b: [min((a & 255) + (b & 255), 255)],
    "byte_saturating_add_full": lambda a, b: [min((a & 255) + (b & 255), 255)],
}

ARITY = {name: f.__code__.co_argcount for name, f in POLICIES.items()}


def coverage(name, args, out, seen):
    """Record which distinctions of the policy this vector exercises."""
    if name.endswith("checked_add") or name == "sign_cast_checked":
        seen.add((name, "fails" if out[1] == 0 else "passes"))
    if name == "sign_cast_checked":
        # The same function is the checked conversion i32 -> u32: a negative i32 must fail.
        if s32(args[0]) < 0:
            seen.add((name, "negative i32 fails"))
    if name == "u32_saturating_add" and args[0] + args[1] > M32:
        seen.add((name, "upper"))
    if name == "i32_saturating_add":
        v = s32(args[0]) + s32(args[1])
        if v > I32_MAX:
            seen.add((name, "upper"))
        if v < I32_MIN:
            seen.add((name, "lower"))
    if name == "u32_to_i32_saturating" and args[0] > I32_MAX:
        seen.add((name, "upper"))
    if name == "i32_to_u32_saturating" and s32(args[0]) < 0:
        seen.add((name, "lower"))
    if name.startswith("byte_saturating") and (args[0] & 255) + (args[1] & 255) > 255:
        seen.add((name, "upper"))
    if name.endswith("widening_add"):
        seen.add((name, f"hi {out[1]}"))


WANTED = {(n, k) for n in POLICIES if n.endswith("checked_add") or n == "sign_cast_checked"
          for k in ("fails", "passes") if not (n == "byte_checked_add" and k == "fails")} | {
    ("sign_cast_checked", "negative i32 fails"), ("u32_saturating_add", "upper"),
    ("i32_saturating_add", "upper"), ("i32_saturating_add", "lower"),
    ("u32_to_i32_saturating", "upper"), ("i32_to_u32_saturating", "lower"),
    ("byte_saturating_add", "upper"), ("byte_saturating_add_full", "upper"),
    ("u32_widening_add", "hi 0"), ("u32_widening_add", "hi 1"),
    ("i32_widening_add", "hi 0"), ("i32_widening_add", f"hi {M32}")}


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    # Known values: the failures that the Lean theorems u32_checked_fails, i32_checked_fails
    # and cast_checked_fails state.
    known = [("u32_checked_add", (M32, 1), [0, 0]), ("u32_wrapping_add", (M32, 1), [0]),
             ("u32_saturating_add", (M32, 1), [M32]), ("u32_widening_add", (M32, 1), [0, 1]),
             ("i32_checked_add", (0x7FFFFFFF, 1), [0, 0]),
             ("i32_saturating_add", (0x7FFFFFFF, 1), [0x7FFFFFFF]),
             ("i32_saturating_add", (0x80000000, M32), [0x80000000]),
             ("sign_cast_checked", (0x80000000,), [0, 0]), ("sign_cast_checked", (M32,), [0, 0])]
    for name, args, want in known:
        if POLICIES[name](*args) != want:
            print(f"known value {name}{args}: got {POLICIES[name](*args)}, expected {want}")
            return 1
    print(f"known values: {len(known)}")
    count = 0
    seen = set()
    names = set()
    with open(sys.argv[1]) as f:
        for n, line in enumerate(f, 1):
            head, sep, tail = line.partition(" = ")
            fields = head.split()
            if not sep or not fields or fields[0] not in POLICIES:
                print(f"line {n}: expected 'name args = results' with a known name")
                return 1
            name = fields[0]
            args = [int(x) for x in fields[1:]]
            out = [int(x) for x in tail.split()]
            if len(args) != ARITY[name] or any(not 0 <= x <= M32 for x in args + out):
                print(f"line {n}: wrong number of arguments or a value outside u32")
                return 1
            want = POLICIES[name](*args)
            if out != want:
                print(f"line {n}: {name}{tuple(args)}: vector {out}, Python {want}")
                return 1
            coverage(name, args, out, seen)
            names.add(name)
            count += 1
    if names != set(POLICIES):
        print(f"functions without vectors: {sorted(set(POLICIES) - names)}")
        return 1
    if ("byte_checked_add", "fails") in seen:
        print("byte_checked_add failed on a vector, but its check was removed as redundant")
        return 1
    if WANTED - seen:
        print(f"the vectors do not cover: {sorted(map(str, WANTED - seen))}")
        return 1
    print("the vectors cover a failing and a passing input of each checked function, both "
          "saturation bounds, and each upper word of the widening sums")
    print(f"Lean vectors equal to the Python implementation: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
