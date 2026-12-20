# Oracle for scale(x) = floor(7x/10)

## Model

`scale(x) = floor(7 * x / 10)` for natural numbers `x`. The oracle computes it
as `(7 * x) // 10` with Python's arbitrary-precision integers, so there is no
overflow or rounding in the reference. The oracle imports only `sys` from the
Python standard library and runs under `python3 -I`.

## The need

- Inputs of the need: every `x` with `0 <= x <= 65535` (65,536 inputs, the
  16-bit unsigned range).
- The implementation under test takes u32 inputs and returns u32 outputs.
- Accuracy levels:
  - `exact`: the output `y` equals `scale(x)`.
  - `within:<d>` (`d` a natural number, decimal): `|y - scale(x)| <= d`.
    `within:0` is the same condition as `exact`.

## Output of the implementation under test

It reads nothing and writes to standard output 65,537 lines, one per
`x = 0, 1, ..., 65536`, in that order. Line number `i` (counting from 0) is
exactly `x y` where `x = i`, `y` is its output, both in decimal, separated by
one ASCII space.

## Verification method

Parsing (all strict):

1. Standard input is read as bytes and must be ASCII. Any non-ASCII byte is a
   format failure of the whole input.
2. Lines are separated by `\n`. One final `\n` after the last line is allowed
   (and expected); without it the last line is still read. `\r`, tabs, blank
   lines, and leading/trailing spaces are not allowed.
3. Each line must consist of exactly two tokens separated by exactly one space.
   A token is a non-empty string of the digits `0`-`9` in canonical form: no
   sign, no leading zero unless the token is `0`. Anything else is a
   non-decimal token and a failure for that line.
4. The line at position `i` must have first token equal to `i` (wrong `x`,
   which also covers wrong order and lines dropped or inserted before it).
5. The second token `y` must satisfy `0 <= y <= 2^32 - 1` (u32).

Failures:

- Missing line: fewer than 65,537 lines. Every position `x` in the need that
  has no line fails.
- Extra line: more than 65,537 lines. This is a format failure (the input as a
  whole fails), even when every input of the need is correct.
- Wrong order / wrong `x`: the line at position `i` does not say `x = i`; that
  position fails.
- Non-decimal token or malformed line: that position fails.
- `y` outside u32: that position fails.
- `y` does not meet the asked accuracy, for `0 <= x <= 65535`: that position
  fails.
- The line at position 65536 must be well-formed, say `x = 65536`, and have
  `y` in u32; if not, it is a format failure.

## The input 65536

65536 is outside the need. Its value is recorded and the report says whether
it equals `scale(65536) = 45875`, but its value never causes a failure. Only
its format (point above) is checked.

## Result and exit codes

- Exit 0: all 65,536 inputs of the need meet the accuracy and the format is
  exact (exactly 65,537 well-formed lines in order, `y` in u32 everywhere).
- Exit 1: otherwise.
- Exit 2: usage error (bad or missing arguments).

## Report format (standard output)

```
<label>: <k> of 65536 inputs of the need meet <accuracy>
<label>: x=65536 y=<y> (scale(65536)=45875, equal|differs) -- outside the need, not judged
```

`<k>` counts positions `x` in `0..65535` whose line is well-formed, says that
`x`, has `y` in u32, and meets the accuracy. `<accuracy>` is printed as
`exact` or `within:<d>`. When the line for 65536 is missing or malformed the
second line says `x=65536 missing or malformed`. Then, for a failure, up to 10
lines `<label>: FAIL ...` describe the first problems (line number, reason),
followed by `<label>: FAIL` or `<label>: PASS` as the last line.

Usage: `python3 -I oracle.py --accuracy exact|within:<d> --name <label> < output.txt`
