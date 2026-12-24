"""The result file that the tool has to write for mix3, without its lines `program_sha256` and `tool`: every number is computed
here from the inputs. Stops when the file of the values does not hold the values of mix3.
Arguments: LANGUAGE TEXT REFERENCE INPUTS FOUND."""
import array
import hashlib
import sys

language, text, reference, inputs, found = sys.argv[1:]


def words(path):
    values = array.array("I", open(path, "rb").read())
    if sys.byteorder == "big":
        values.byteswap()
    return values


def digest(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def mix3(a, b, c, shift):
    return ((a ^ (b >> shift)) * 2654435769 - c) % 2**32


given = iter(words(inputs))
rows = list(zip(given, given, given))
values = [mix3(*row, 7) for row in rows]
if list(words(found)) != values:
    sys.exit("found does not hold the values of mix3")
fnv = 0xCBF29CE484222325
for byte in open(found, "rb").read():
    fnv = (fnv ^ byte) * 0x100000001B3 % 2**64
trusted = {"rust": "rustc", "wgsl": "naga, wgpu, the Vulkan driver and its device, rustc"}[language]
print(f"""subject={language}: sha256:{digest(text)}
entry=mix3.exact
environment={dict(rust="rust, Cpu", wgsl="wgsl, Vulkan, Cpu")[language]}
range=a=3..1000,b=0..4294967295,c=7..70000
planned={len(rows)}
samples={len(rows)}
differ=0
control=the function mix3, the first ">> 7u" of the text changed to ">> 8u", the same inputs
control_differ={sum(v != mix3(*row, 8) for v, row in zip(values, rows))}
coverage=sampled
inputs=ends and random rows, {len(rows)} rows with the sha256 {digest(inputs)}
seed=20261223
against=the formula of mix3 in 128-bit integers: 0 of {len(rows)} values differ from it, FNV-1a 64 of the values {fnv:016x}
reference_sha256={digest(reference)}
trusted=that the printer, {trusted} and the CPU are right; other inputs, compilers, drivers and devices: nothing is said of them
end=ok""")
