"""Check the Lean reference vectors against Python's binascii.crc_hqx.

binascii.crc_hqx(data, crc) is CRC-16 with polynomial 0x1021, no reflection and no final
xor, starting from `crc`; with the start value 0xFFFF it is CRC-16/CCITT-FALSE. It is an
implementation independent of this repository.

Usage: python3 check_vectors.py VECTORS_FILE (lines "magic id crc", decimal). Exit code 0
if every check passed, 1 otherwise.
"""
import binascii
import sys


def crc(data: bytes) -> int:
    return binascii.crc_hqx(data, 0xFFFF)


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    check = crc(b"123456789")
    if check != 0x29B1:
        print(f"crc_hqx check value: {check:#06x}, expected 0x29b1")
        return 1
    print("crc_hqx over b'123456789': 0x29b1 (standard check value)")
    count = 0
    with open(sys.argv[1]) as f:
        for n, line in enumerate(f, 1):
            magic, ident, ref = (int(x) for x in line.split())
            data = (magic & 0xFFFF).to_bytes(2, "big") + ident.to_bytes(4, "big")
            want = crc(data)
            if ref != want:
                print(f"line {n}: magic {magic} id {ident}: Lean reference {ref}, crc_hqx {want}")
                return 1
            count += 1
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 1
    print(f"Lean reference vectors equal to crc_hqx: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
