// Checks the generated crc16_ccitt_false_magic_id (crate `crc16`, built from the emitted
// out/crc16.rs) against a fixed vector and against the test vectors computed from the Lean
// reference (`lake exe generate vectors`: lines "magic id crc", decimal).
//
// The fixed vector, CRC-16/CCITT-FALSE over the bytes 52 4B 00 00 00 01 = 0x1872, was
// computed with Python's binascii.crc_hqx(data, 0xFFFF), an implementation independent of
// this repository.
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use crc16::crc16_ccitt_false_magic_id;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let fixed = crc16_ccitt_false_magic_id(0x524B, 0x0000_0001);
    if fixed != 0x1872 {
        println!("fixed vector: magic 0x524B id 0x00000001: got {fixed:#06x}, expected 0x1872");
        exit(1);
    }
    println!("fixed vector: magic 0x524B id 0x00000001 -> 0x1872");

    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let mut count = 0usize;
    for (n, line) in text.lines().enumerate() {
        let fields: Vec<u32> = line
            .split(' ')
            .map(|f| f.parse().unwrap_or_else(|_| {
                eprintln!("line {}: not a u32: {f}", n + 1);
                exit(2);
            }))
            .collect();
        if fields.len() != 3 {
            eprintln!("line {}: expected 3 fields", n + 1);
            exit(2);
        }
        let got = crc16_ccitt_false_magic_id(fields[0], fields[1]);
        if got != fields[2] {
            println!("line {}: magic {} id {}: got {got}, reference {}", n + 1, fields[0], fields[1], fields[2]);
            exit(1);
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("reference vectors matched: {count}");
}
