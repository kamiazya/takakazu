//! The hand-written Rust checker and BFS (bfs_cert.rs) against the vectors of the Lean generator
//! (`generate vectors`).
//!
//! For every case: the verdict of `check` and of `check_core` equal those of the Lean `check` and
//! `checkCore`. For every honest case: the Rust BFS gives the labels of the Lean BFS, and the
//! Rust checker accepts the Rust BFS's certificate. Per control, the number of cases the Rust
//! checker rejected. SHA-256 is first checked on the FIPS 180-4 examples.
//!
//! With `--mutant VARIANT` (skip-parent-edge, skip-edge-inequality, skip-level, skip-digest), the
//! checker leaves out that condition, and the program prints on how many cases its verdict
//! differs from the Lean verdict; it exits 0 when that number is positive (the variant is
//! detected) and 1 otherwise.
//!
//! Usage: vectors_cpu VECTORS_FILE [--mutant VARIANT]. Exit code 0 when there is no mismatch
//! (with --mutant: when there is one), 1 otherwise.

use bfs_cert::{binding_digest, bfs, check, check_core, check_skip, Cert, Graph, Sha256, Skip};
use std::collections::BTreeMap;

fn sha(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    h.hex()
}

fn opt(x: &str) -> Option<u64> {
    if x == "-" { None } else { Some(x.parse().expect("a number or -")) }
}

fn fields<'a>(line: &'a str, tag: &str) -> Vec<&'a str> {
    let mut it = line.split_whitespace();
    assert_eq!(it.next(), Some(tag), "expected a line {tag}");
    it.collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = args.get(1).expect("usage: vectors_cpu VECTORS_FILE [--mutant VARIANT]").clone();
    let mutant = match args.get(2..).unwrap_or(&[]) {
        [] => None,
        [flag, name] if flag == "--mutant" => Some((
            name.clone(),
            match name.as_str() {
                "skip-parent-edge" => Skip::ParentEdge,
                "skip-edge-inequality" => Skip::EdgeInequality,
                "skip-level" => Skip::Level,
                "skip-digest" => Skip::Digest,
                _ => panic!("unknown variant {name}"),
            },
        )),
        _ => panic!("usage: vectors_cpu VECTORS_FILE [--mutant VARIANT]"),
    };
    let known = [
        ("".as_bytes(), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        ("abc".as_bytes(), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        (
            "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".as_bytes(),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
    ];
    for (msg, hex) in known {
        assert_eq!(sha(msg), hex, "SHA-256 of a FIPS 180-4 example");
    }
    println!("SHA-256 examples of FIPS 180-4: {}", known.len());

    let text = std::fs::read_to_string(&path).expect("read the vectors");
    let lines: Vec<&str> = text.lines().collect();
    assert!(lines.len() % 5 == 0 && !lines.is_empty(), "five lines per case");
    let mut cases = 0u64;
    let mut mismatched = 0u64;
    let mut honest = 0u64;
    let mut bfs_equal = 0u64;
    let mut parents_equal = 0u64;
    let mut rust_accepted = 0u64;
    // control -> (cases, rejected by the Rust checker)
    let mut controls: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    for chunk in lines.chunks(5) {
        let head = fields(chunk[0], "case");
        let (id, control) = (head[0], head[2].to_string());
        let (lean, lean_core) = (head[3] == "1", head[4] == "1");
        let gw: Vec<u64> = fields(chunk[1], "graph").iter().map(|x| x.parse().unwrap()).collect();
        let (n, s, m) = (gw[0], gw[1], gw[2] as usize);
        assert_eq!(gw.len(), 3 + 2 * m, "case {id}: edge count");
        let g = Graph { n, edges: (0..m).map(|k| (gw[3 + 2 * k], gw[4 + 2 * k])).collect() };
        let c = Cert {
            dist: fields(chunk[2], "dist").iter().map(|x| opt(x)).collect(),
            parent: fields(chunk[3], "parent").iter().map(|x| opt(x)).collect(),
            digest: fields(chunk[4], "digest")[0].to_string(),
        };
        cases += 1;
        if let Some((_, skip)) = mutant {
            if check_skip(&g, s, &c, skip) != lean {
                mismatched += 1;
            }
            continue;
        }
        let (verdict, core) = (check(&g, s, &c), check_core(&g, s, &c));
        if verdict != lean || core != lean_core {
            mismatched += 1;
            println!("case {id} ({control}): Rust {verdict}/{core}, Lean {lean}/{lean_core}");
        }
        if control == "honest" {
            honest += 1;
            match bfs(&g, s) {
                Some(r) => {
                    if r.dist == c.dist {
                        bfs_equal += 1;
                    } else {
                        println!("case {id}: the Rust BFS labels differ from the Lean BFS");
                    }
                    if r.parent == c.parent {
                        parents_equal += 1;
                    }
                    if check(&g, s, &r) {
                        rust_accepted += 1;
                    } else {
                        println!("case {id}: the Rust checker rejects the Rust BFS");
                    }
                }
                None => println!("case {id}: the Rust BFS refused the graph"),
            }
        } else {
            let e = controls.entry(control).or_insert((0, 0));
            e.0 += 1;
            if !verdict {
                e.1 += 1;
            }
        }
    }
    if let Some((name, _)) = mutant {
        println!("mutant {name}: differs in {mismatched} of {cases} cases");
        std::process::exit(if mismatched > 0 { 0 } else { 1 });
    }
    let example = Graph { n: 5, edges: vec![(0, 1), (0, 2), (1, 3), (2, 3), (3, 3), (1, 3), (4, 0)] };
    println!("binding digest of the example graph: {}", binding_digest(&example, 0));
    println!("cases: {cases}, mismatched verdicts: {mismatched}");
    println!("honest graphs: {honest}, Rust BFS labels equal: {bfs_equal}, parents equal: {parents_equal}, Rust certificates accepted: {rust_accepted}");
    for (k, (total, rejected)) in &controls {
        println!("control {k}: rejected {rejected} of {total}");
    }
    let ok = mismatched == 0
        && bfs_equal == honest
        && rust_accepted == honest
        && controls.iter().all(|(k, (t, r))| k == "empty-graph" || t == r)
        && controls.get("empty-graph").map_or(false, |(t, r)| t == r);
    std::process::exit(if ok { 0 } else { 1 });
}
