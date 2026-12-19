// Q6: run the printed functions on the vectors and compare with the words that the IR's eval gave.
include!("out/sum4.rs");

fn main() {
    let path = std::env::args().nth(1).expect("usage: harness VECTORS");
    let text = std::fs::read_to_string(path).expect("read vectors");
    let (mut pass, mut fail) = (0, 0);
    for line in text.lines().filter(|l| !l.starts_with('#') && !l.is_empty()) {
        let t: Vec<&str> = line.split_whitespace().collect();
        let w: Vec<u32> = t[2..].iter().map(|s| u32::from_str_radix(s, 16).expect("hex")).collect();
        let (got, want): (Vec<u32>, &[u32]) = match (t[0], w.len()) {
            ("r2", 5) => (vec![sum4_r2(w[0], w[1], w[2], w[3])], &w[4..]),
            ("r3", 10) => (sum4_r3(w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]).to_vec(), &w[8..]),
            _ => panic!("malformed line: {line}"),
        };
        if got == want {
            pass += 1;
        } else {
            fail += 1;
            println!("FAIL {line} got {got:08x?}");
        }
    }
    println!("pass {pass} fail {fail}");
    std::process::exit(if fail == 0 && pass > 0 { 0 } else { 1 });
}
