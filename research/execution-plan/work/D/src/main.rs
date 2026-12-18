#[path = "../../../hand/common/check.rs"]
mod check;
fn main() {
    let a = check::check("D app_a", &mut |xs, k| app_a::normalize_record(xs, k).map(|(_, v)| v));
    let b = check::check("D app_b", &mut |xs, k| app_b::normalize_batch(&[(xs, k)]).pop().unwrap());
    std::process::exit(if a + b == 0 { 0 } else { 1 });
}
