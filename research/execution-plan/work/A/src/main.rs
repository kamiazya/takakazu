#[path = "../../../hand/common/check.rs"]
mod check;
fn main() {
    let bad = check::check("A (cpu)", &mut |xs, k| pipe::normalize(xs, k));
    std::process::exit(if bad == 0 { 0 } else { 1 });
}
