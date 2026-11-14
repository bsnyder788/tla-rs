//! Print TLC's variable order (`tla_front::java_variable_order`) per file:
//! `<file>\t<v1>,<v2>,...` (or `ERROR`).
fn main() {
    for f in std::env::args().skip(1) {
        let p = std::path::Path::new(&f);
        match tla_front::load(p, &[]) {
            Ok(ms) => println!("{}\t{}", f, tla_front::java_variable_order(&ms).join(",")),
            Err(_) => println!("{}\tERROR", f),
        }
    }
}
