//! Dump SANY's syntax tree as built by `formatter::st` for each file given
//! (the format of the Java `DumpST` helper), for differential testing.
fn main() {
    for a in std::env::args().skip(1) {
        let src = match std::fs::read(&a) {
            Ok(b) => String::from_utf8_lossy(&b).into_owned(),
            Err(e) => {
                println!("=== {}\nERROR {}", a, e);
                continue;
            }
        };
        match formatter::st::parse(&src) {
            Ok(t) => print!("=== {}\n{}", a, t.dump()),
            Err(e) => println!("=== {}\nERROR {}", a, e),
        }
    }
}
