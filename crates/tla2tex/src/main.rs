//! Standalone binary: `tla2tex [TeX] args...` runs `tla2tex.TLA`, or
//! `tla2tex.TeX` when the first argument is `TeX` / `tla2tex.TeX`.
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = match args.first().map(String::as_str) {
        Some("TeX" | "tla2tex.TeX") => tla2tex::tex::main_with_args(&args[1..]),
        Some("TLA" | "tla2tex.TLA") => tla2tex::tla::main_with_args(&args[1..]),
        _ => tla2tex::tla::main_with_args(&args),
    };
    std::process::exit(code);
}
