//! `pcal`: command-line PlusCal translator, equivalent to `java pcal.trans`.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = pcal::main_with_args(&args);
    std::process::exit(code);
}
