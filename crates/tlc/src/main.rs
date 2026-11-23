// mimalloc: TLC allocates many short-lived values; the system allocator on
// macOS is markedly slower for this workload.
#[global_allocator]
static GLOBAL: tlc::MiMalloc = tlc::MiMalloc;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(tlc::run(&args));
}
