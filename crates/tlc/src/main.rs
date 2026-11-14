// mimalloc: TLC allocates many short-lived values; the system allocator on
// macOS is markedly slower for this workload.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = tlc::driver::main_with_args(&args);
    tlc::mp::flush();
    std::process::exit(code);
}
