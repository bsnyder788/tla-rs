// mimalloc: TLC allocates many short-lived values; the system allocator on
// macOS is markedly slower for this workload.
#[global_allocator]
static GLOBAL: tlc::MiMalloc = tlc::MiMalloc;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // The main evaluation thread gets the same known stack as the workers
    // (the guard against runaway recursion, `tlc::stack`, relies on it).
    let main = std::thread::Builder::new()
        .name("main".into())
        .stack_size(tlc::stack::EVAL_STACK)
        .spawn(move || tlc::run(&args))
        .expect("failed to start the main TLC thread");
    let code = main.join().unwrap_or(101);
    std::process::exit(code);
}
