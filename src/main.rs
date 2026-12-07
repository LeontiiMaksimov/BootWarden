//! BootWarden command line entry point. All logic lives in the library.

#![forbid(unsafe_code)]

fn main() {
    std::process::exit(bootwarden::cli::main());
}
