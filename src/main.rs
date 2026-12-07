#![forbid(unsafe_code)]

fn main() {
    // The command line interface is added by a later commit of this series.
    eprintln!("bootwarden: no interface in this build");
    std::process::exit(2);
}
