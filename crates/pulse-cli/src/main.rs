#![deny(unsafe_code)]

use std::io::{self, Write};
use std::process::ExitCode;

use pulse_cli::cli::execute_cli;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let stdin = io::stdin();
    match execute_cli(&args, stdin.lock()) {
        Ok(stdout_bytes) => {
            let mut stdout = io::stdout().lock();
            if stdout.write_all(&stdout_bytes).is_err() || stdout.flush().is_err() {
                let _ = writeln!(io::stderr().lock(), "ERR io_failed");
                return ExitCode::from(1);
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            let _ = writeln!(io::stderr().lock(), "ERR {}", err.code());
            ExitCode::from(err.exit_code())
        }
    }
}
