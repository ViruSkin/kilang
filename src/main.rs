//! Usage: ki [-s STORE_DIR] [OP ...]     (operations are read from stdin when none are given)
mod check;
mod compile;
mod macros;
mod ops;
mod schema;
mod scope;
mod store;
mod tree;
mod verify;

use std::io::Read;

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut path = ".ki".to_string();
    if matches!(args.first().map(|s| &s[..]), Some("-h") | Some("--help")) {
        println!("Usage: ki [-s STORE_DIR] [OP ...]     (operations are read from stdin when none are given)");
        return;
    }
    if matches!(args.first().map(|s| &s[..]), Some("-s") | Some("--store")) && args.len() >= 2 {
        path = args[1].clone();
        args.drain(..2);
    }
    std::panic::set_hook(Box::new(|_| {}));
    let store = match store::Store::new(Some(&path)) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("ki: cannot open the store {}: {}", path, e);
            std::process::exit(2);
        }
    };
    let mut session = ops::Session::new(store);
    let text = if args.is_empty() {
        let mut t = String::new();
        let _ = std::io::stdin().read_to_string(&mut t);
        t
    } else {
        args.join("\n")
    };
    let mut failed = false;
    session.run_script(&text, |r, shown| {
        println!("{}", shown);
        failed = failed || r.head() == Some("rejected");
    });
    std::process::exit(if failed { 1 } else { 0 });
}
