//! Usage:
//!   ki run FILE [ARG...]        check the definitions of FILE and run its main
//!   ki build FILE [-o OUT]      check FILE and build an executable from its main (needs a C compiler, cc)
//!   ki check FILE               check FILE and print the reports
//!   ki hash FILE                check FILE and print the name and the hash in the store of each definition
//!   ki [-s STORE_DIR] [OP ...]  operations on a store (read from stdin when none are given)
mod check;
mod compile;
mod import;
mod macros;
mod ops;
mod schema;
mod scope;
mod store;
mod tree;
mod verify;

use std::io::Read;
use tree::Tree;

const USAGE: &str = "Usage:
  ki run FILE [ARG...]        check the definitions of FILE and run its main
  ki build FILE [-o OUT]      check FILE and build an executable from its main (needs cc)
  ki check FILE               check FILE and print the reports
  ki hash FILE                check FILE and print the name and the hash in the store of each definition
  ki [-s STORE_DIR] [OP ...]  operations on a store (read from stdin when none are given)
  ki --version";

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    std::panic::set_hook(Box::new(|_| {}));
    match args.first().map(|s| &s[..]) {
        Some("-h") | Some("--help") | Some("help") => {
            println!("{}", USAGE);
            return;
        }
        Some("-V") | Some("--version") => {
            println!("ki {}", env!("CARGO_PKG_VERSION"));
            return;
        }
        Some("run") | Some("build") | Some("check") | Some("hash") => std::process::exit(program(&args)),
        _ => {}
    }
    let mut path = ".ki".to_string();
    if matches!(args.first().map(|s| &s[..]), Some("-s") | Some("--store")) && args.len() >= 2 {
        path = args[1].clone();
        args.drain(..2);
    }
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

/// The value after a keyword in a result tree.
fn field<'a>(t: &'a Tree, k: &str) -> Option<&'a Tree> {
    let v = t.items();
    v.iter().position(|x| x.is_kw(k)).and_then(|i| v.get(i + 1))
}

/// ki run | build | check FILE ...: exit code
fn program(args: &[String]) -> i32 {
    let cmd = args[0].as_str();
    let Some(file) = args.get(1) else {
        eprintln!("{}", USAGE);
        return 2;
    };
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("ki: cannot read {}: {}", file, e);
            return 2;
        }
    };
    let ops_list = match tree::parse_all(&text) {
        Ok(v) => v,
        Err(e) => {
            let before = &text.as_bytes()[..e.pos.min(text.len())];
            let line = before.iter().filter(|&&b| b == b'\n').count() + 1;
            let col = before.iter().rev().take_while(|&&b| b != b'\n').count() + 1;
            eprintln!("{}:{}:{}: {}", file, line, col, e.msg);
            return 1;
        }
    };
    // the modules it imports come first, each once
    let (names, ops_list) = match import::split(ops_list) {
        Ok(x) => x,
        Err(e) => {
            eprintln!("ki: {}: {}", file, e);
            return 1;
        }
    };
    let dir = std::path::Path::new(file).parent().unwrap_or(std::path::Path::new("")).to_path_buf();
    let mods = match import::load(&dir, &names) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("ki: {}: {}", file, e);
            return 1;
        }
    };
    let mut s = ops::Session::new(store::Store::new(None).expect("a store in memory"));
    let mut failed = false;
    for m in &mods {
        for op in &m.ops {
            let r = s.run(op);
            let bad = r.head() == Some("rejected") || (op.head() == Some("publish") && r.head() != Some("macro") && field(&r, ":bound").map_or(true, |b| b.items().is_empty()));
            let quiet = op.head() == Some("publish") && (r.head() == Some("macro") || (r.head() == Some("result") && field(&r, ":diags").map_or(true, |d| d.items().is_empty())));
            if bad || !quiet {
                eprintln!("ki: in module {} ({}):\n{}", m.name, m.path.display(), s.text(&r));
            }
            failed = failed || bad;
        }
    }
    if failed {
        eprintln!("ki: a module that {} imports has errors", file);
        return 1;
    }
    // every operation of the file; a definition that is refused stops here, warnings are shown
    for op in &ops_list {
        let r = s.run(op);
        // a macro that is defined says (macro name)
        let quiet = op.head() == Some("publish")
            && (r.head() == Some("macro") || (r.head() == Some("result") && field(&r, ":diags").map_or(true, |d| d.items().is_empty())));
        if r.head() == Some("rejected") || !quiet {
            let shown = s.text(&r);
            if op.head() == Some("publish") || r.head() == Some("rejected") {
                eprintln!("{}", shown);
            } else {
                println!("{}", shown);
            }
        }
        if r.head() == Some("rejected") || (op.head() == Some("publish") && r.head() != Some("macro") && field(&r, ":bound").map_or(true, |b| b.items().is_empty())) {
            failed = true;
        }
    }
    if failed {
        eprintln!("ki: {} has errors", file);
        return 1;
    }
    if cmd == "check" {
        return 0;
    }
    if cmd == "hash" {
        // the names the definitions are bound to in the store, and their hashes (kic hash writes the same)
        for (n, h) in &s.store.names {
            println!("{} {}", n, h);
        }
        return 0;
    }
    let main_h = match s.h(&tree::sym("main")) {
        Ok(h) => h,
        Err(_) => {
            eprintln!("ki: {} has no function main; it should be (defn main :in () :out (code u64) ...)", file);
            return 1;
        }
    };
    let sig = check::sig_of(&s.store, &main_h);
    if !sig.params.is_empty() || !sig.rgn.is_empty() {
        eprintln!("ki: main takes no parameters (the command line is read with os-argc and os-arg)");
        return 1;
    }
    let out_ty = tree::show(&sig.out, None, false);
    if !matches!(out_ty.as_str(), "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "bool" | "unit") {
        eprintln!("ki: main must return an integer, bool or unit (the exit code), not {}", out_ty);
        return 1;
    }
    if cmd == "run" {
        let mut argv: Vec<Vec<u8>> = vec![file.as_bytes().to_vec()];
        argv.extend(args[2..].iter().map(|a| a.as_bytes().to_vec()));
        let _ = compile::rt::ARGS.set(argv);
        let r = s.run(&tree::list(vec![tree::sym("run"), tree::sym("main")]));
        use std::io::Write;
        let _ = std::io::stdout().flush();
        return match (r.head(), r.items().get(1)) {
            (Some("returned"), Some(Tree::Int(i))) => (*i as i64 & 255) as i32,
            (Some("returned"), Some(v)) if v.is("true") => 1,
            (Some("returned"), _) => 0,
            _ => {
                eprintln!("{}", s.text(&r));
                1
            }
        };
    }
    // build
    let out = match args.iter().position(|a| a == "-o") {
        Some(i) => match args.get(i + 1) {
            Some(o) => o.clone(),
            None => {
                eprintln!("{}", USAGE);
                return 2;
            }
        },
        None => std::path::Path::new(file).file_stem().map_or("a.out".to_string(), |x| x.to_string_lossy().into_owned()),
    };
    let dir = std::env::temp_dir().join(format!("ki-build-{}", std::process::id()));
    if let Err(e) = std::fs::create_dir_all(&dir) {
        eprintln!("ki: cannot make {}: {}", dir.display(), e);
        return 2;
    }
    let obj = dir.join("main.o");
    if let Err(e) = compile::build_program(&mut s, &main_h, &obj.to_string_lossy()) {
        eprintln!("ki: {}", e);
        let _ = std::fs::remove_dir_all(&dir);
        return 1;
    }
    let read = match out_ty.as_str() {
        "unit" => "0".to_string(),
        "bool" => "(int)*(uint8_t *)ret".to_string(),
        t => format!("(int)*({}int{}_t *)ret", if t.starts_with('u') { "u" } else { "" }, &t[1..]),
    };
    let errw = sig.eff.iter().filter(|e| e.head() == Some("err")).count();
    let stub = format!(
        "#include <stdint.h>\n#include <stdio.h>\nextern int ki_argc;\nextern char **ki_argv;\n\
         int32_t ki_entry(const uint64_t *args, void *ret, void *err);\n\
         int main(int argc, char **argv) {{\n  uint64_t args[2] = {{0}}, ret[{}] = {{0}}, err[64] = {{0}};\n\
         ki_argc = argc;\n  ki_argv = argv;\n  int32_t tag = ki_entry(args, ret, err);\n\
         if (tag != 0) {{ fprintf(stderr, \"%s: main raised error %d of its :eff\\n\", argv[0], (int)tag); return 1; }}\n\
         return {};\n}}\n",
        compile::size_of(&s, &sig.out) / 8 + 2,
        read
    );
    let _ = errw;
    let (stub_c, rt_c) = (dir.join("main.c"), dir.join("ki_rt.c"));
    let wrote = std::fs::write(&stub_c, stub).and_then(|_| std::fs::write(&rt_c, include_str!("../../../runtime/ki_rt.c")));
    if let Err(e) = wrote {
        eprintln!("ki: {}", e);
        return 2;
    }
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let st = std::process::Command::new(&cc).args(["-O2", "-o", &out]).arg(&stub_c).arg(&rt_c).arg(&obj).status();
    let _ = std::fs::remove_dir_all(&dir);
    match st {
        Ok(x) if x.success() => 0,
        Ok(_) => {
            eprintln!("ki: linking with {} failed", cc);
            1
        }
        Err(e) => {
            eprintln!("ki: cannot run the C compiler {} (needed to link): {}", cc, e);
            2
        }
    }
}
