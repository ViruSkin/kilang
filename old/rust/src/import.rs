//! (import name ...) at the top of a file: modules, each the file lib/NAME.ki found in the directory of the
//! program or a directory above it (the nearest wins). A module may import others; each is taken once, after
//! the modules it imports, and all of them before the program.
use crate::tree::{self, Tree};
use std::path::{Path, PathBuf};

/// A module: its name, its file, its forms without the imports.
pub struct Module {
    pub name: String,
    pub path: PathBuf,
    pub ops: Vec<Tree>,
}

/// How many directories up a module is looked for.
const UP: usize = 16;

/// The names a list of top-level forms imports, and the forms without them; an import that is not
/// (import NAME ...) with NAME of a-z, 0-9 and - is an error.
pub fn split(ops: Vec<Tree>) -> Result<(Vec<String>, Vec<Tree>), String> {
    let (mut names, mut rest) = (vec![], vec![]);
    for op in ops {
        if op.head() != Some("import") {
            rest.push(op);
            continue;
        }
        let items = op.items();
        if items.len() < 2 {
            return Err("E-IMPORT-SHAPE: (import NAME ...) names at least one module".to_string());
        }
        for it in &items[1..] {
            match it.s() {
                Some(n) if !n.is_empty() && n.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-') => names.push(n.to_string()),
                _ => return Err(format!("E-IMPORT-SHAPE: a module is named with a-z, 0-9 and -, not {}", tree::show(it, None, false))),
            }
        }
    }
    Ok((names, rest))
}

/// Where module name is, looked for from dir upward.
pub fn find(dir: &Path, name: &str) -> Option<PathBuf> {
    let file = format!("{}.ki", name);
    // lib/NAME.ki in the directory of the program and those above it, then NAME.ki in each directory of KI_LIB
    let lib = std::env::var_os("KI_LIB").unwrap_or_default();
    let lib = lib.to_string_lossy();
    (0..UP)
        .map(|k| dir.join("../".repeat(k)).join("lib").join(&file))
        .chain(lib.split(':').filter(|d| !d.is_empty()).map(|d| Path::new(d).join(&file)))
        .find(|p| p.is_file())
}

/// The modules that names need, in the order they are to be checked; dir is the directory of the program.
pub fn load(dir: &Path, names: &[String]) -> Result<Vec<Module>, String> {
    let mut done: Vec<Module> = vec![];
    let mut stack: Vec<String> = vec![];
    for n in names {
        visit(dir, n, &mut stack, &mut done)?;
    }
    Ok(done)
}

fn visit(dir: &Path, name: &str, stack: &mut Vec<String>, done: &mut Vec<Module>) -> Result<(), String> {
    if done.iter().any(|m| m.name == name) {
        return Ok(());
    }
    if stack.iter().any(|s| s == name) {
        return Err(format!("E-IMPORT-CYCLE: module {} imports itself through {}", name, stack.join(" -> ")));
    }
    let Some(path) = find(dir, name) else {
        return Err(format!("E-IMPORT-MISSING: no module {}: lib/{}.ki is not in {} or a directory above it, nor {}.ki in a directory of KI_LIB", name, name, if dir.as_os_str().is_empty() { ".".to_string() } else { dir.to_string_lossy().into_owned() }, name));
    };
    let text = std::fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {}", path.display(), e))?;
    let ops = tree::parse_all(&text).map_err(|e| {
        let before = &text.as_bytes()[..e.pos.min(text.len())];
        let line = before.iter().filter(|&&b| b == b'\n').count() + 1;
        let col = before.iter().rev().take_while(|&&b| b != b'\n').count() + 1;
        format!("{}:{}:{}: {}", path.display(), line, col, e.msg)
    })?;
    let (names, ops) = split(ops).map_err(|e| format!("{}: {}", path.display(), e))?;
    stack.push(name.to_string());
    for n in &names {
        visit(dir, n, stack, done)?;
    }
    stack.pop();
    done.push(Module { name: name.to_string(), path, ops });
    Ok(())
}
