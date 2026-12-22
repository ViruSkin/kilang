#!/usr/bin/env node
// Spoiled programs: kic (compiler/kic.ki) against the Rust implementation on what it refuses.
//
//   node examples/kic-spoil.mjs [N] [--seed S] [--keep]   N spoiled programs (default 400)
//
// Run sh examples/build-kic.sh first: this needs target/debug/ki and target/kic/kic1.
// Each program is a run test of examples/kic-tests (one that both accept) with one small change: a name
// replaced, a number made a truth value, a type changed, a part dropped, doubled, swapped or wrapped, a
// field of a definition dropped. The Rust implementation and kic then read it, and the answers are put in
// classes: "kic accepts" (Rust refuses: a check that kic lacks), "kic refuses" (Rust accepts), "code"
// (both refuse, with other codes), "report" (same code, other :msg, :expected or :found), "regions" (the
// same report but for the names of regions in types, which kic does not keep), "kic fails"
// (kic stops without a report). The first program of each kind is kept in target/kic-spoil.
// The exit code is 1 if some program is in the class "kic accepts".
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
process.chdir(root);
const dir = 'target/kic-spoil';
const sh = cmd => new Promise(res => execFile('sh', ['-c', 'ulimit -c 0; ' + cmd], { maxBuffer: 1 << 26 }, (err, so, se) => res({ out: String(so) + String(se), code: err ? (typeof err.code === 'number' ? err.code : 1) : 0 })));
const q = s => "'" + String(s).split("'").join("'\\''") + "'";

const args = process.argv.slice(2);
const N = Number(args.find(a => /^\d+$/.test(a)) || 400);
const si = args.indexOf('--seed');
let seed = si >= 0 ? Number(args[si + 1]) : 12345;
const keepAll = args.includes('--keep');
const rnd = n => { seed ^= seed << 13; seed >>>= 0; seed ^= seed >>> 17; seed ^= seed << 5; seed >>>= 0; return seed % n; };
const pick = a => a[rnd(a.length)];

// ---- reading the answers ----
const firstError = s => {
  let i = 0;
  for (;;) {
    i = s.indexOf('(diag', i); if (i < 0) return null;
    let d = 0, j = i;
    for (; j < s.length; j++) {
      if (s[j] === '"') { j++; while (j < s.length && s[j] !== '"') { if (s[j] === '\\') j++; j++; } continue; }
      if (s[j] === '(') d++; else if (s[j] === ')') { d--; if (!d) break; }
    }
    const t = s.slice(i, j + 1).replace(/\s+/g, ' ');
    if (t.includes(':severity error')) return t;
    i = j + 1;
  }
};
const codeOf = d => (d.match(/:code ([A-Z0-9-]+)/) || [])[1];
const msgOf = d => (d.match(/:msg "((?:[^"\\]|\\.)*)"/) || [])[1];
const efOf = d => { const m = d.match(/:expected (.*?)(?= :found | :related | :fixes |\)$)/); const n = d.match(/:found (.*?)(?= :related | :fixes |\)$)/); return (m ? m[1] : '-') + ' / ' + (n ? n[1] : '-'); };
// Rust checks, then builds from kic-main, as kic does in one go: a type that has no run-time representation
// (str) is found only when building (E-COMPILE). Rust builds only what kic-main reaches; kic, every function.
const rust = async (f, w) => { const r = await sh('rm -rf ' + q(dir + '/st' + w) + '; { cat ' + q(f) + '; echo ' + q('(build kic-main "' + dir + '/rb' + w + '.o")') + '; } | timeout 30 target/debug/ki -s ' + q(dir + '/st' + w)); const d = firstError(r.out); return d ? { ok: false, d } : (r.code === 0 ? { ok: true } : { fail: true, out: r.out.slice(-300) }); };
const kic = async (f, w) => { const r = await sh('timeout 30 target/kic/kic1 arm64 ' + q(f) + ' ' + q(dir + '/out' + w) + ' 2>&1'); if (r.out.includes('(rejected')) { const d = firstError(r.out); return d ? { ok: false, d } : { fail: true, out: r.out.slice(-300) }; } return r.code === 0 && r.out.trim() === '' ? { ok: true } : { fail: true, out: r.out.slice(-300) }; };

// ---- the pieces of a program ----
const tokens = s => {
  const t = [];
  for (let i = 0; i < s.length;) {
    const c = s[i];
    if (c === ';') { while (i < s.length && s[i] !== '\n') i++; continue; }
    if (/\s/.test(c)) { i++; continue; }
    if (c === '(' || c === ')') { t.push({ k: c, s: i, e: i + 1 }); i++; continue; }
    if (c === '"') { let j = i + 1; while (j < s.length && s[j] !== '"') { if (s[j] === '\\') j++; j++; } t.push({ k: 'str', s: i, e: j + 1 }); i = j + 1; continue; }
    let j = i; while (j < s.length && !/[\s()";]/.test(s[j])) j++;
    t.push({ k: 'atom', s: i, e: j, w: s.slice(i, j) }); i = j;
  }
  // each ( knows its ), each piece its place among its brothers
  const st = [];
  t.forEach((x, n) => {
    x.idx = st.length ? st[st.length - 1].cnt++ : -1;
    if (x.k === '(') { x.cnt = 0; st.push(x); } else if (x.k === ')') { const o = st.pop(); if (o) { o.end = x.e; x.idx = -2; } }
    if (x.k !== '(') x.end = x.e;
  });
  return t;
};
const TYPES = ['u64', 'u8', 'i64', 'bool', 'unit', 'f64', 'str', 'u32', 'tree'];
const isNum = w => /^-?\d/.test(w);
const spoilOne = src => {
  const t = tokens(src);
  // only the definitions after the externs that every test begins with
  const from = (() => { let i = 0; for (;;) { const j = src.indexOf('(publish (extern', i); if (j < 0) return i; const k = t.find(x => x.s === j); i = k && k.end ? k.end : j + 1; } })();
  const forms = t.filter(x => x.s >= from && x.k !== ')' && x.idx >= 1);
  // kic-main is where a program starts: without it kic has nothing to build (E-COMPILE), Rust needs none
  const atoms = forms.filter(x => x.k === 'atom' && !x.w.startsWith(':') && x.w !== 'kic-main');
  const names = [...new Set(atoms.filter(x => !isNum(x.w)).map(x => x.w))];
  const at = (a, b, text) => src.slice(0, a) + text + src.slice(b);
  for (let tries = 0; tries < 20; tries++) {
    const op = pick(['rename', 'rename', 'number', 'type', 'drop', 'drop', 'dup', 'swap', 'wrap', 'field', 'head']);
    if (op === 'rename' && atoms.length) { const x = pick(atoms); if (isNum(x.w)) continue; const y = rnd(4) ? pick(names) : 'zz'; if (y === x.w) continue; return [at(x.s, x.e, y), op + ' ' + x.w + ' -> ' + y]; }
    if (op === 'number') { const x = pick(atoms.length ? atoms : [{}]); if (!x.w) continue; const y = isNum(x.w) ? pick(['true', '1.5', '-1', '256', '"s"', '()']) : (x.w === 'true' || x.w === 'false') ? pick(['1', '0']) : null; if (!y) continue; return [at(x.s, x.e, y), op + ' ' + x.w + ' -> ' + y]; }
    if (op === 'type') { const ts = atoms.filter(x => TYPES.includes(x.w)); if (!ts.length) continue; const x = pick(ts); const y = pick(TYPES); if (y === x.w) continue; return [at(x.s, x.e, y), op + ' ' + x.w + ' -> ' + y]; }
    if (op === 'head') { const hs = t.filter(x => x.s >= from && x.k === 'atom' && x.idx === 0); if (!hs.length) continue; const x = pick(hs); const y = pick(['+', '-', '<', '=', 'and', 'not', 'if', 'let', 'do', 'len', 'get', 'match', 'loop', 'new', 'cast']); if (y === x.w) continue; return [at(x.s, x.e, y), op + ' ' + x.w + ' -> ' + y]; }
    if (!forms.length) return null;
    const x = pick(forms); const txt = src.slice(x.s, x.end);
    if (op === 'drop') { if (txt.startsWith(':') || txt === 'kic-main') continue; return [at(x.s, x.end, ''), op + ' ' + txt.slice(0, 40)]; }
    if (op === 'dup') return [at(x.s, x.end, txt + ' ' + txt), op + ' ' + txt.slice(0, 40)];
    if (op === 'wrap') { if (txt.startsWith(':')) continue; const w = pick(['(not X)', '(+ X 1)', '(len X)', '(if true X X)', '(the u64 X)', '(do X)', '(X)']); return [at(x.s, x.end, w.replace('X', txt).replace('X', txt)), op + ' ' + w + ' ' + txt.slice(0, 40)]; }
    if (op === 'swap') { const n = t.find(y => y.s >= x.end && y.k !== ')' ); if (!n || n.idx !== x.idx + 1 || txt === 'kic-main' || src.slice(n.s, n.end) === 'kic-main') continue; const t2 = src.slice(n.s, n.end); return [src.slice(0, x.s) + t2 + src.slice(x.end, n.s) + txt + src.slice(n.end), op + ' ' + txt.slice(0, 30) + ' <-> ' + t2.slice(0, 30)]; }
    if (op === 'field') { const ks = forms.filter(y => y.k === 'atom' && y.w.startsWith(':')); if (!ks.length) continue; const k = pick(ks); const v = t.find(y => y.s >= k.e && y.k !== ')'); if (!v || v.idx !== k.idx + 1) continue; return [at(k.s, v.end, ''), op + ' ' + k.w]; }
  }
  return null;
};

// ---- the run ----
fs.mkdirSync(dir, { recursive: true });
const list = fs.readFileSync('examples/kic-tests/expected.txt', 'utf8').split('\n').map(l => l.split('\t')[1]).filter(Boolean).map(n => 'examples/kic-tests/' + n + '.ki').filter(f => fs.existsSync(f));
const W = 8;
const good = [];
for (let i = 0; i < list.length; i += W) {
  const r = await Promise.all(list.slice(i, i + W).map(async (f, j) => { const [a, b] = await Promise.all([rust(f, j), kic(f, j)]); return a.ok && b.ok ? f : null; }));
  good.push(...r.filter(Boolean));
}
console.log('kic-spoil: ' + good.length + ' of ' + list.length + ' tests accepted by both; ' + N + ' spoiled programs, seed ' + seed);
const cls = {}; const kinds = {}; let n = 0;
const note = (c, key, f, text, why, a, b) => {
  cls[c] = (cls[c] || 0) + 1;
  const k = c + ' | ' + key;
  if (!kinds[k]) { kinds[k] = { n: 0, ex: '' }; const out = dir + '/' + c.replace(/ /g, '-') + '-' + Object.keys(kinds).length + '.ki'; fs.writeFileSync(out, '; from ' + f + ': ' + why + '\n; rust: ' + (a.d || (a.ok ? 'accepted' : a.out)) + '\n; kic:  ' + (b.d || (b.ok ? 'accepted' : b.out)) + '\n' + text); kinds[k].ex = out; }
  kinds[k].n++;
  // --keep: every program that differs is kept, as all/<class>-<k>-<n>.ki
  if (keepAll) { fs.mkdirSync(dir + '/all', { recursive: true }); fs.writeFileSync(dir + '/all/' + c.replace(/ /g, '-') + '-' + Object.keys(kinds).indexOf(k) + '-' + kinds[k].n + '.ki', '; from ' + f + ': ' + why + '\n; rust: ' + (a.d || (a.ok ? 'accepted' : a.out)) + '\n; kic:  ' + (b.d || (b.ok ? 'accepted' : b.out)) + '\n' + text); }
};
const jobs = [];
for (let i = 0; i < N; i++) { const f = pick(good); const r = spoilOne(fs.readFileSync(f, 'utf8')); if (r) jobs.push([f, ...r]); }
for (let i = 0; i < jobs.length; i += W) {
  await Promise.all(jobs.slice(i, i + W).map(async ([f, text, why], j) => {
    const p = dir + '/p' + j + '.ki'; fs.writeFileSync(p, text);
    const [a, b] = await Promise.all([rust(p, j), kic(p, j)]);
    n++;
    if (a.fail) return note('rust fails', '', f, text, why, a, b);
    if (b.fail) return note('kic fails', a.ok ? 'accepted' : codeOf(a.d), f, text, why, a, b);
    if (a.ok && b.ok) return cls.both = (cls.both || 0) + 1;
    if (!a.ok && b.ok) return note('kic accepts', codeOf(a.d) + ' ' + msgOf(a.d), f, text, why, a, b);
    if (a.ok && !b.ok) return note('kic refuses', codeOf(b.d) + ' ' + msgOf(b.d), f, text, why, a, b);
    if (codeOf(a.d) !== codeOf(b.d)) return note('code', codeOf(a.d) + ' / ' + codeOf(b.d), f, text, why, a, b);
    // kic does not keep the names of regions in types: (& p str) of Rust is (& _ str) in kic
    const noRgn = s => s.replace(/\((&!?) [^\s()]+ /g, '($1 _ ');
    if (msgOf(a.d) === msgOf(b.d) && efOf(a.d) !== efOf(b.d) && noRgn(efOf(a.d)) === noRgn(efOf(b.d))) return cls.regions = (cls.regions || 0) + 1;
    if (msgOf(a.d) !== msgOf(b.d) || efOf(a.d) !== efOf(b.d)) return note('report', codeOf(a.d) + ' ' + msgOf(a.d), f, text, why, a, b);
    cls.same = (cls.same || 0) + 1;
  }));
}
console.log('programs: ' + n + '; ' + Object.entries(cls).map(([k, v]) => k + '=' + v).join(' '));
for (const [k, v] of Object.entries(kinds).sort((x, y) => x[0].localeCompare(y[0]))) console.log('  ' + v.n + '  ' + k + '   ' + v.ex);
process.exit(cls['kic accepts'] ? 1 : 0);
