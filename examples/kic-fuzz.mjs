#!/usr/bin/env node
// Random programs against the prover of kic (examples/kic.ki).
//
//   node examples/kic-fuzz.mjs [N] [--seed S]     N programs from each generator (default 40)
//   node examples/kic-fuzz.mjs --mutants [N]      spoil the prover in known ways; each must be noticed
//   node examples/kic-fuzz.mjs --mutants --only 3,18   only these mutants
//
// Run sh examples/build-kic.sh first: this needs target/debug/ki and target/kic/kic1.
// Each program is run by the Rust implementation (which checks everything as it runs) and, compiled by
// kic for arm64, riscv64 and x86_64, on four pairs of arguments. The exit code must agree: a check that kic left
// out wrongly shows as a program that goes on where the Rust implementation stops.
// --mutants: each entry of MUTANTS replaces one piece of one function of kic.ki by a wrong one. The spoiled
// kic must then either give other numbers for a program in examples/kic-tests/proof, or disagree with the
// Rust implementation on a random program. A mutant nobody notices means the tests have a hole.
// Files go to target/kic-fuzz. Commands run side by side, as many at once as the machine has processors; with
// --mutants, half as many mutants are tried at once, each with random programs drawn from a seed of its own.
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
process.chdir(root);
const dir = 'target/kic-fuzz';
// at most JOBS commands run at once, however many are asked for
const JOBS = (os.availableParallelism ? os.availableParallelism() : os.cpus().length) || 4; let running = 0; const waiting = [];
const sh1 = cmd => new Promise(res => execFile("sh", ["-c", "ulimit -c 0; " + cmd], { maxBuffer: 1 << 26 }, (err, so, se) => res({ out: String(so) + String(se), code: err ? (typeof err.code === "number" ? err.code : 1) : 0 })));
const sh = async cmd => { if (running >= JOBS) await new Promise(r => waiting.push(r)); else running++;
  try { return await sh1(cmd); } finally { const next = waiting.shift(); if (next) next(); else running--; } };
const q = s => "'" + String(s).split("'").join("'\\''") + "'";

// ---- generators (each gives the text of a program with a function top of two u64 arguments) ----
var gProg4 = () => { vn = 0; const H = 1 + rnd2(3); let s = ''; const SIG = ':rgn (q) :in ((s (& q (arr u8))) (a u64) (b u64)) :out (r u64) :eff (div)'; HP.length = 0;
  for (let h = 0; h < H; h++) { const [pre, use] = pk2(preM); s += `(publish (defn h${h} ${SIG} :pre ${pre} :body ${pk2([use, use, `(+% ${use} ${gE4(['a', 'b'], 1, h)})`])}))\n`; HP.push(pre); }
  s += `(publish (defn w ${SIG} :body ${gE4(['a', 'b'], 3, H)}))\n`;
  const L = rnd2(7); const sets = Array.from({length: L}, (_, j) => `(set-at t ${j} ${rnd2(3) ? rnd2(8) : rnd2(256)})`).join(' ');
  s += `(publish (defn top :in ((x u64) (y u64)) :out (r u64) :eff (heap div (err oom)) :body (region g (let ((t (new-arr g ${L} (the u8 0)))) (do ${sets} (borrow t s (w s x y)))))))\n`;
  return s; };
var gProg5 = () => { vn = 0; const H = 2 + rnd2(3); let s = ''; const SIG = ':rgn (q) :in ((s (& q (arr u8))) (a u64) (b u64)) :out (r u64) :eff (div)'; HP.length = 0; HU.length = 0;
  for (let h = 0; h < H; h++) { const [pre, post, bodies, uses] = pk2(postT); const body = (rnd2(3) ? bodies[0] : pk2(bodies)).split('SELF').join('h' + h);
    s += '(publish (defn h' + h + ' ' + SIG + (pre && rnd2(4) ? ' :pre ' + pre : '') + ' :post ' + post + ' :body ' + body + '))\n'; HP.push(pre); HU.push(uses); }
  const A = () => pk2(['a', 'b', 'a', 'b', U(0), U(3), '(len s)']);
  const useOne = () => { const h = rnd2(H), X = A(), Y = A(), v = 'pv' + (vn++); const u = pk2(HU[h]).split('X').join(X).split('Y').join(Y).split('v').join(v);
    const c = '(let ((' + v + ' (h' + h + ' s ' + X + ' ' + Y + '))) ' + u + ')'; return HP[h] && rnd2(2) ? '(if ' + HP[h].split(' a').join(' ' + X) + ' ' + c + ' (the u64 0))' : c; };
  const parts = Array.from({length: 1 + rnd2(3)}, useOne); if (rnd2(3) === 0) parts.push(gE4(['a', 'b'], 2, H));
  s += '(publish (defn w ' + SIG + ' :body ' + parts.reduce((x, y) => '(+% ' + x + ' ' + y + ')') + '))\n';
  const L = rnd2(7); const sets = Array.from({length: L}, (_, j) => '(set-at t ' + j + ' ' + (rnd2(3) ? rnd2(8) : rnd2(256)) + ')').join(' ');
  s += '(publish (defn top :in ((x u64) (y u64)) :out (r u64) :eff (heap div (err oom)) :body (region g (let ((t (new-arr g ' + L + ' (the u8 0)))) (do ' + sets + ' (borrow t s (w s x y)))))))\n';
  return s; };
var gProg6b = () => { for (;;) { const p = gProg6(); if (p.indexOf('(do b') < 0 && p.indexOf('(do a') < 0 && p.indexOf('(do (') < 0 && p.indexOf('(do lv') < 0) return p; } };
var gProg7 = () => { vn = 0; const SIG = ':rgn (q) :in ((s (& q (arr u8))) (a u64) (b u64)) :out (r u64) :eff (div)';
  const KA = 1 + rnd2(4), KB = 1 + rnd2(4); const A = [0, KA - 1], B = [0, KB - 1]; const kind = rnd2(8);
  let t; do { t = gT7(1 + rnd2(3), A, B); } while (t.hi > 150 || t.s.length < 4);
  let body, K, bfree = false, conds = ['(< a ' + KA + ')'];
  if (kind < 3) { K = t.hi + rnd2(2); body = '(cast u64 (get s ' + t.s + '))'; }
  else if (kind < 4) { K = t.hi + rnd2(2); body = '(let ((v ' + t.s + ')) (cast u64 (get s v)))'; }
  else if (kind < 5) { K = t.hi + 1; bfree = true; body = '(cast u64 (get s (if (< b ' + U6(1) + ') ' + t.s + ' b)))'; }
  else if (kind < 6) { K = t.hi + 1; bfree = true; body = '(let ((v ' + t.s + ')) (+ v (cast u64 (get s b))))'; }
  else if (kind < 7) { K = t.hi + 1; bfree = true; body = '(+ ' + t.s + ' (cast u64 (get s b)))'; }
  else { const c = 1 + rnd2(60); const c0 = 255 - c * (KA - 1) - (KB - 1) + rnd2(2); K = 0; body = c0 < 0 ? U6(0) : '(let ((p (cast u8 a))) (let ((q (cast u8 b))) (cast u64 (+ (* (the u8 ' + c + ') p) (+ q (the u8 ' + c0 + '))))))'; }
  if (!bfree) conds.push('(< b ' + KB + ')'); conds.push('(>= (len s) ' + K + ')');
  const cond = '(and ' + conds.join(' ') + ')'; let s = '';
  if (rnd2(2)) { s += '(publish (defn h ' + SIG + ' :pre ' + cond + ' :body ' + body + '))\n';
    s += '(publish (defn w ' + SIG + ' :body ' + (rnd2(2) ? '(if ' + cond + ' (h s a b) (the u64 1))' : '(h s a b)') + '))\n'; }
  else s += '(publish (defn w ' + SIG + ' :body (if ' + cond + ' ' + body + ' (the u64 1))))\n';
  const L = K; const sets = Array.from({length: Math.min(L, 10)}, (_, j) => '(set-at t ' + j + ' ' + rnd2(8) + ')').join(' ');
  s += '(publish (defn top :in ((x u64) (y u64)) :out (r u64) :eff (heap div (err oom)) :body (region g (let ((t (new-arr g ' + L + ' (the u8 ' + rnd2(6) + ')))) (do ' + sets + ' (borrow t s (w s (mod x ' + KA + ') ' + (bfree ? 'y' : '(mod y ' + KB + ')') + ')))))))\n';
  return s; };
var gProg8 = () => { const kind = rnd2(3); if (kind === 0) return gProg7(); vn = 0;
  const SIG = ':rgn (q) :in ((s (& q (arr u8))) (a u64) (b u64)) :out (r u64) :eff (div)';
  const KA = 1 + rnd2(4), KB = 1 + rnd2(4); const A = [0, KA - 1], B = [0, KB - 1];
  let t, t2; do { t = gT7(1 + rnd2(2), A, B); t2 = gT7(1 + rnd2(2), A, B); } while (t.hi > 150 || t2.hi > 150);
  const bounds = '(and (< a ' + KA + ') (< b ' + KB + '))'; let s = '', K;
  if (kind === 1) { const hi = Math.max(t.hi, t2.hi); K = hi + rnd2(2); const thn = rnd2(2) ? '(the u64 ' : '(';
    const idx = (thn === '(' ? '' : '(the u64 ') + '(if (< ' + pk2(['a', 'b']) + ' ' + U6(1 + rnd2(2)) + ') ' + t.s + ' ' + t2.s + ')' + (thn === '(' ? '' : ')');
    const body = rnd2(2) ? '(cast u64 (get s ' + idx + '))' : '(let ((v ' + idx + ')) (cast u64 (get s v)))';
    s += '(publish (defn w ' + SIG + ' :body (if (and ' + bounds + ' (>= (len s) ' + K + ')) ' + body + ' (the u64 1))))\n'; }
  else { K = t.hi + rnd2(2); const lo = t.lo + rnd2(2) - (t.lo > 0 && rnd2(2) ? 1 : 0); const two = rnd2(2);
    const pre = two ? '(and (< a ' + K + ') (>= a ' + lo + ') (>= (len s) ' + K + '))' : '(and (< a ' + K + ') (>= (len s) ' + K + '))';
    const hb = two ? '(+ (cast u64 (get s a)) (cast u64 (get s (- a ' + lo + '))))' : '(cast u64 (get s a))';
    s += '(publish (defn h ' + SIG + ' :pre ' + pre + ' :body ' + hb + '))\n';
    s += '(publish (defn w ' + SIG + ' :body (if (and ' + bounds + ' (>= (len s) ' + K + ')) (h s ' + t.s + ' b) (the u64 1))))\n'; }
  const L = K; const sets = Array.from({length: Math.min(L, 10)}, (_, j) => '(set-at t ' + j + ' ' + rnd2(8) + ')').join(' ');
  s += '(publish (defn top :in ((x u64) (y u64)) :out (r u64) :eff (heap div (err oom)) :body (region g (let ((t (new-arr g ' + L + ' (the u8 ' + rnd2(6) + ')))) (do ' + sets + ' (borrow t s (w s (mod x ' + KA + ') (mod y ' + KB + '))))))))\n';
  return s; };
var gProg9 = () => { vn = 0; const C = 2 + rnd2(4), K = 2 + rnd2(3), L = K + C + 1; const big = C + 1 + rnd2(3);
  const SIGT = ':rgn (q) :in ((t (&! q (arr u64))) (a u64) (b u64))';
  const PRE = '(and (>= (len t) ' + L + ') (ok-t t))';
  const cond = () => pk2(['(< a ' + (1 + rnd2(4)) + ')', '(= b ' + rnd2(3) + ')', '(> (get t 1) ' + rnd2(3) + ')', '(< (get t 0) ' + (1 + rnd2(C)) + ')']);
  const val = () => pk2([String(rnd2(C + 1)), String(rnd2(C + 1)), String(big), 'a', '(mod a ' + (C + 1) + ')', '(mod b ' + (C + 2) + ')']);
  const helpers = []; let hn = 0;
  const S = (d, inLoop) => { const r = rnd2(d <= 0 ? 8 : 16);
    if (r < 2) return '(set-at t 0 ' + val() + ')';
    if (r < 3) return '(set-at t ' + pk2(['a', '(mod a 3)', '(+ 1 (mod b 2))', '1', '(mod b ' + L + ')']) + ' ' + pk2(['50', String(big), '0']) + ')';
    if (r < 4) return '(let ((n (get t 0))) (if (< n ' + C + ') (set-at t 0 (+ n 1)) ()))';
    if (r < 5) return '(set-at t ' + (K + rnd2(C)) + ' (get t (+ ' + K + ' (get t 0))))';
    if (r < 7) { if (!helpers.length) return '()'; const h = pk2(helpers); return '(borrow! t hq (' + h + ' hq a b))'; }
    if (r < 8) return '()';
    if (r < 11) return '(if ' + cond() + ' ' + S(d - 1, inLoop) + ' ' + S(d - 1, inLoop) + ')';
    if (r < 12) return '(do ' + S(d - 1, inLoop) + ' ' + S(d - 1, inLoop) + ')';
    if (r < 13) { const i = 'i' + (vn++); return '(loop ((' + i + ' (the u64 0)))' + (rnd2(2) ? ' :inv (ok-t t)' : '') + ' (if (< ' + i + ' ' + (1 + rnd2(3)) + ') (do ' + S(d - 1, true) + ' (recur (+ ' + i + ' 1))) ' + (rnd2(3) ? '()' : S(d - 1, true)) + '))'; }
    if (r < 14) return '(if (' + pk2(['and', 'or']) + ' ' + cond() + ' (do ' + S(d - 1, inLoop) + ' ' + pk2(['true', 'false']) + ')) ' + S(d - 1, inLoop) + ' ())';
    if (r < 15) return '(match ' + cond() + ' (true ' + S(d - 1, inLoop) + ') (false ' + S(d - 1, inLoop) + '))';
    return '(try (do ' + S(d - 1, inLoop) + ' (boom ' + pk2(['a', 'b']) + ') ' + S(d - 1, inLoop) + ') (catch (e e1) ' + S(d - 1, inLoop) + '))'; };
  const READ = '(get t (+ ' + K + ' (get t 0)))';
  let s = '(publish (deftype e1 :body (struct (v u64))))\n(publish (defn boom :in ((x u64)) :out (r unit) :eff ((err e1)) :body (if (> x ' + (1 + rnd2(3)) + ') (raise (e1 x)) ())))\n';
  s += '(publish (defspec ok-t :in ((m (arr u64))) :out (r bool) :body ' + (rnd2(2) ? '(<= (get m 0) ' + C + ')' : '(and (<= (get m 0) ' + C + ') (<= (get m 1) 60))') + '))\n';
  const H = rnd2(4);
  for (let h = 0; h < H; h++) { const nm = 'h' + (hn++); const kind = rnd2(4); const body = S(2, false);
    s += '(publish (defn ' + nm + ' ' + SIGT + ' :out (r unit) :eff (div)' + (kind > 0 ? ' :pre ' + PRE : '') + (kind > 1 ? ' :post (ok-t t)' : '') + ' :body ' + body + '))\n'; helpers.push(nm); }
  const body = '(do ' + Array.from({length: 1 + rnd2(4)}, () => S(2, false)).join(' ') + ' ' + READ + ')';
  s += '(publish (defn w ' + SIGT + ' :out (r u64) :eff (div)' + (rnd2(4) ? ' :pre ' + PRE : '') + ' :body ' + body + '))\n';
  const init = '(set-at t 0 ' + rnd2(C + 1) + ') (set-at t 1 ' + rnd2(8) + ') ' + Array.from({length: L - 2}, (_, j) => '(set-at t ' + (j + 2) + ' ' + (10 + rnd2(90)) + ')').join(' ');
  s += '(publish (defn top :in ((x u64) (y u64)) :out (r u64) :eff (heap div (err oom)) :body (region g (let ((t (new-arr g ' + L + ' (the u64 0)))) (do ' + init + ' (borrow! t tq (w tq x y)))))))\n';
  return s; };
var gProg10 = () => { vn = 0; const C = 2 + rnd2(4), K = 2 + rnd2(3), L = K + C + 1; const big = C + 1 + rnd2(3);
  const SIGT = ':rgn (q) :in ((t (&! q (arr u64))) (a u64) (b u64))';
  const PRE = '(and (>= (len t) ' + L + ') (ok-t t))';
  const cond = () => pk2(['(< a ' + (1 + rnd2(4)) + ')', '(= b ' + rnd2(3) + ')', '(> (get t 1) ' + rnd2(3) + ')', '(< (get t 0) ' + (1 + rnd2(C)) + ')']);
  const val = () => pk2([String(rnd2(C + 1)), String(big), String(big), 'a', '(mod a ' + (C + 1) + ')', '(mod b ' + (C + 2) + ')']);
  const helpers = []; let hn = 0;
  const S = (d) => { const r = rnd2(d <= 0 ? 9 : 17);
    if (r < 2) return '(set-at t 0 ' + val() + ')';
    if (r < 3) return '(set-at t ' + pk2(['a', '(mod a 3)', '(+ 1 (mod b 2))', '1', '(mod b ' + L + ')']) + ' ' + pk2(['50', String(big), '0']) + ')';
    if (r < 4) return '(let ((n (get t 0))) (if (< n ' + C + ') (set-at t 0 (+ n 1)) ()))';
    if (r < 5) return '(set-at t ' + (K + rnd2(C)) + ' (get t (+ ' + K + ' (get t 0))))';
    if (r < 8) { if (!helpers.length) return '(set-at t 0 ' + val() + ')'; const h = pk2(helpers); return '(borrow! t hq (' + h + ' hq a b))'; }
    if (r < 9) return '()';
    if (r < 12) return '(if ' + cond() + ' ' + S(d - 1) + ' ' + S(d - 1) + ')';
    if (r < 13) return '(do ' + S(d - 1) + ' ' + S(d - 1) + ')';
    if (r < 14) { const i = 'i' + (vn++); return '(loop ((' + i + ' (the u64 0)))' + (rnd2(2) ? ' :inv (ok-t t)' : '') + ' (if (< ' + i + ' ' + (1 + rnd2(3)) + ') (do ' + S(d - 1) + ' (recur (+ ' + i + ' 1))) ' + (rnd2(3) ? '()' : S(d - 1)) + '))'; }
    if (r < 15) return '(if (' + pk2(['and', 'or']) + ' ' + cond() + ' (do ' + S(d - 1) + ' ' + pk2(['true', 'false']) + ')) ' + S(d - 1) + ' ())';
    if (r < 16) return '(match ' + cond() + ' (true ' + S(d - 1) + ') (false ' + S(d - 1) + '))';
    return '(try (do ' + S(d - 1) + ' (boom ' + pk2(['a', 'b']) + ') ' + S(d - 1) + ') (catch (e e1) ' + S(d - 1) + '))'; };
  const READ = '(get t (+ ' + K + ' (get t 0)))';
  let s = '(publish (deftype e1 :body (struct (v u64))))\n(publish (defn boom :in ((x u64)) :out (r unit) :eff ((err e1)) :body (if (> x ' + (1 + rnd2(3)) + ') (raise (e1 x)) ())))\n';
  s += '(publish (defspec ok-t :in ((m (arr u64))) :out (r bool) :body ' + (rnd2(2) ? '(<= (get m 0) ' + C + ')' : '(and (<= (get m 0) ' + C + ') (<= (get m 1) 60))') + '))\n';
  const H = 1 + rnd2(3);
  for (let h = 0; h < H; h++) { const nm = 'h' + (hn++); const kind = rnd2(4); const body = S(1 + rnd2(2));
    s += '(publish (defn ' + nm + ' ' + SIGT + ' :out (r unit) :eff (div)' + (kind > 1 ? ' :pre ' + PRE : '') + (kind % 2 ? ' :post (ok-t t)' : '') + ' :body ' + body + '))\n'; helpers.push(nm); }
  const body = '(do ' + Array.from({length: 1 + rnd2(3)}, () => S(2)).join(' ') + ' ' + READ + ')';
  s += '(publish (defn w ' + SIGT + ' :out (r u64) :eff (div)' + (rnd2(5) ? ' :pre ' + PRE : '') + ' :body ' + body + '))\n';
  const init = '(set-at t 0 ' + rnd2(C + 1) + ') (set-at t 1 ' + rnd2(8) + ') ' + Array.from({length: L - 2}, (_, j) => '(set-at t ' + (j + 2) + ' ' + (10 + rnd2(90)) + ')').join(' ');
  s += '(publish (defn top :in ((x u64) (y u64)) :out (r u64) :eff (heap div (err oom)) :body (region g (let ((t (new-arr g ' + L + ' (the u64 0)))) (do ' + init + ' (borrow! t tq (w tq x y)))))))\n';
  return s; };
var gProg11 = () => { vn = 0; const C = 2 + rnd2(4), K = 2 + rnd2(3), L = K + C + 1; const big = C + 1 + rnd2(3); const small = () => String(rnd2(C + 1));
  const SIGT = ':rgn (q) :in ((t (&! q (arr u64))) (a u64) (b u64))';
  const PRE = '(and (>= (len t) ' + L + ') (ok-t t))';
  const cond = () => pk2(['(< a ' + (1 + rnd2(4)) + ')', '(= b ' + rnd2(3) + ')', '(> (get t 1) ' + rnd2(3) + ')', '(< (get t 0) ' + (1 + rnd2(C)) + ')']);
  const val = () => pk2([small(), small(), String(big), String(big), 'a', '(mod b ' + (C + 2) + ')']);
  const RS = () => '(set-at t ' + (K + rnd2(C)) + ' (get t (+ ' + K + ' (get t 0))))';
  const helpers = [];
  const S = (d) => { const r = rnd2(d <= 0 ? 9 : 23);
    if (r < 2) return '(set-at t 0 ' + val() + ')';
    if (r < 3) return '(set-at t ' + pk2(['a', '(mod a 3)', '(mod a 2)', '1', '(mod b ' + L + ')']) + ' ' + pk2(['50', String(big), String(big)]) + ')';
    if (r < 4) return '(let ((n (get t 0))) (if (< n ' + C + ') (set-at t 0 (+ n 1)) ()))';
    if (r < 5) return RS();
    if (r < 8) { if (!helpers.length) return '(set-at t 0 ' + val() + ')'; const h = pk2(helpers); return '(borrow! t hq (' + h + ' hq a b))'; }
    if (r < 9) return '()';
    if (r < 12) return '(if ' + cond() + ' ' + S(d - 1) + ' ' + S(d - 1) + ')';
    if (r < 13) return '(do ' + S(d - 1) + ' ' + S(d - 1) + ')';
    if (r < 14) { const i = 'i' + (vn++); return '(loop ((' + i + ' (the u64 0)))' + (rnd2(2) ? ' :inv (ok-t t)' : '') + ' (if (< ' + i + ' ' + (1 + rnd2(3)) + ') (do ' + S(d - 1) + ' (recur (+ ' + i + ' 1))) ' + (rnd2(3) ? '()' : S(d - 1)) + '))'; }
    if (r < 15) return '(if (' + pk2(['and', 'or']) + ' ' + cond() + ' (do ' + S(d - 1) + ' ' + pk2(['true', 'false']) + ')) ' + S(d - 1) + ' ())';
    if (r < 16) return '(match ' + cond() + ' (true ' + S(d - 1) + ') (false ' + S(d - 1) + '))';
    if (r < 17) return '(try (do ' + S(d - 1) + ' (boom ' + pk2(['a', 'b']) + ') ' + S(d - 1) + ') (catch (e e1) ' + S(d - 1) + '))';
    if (r < 18) return '(set-at t (mod a 2) ' + big + ')';
    if (r < 19) { const i = 'i' + (vn++); return '(loop ((' + i + ' (the u64 0)))' + (rnd2(3) ? '' : ' :inv (ok-t t)') + ' (if (< ' + i + ' 2) (do ' + RS() + ' (set-at t 0 ' + val() + ') (recur (+ ' + i + ' 1))) ()))'; }
    if (r < 20) return '(do (set-at t 0 ' + big + ') (if (' + pk2(['and', 'or']) + ' ' + cond() + ' (do (set-at t 0 ' + small() + ') true)) () ()))';
    if (r < 21) return '(do (set-at t 0 ' + big + ') (match ' + cond() + ' (true (set-at t 0 ' + small() + ')) (false ())))';
    if (r < 22) return '(do (set-at t 0 ' + big + ') (try (do (boom ' + pk2(['a', 'b']) + ') (set-at t 0 ' + small() + ')) (catch (e e1) ())))';
    return '(match ' + cond() + ' (true (set-at t 0 ' + big + ')) (false (set-at t 0 ' + small() + ')))'; };
  const READ = '(get t (+ ' + K + ' (get t 0)))';
  let s = '(publish (deftype e1 :body (struct (v u64))))\n(publish (defn boom :in ((x u64)) :out (r unit) :eff ((err e1)) :body (if (> x ' + (1 + rnd2(3)) + ') (raise (e1 x)) ())))\n';
  s += '(publish (defspec ok-t :in ((m (arr u64))) :out (r bool) :body ' + (rnd2(2) ? '(<= (get m 0) ' + C + ')' : '(and (<= (get m 0) ' + C + ') (<= (get m 1) 60))') + '))\n';
  const H = 1 + rnd2(3);
  for (let h = 0; h < H; h++) { const nm = 'h' + h; const kind = rnd2(4); const body = S(1 + rnd2(2));
    s += '(publish (defn ' + nm + ' ' + SIGT + ' :out (r unit) :eff (div)' + (kind > 1 ? ' :pre ' + PRE : '') + (kind % 2 ? ' :post (ok-t t)' : '') + ' :body ' + body + '))\n'; helpers.push(nm); }
  const body = '(do ' + Array.from({length: 1 + rnd2(3)}, () => S(2)).join(' ') + ' ' + READ + ')';
  s += '(publish (defn w ' + SIGT + ' :out (r u64) :eff (div)' + (rnd2(5) ? ' :pre ' + PRE : '') + ' :body ' + body + '))\n';
  const init = '(set-at t 0 ' + rnd2(C + 1) + ') (set-at t 1 ' + rnd2(8) + ') ' + Array.from({length: L - 2}, (_, j) => '(set-at t ' + (j + 2) + ' ' + (10 + rnd2(90)) + ')').join(' ');
  s += '(publish (defn top :in ((x u64) (y u64)) :out (r u64) :eff (heap div (err oom)) :body (region g (let ((t (new-arr g ' + L + ' (the u64 0)))) (do ' + init + ' (borrow! t tq (w tq x y)))))))\n';
  return s; };
var gProg12 = () => { const s = gProg11(); const key = '(publish (defn top'; const i = s.indexOf(key); const j = s.lastIndexOf(' (get t (+ ', i); if (j < 0) return s;
  return s.slice(0, j) + ' (if (< ' + pk2(['a', 'b']) + ' ' + (1 + rnd2(3)) + ') (set-at t ' + pk2(['a', 'a', 'b']) + ' 99) ())' + s.slice(j); };
var EXTH = "(publish (extern os-argc :in () :out (n u64) :eff (io)))\n(publish (extern os-arg :in ((i u64) (j u64)) :out (c u8) :eff (io)))\n(publish (extern os-open :rgn (p) :in ((path (& p (arr u8))) (flags u64) (mode u64)) :out (fd u64) :eff (fs)))\n(publish (extern os-read :rgn (b) :in ((fd u64) (buf (&! b (arr u8))) (at u64) (n u64)) :out (r u64) :eff (fs)))\n(publish (extern os-write :rgn (b) :in ((fd u64) (buf (& b (arr u8))) (at u64) (n u64)) :out (r u64) :eff (fs)))\n(publish (extern os-close :in ((fd u64)) :out (u unit) :eff (fs)))\n(publish (extern os-exit :in ((code u64)) :out (u unit) :eff (io)))\n(publish (extern os-put :in ((c u64)) :out (u unit) :eff (io)))\n\n";
var vn = 0;
var rnd2 = n => { st32 = (st32 + 0x6D2B79F5) | 0; let t = Math.imul(st32 ^ (st32 >>> 15), 1 | st32); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return (((t ^ (t >>> 14)) >>> 0) % n); };
var st32 = -904884994;
var HP = ["","","","(< a 10)"];
var pk2 = a => a[rnd2(a.length)];
var preM = [["(< a (len s))","(cast u64 (get s a))"],["(<= b a)","(- a b)"],["(> b 0)","(/ a b)"],["(and (>= a 1) (<= a (len s)))","(cast u64 (get s (- a 1)))"],["(and (< a (len s)) (<= b a))","(+% (cast u64 (get s b)) (- a b))"],["(< a 50)","(cast u64 (* (cast u8 a) 5))"],["(not (= b 0))","(mod a b)"],["(or (< a b) (= a b))","(- b a)"],["(< (+ a 2) (len s))","(cast u64 (get s (+ a 2)))"],["(>= (- a 3) b)","(- (- a 3) b)"]];
var gE4 = (env, d, H) => { if (d > 0 && rnd2(3) === 0) return loopT(env, d, H); if (d > 0 && rnd2(4) === 0 && H > 0) return `(h${rnd2(H)} s ${gE4(env, d - 1, H)} ${gE4(env, d - 1, H)})`;
  if (d > 0 && rnd2(2)) { const k = rnd2(4), E = () => gE4(env, d - 1, H); if (k === 0) return `(+% ${E()} ${E()})`; if (k === 1) return `(if ${gC3(env, 1, 0)} ${E()} ${E()})`; if (k === 2) { const v = 'vv' + (vn++); return `(let ((${v} ${E()})) ${gE4(env.concat([v]), d - 1, H)})`; } }
  return gE3(env, d, H); };
var loopT = (env, d, H) => { const i = 'iv' + (vn++), acc = 'cv' + (vn++); const V = pk2(env);
  const invM = [[`(< ${i} (len s))`, `(cast u64 (get s ${i}))`], [`(<= ${i} (len s))`, `(- (len s) ${i})`], [`(and (>= ${i} 1) (<= ${i} (len s)))`, `(cast u64 (get s (- ${i} 1)))`], [`(>= ${i} 1)`, `(- ${i} 1)`], [`(> ${i} 0)`, `(/ ${acc} ${i})`],
    [`(<= ${acc} ${i})`, `(- ${i} ${acc})`], [`(<= ${i} ${V})`, `(- ${V} ${i})`], [`(< ${i} ${V})`, `(- (- ${V} ${i}) 1)`], [`(and (<= ${i} ${V}) (<= ${V} (len s)))`, `(if (= ${i} ${V}) (the u64 0) (cast u64 (get s ${i})))`], [`(< (+ ${i} 1) (len s))`, `(cast u64 (get s (+ ${i} 1)))`]];
  const [inv, use] = pk2(invM); const lim = pk2(['(len s)', '(len s)', V, U(4), '(- (len s) 1)']);
  const cond = pk2([`(>= ${i} ${lim})`, `(= ${i} ${lim})`, `(> ${i} ${lim})`, `(>= (+ ${i} 1) ${lim})`]); const i0 = pk2([U(0), U(0), U(1), V]);
  const nacc = pk2([`(+% ${acc} ${use})`, `(+% ${acc} ${use})`, `(+ ${acc} 1)`, use, acc]);
  const rec = rnd2(4) === 0 ? `(if ${gC3(env.concat([i, acc]), 0, H)} (recur (+ ${i} ${pk2([1, 2])}) ${nacc}) (recur (+ ${i} 1) ${acc}))` : `(recur (+ ${i} ${pk2([1, 1, 1, 2])}) ${nacc})`;
  if (rnd2(5) === 0) return `(loop ((${i} ${pk2([lim, V])}) (${acc} ${U(0)})) :inv ${inv} (if (= ${i} 0) ${acc} (recur (- ${i} 1) ${nacc})))`;
  return `(loop ((${i} ${i0}) (${acc} ${pk2([U(0), U(0), V])})) :inv ${inv} (if (or ${cond} (>= ${i} 40)) ${acc} ${rec}))`; };
var U = k => `(the u64 ${k})`;
var gC3 = (env, d, H) => { const k = rnd2(7); if (d > 0 && k === 0) return `(and ${gC3(env, d - 1, H)} ${gC3(env, d - 1, H)})`; if (d > 0 && k === 1) return `(or ${gC3(env, d - 1, H)} ${gC3(env, d - 1, H)})`; if (d > 0 && k === 2) return `(not ${gC3(env, d - 1, H)})`;
  const T = () => rnd2(3) ? pk2(env) : gE3(env, 0, H); return `(${pk2(['<', '<=', '>', '>=', '=', '!='])} ${T()} ${T()})`; };
var gE3 = (env, d, H) => { if (d > 0 && rnd2(3) === 0) return sharp2(env, H);
  if (d <= 0 || rnd2(6) === 0) return rnd2(3) ? pk2(env) : rnd2(4) ? U(pk2([0, 1, 2, 3, 5, 7, 16])) : '(len s)';
  const k = rnd2(20), E = (e, dd) => gE3(e, dd, H);
  if (k < 4) return `(${pk2(['+', '-'])} ${E(env, d - 1)} ${E(env, d - 1)})`;
  if (k < 6) return rnd2(2) ? `(* ${E(env, d - 1)} ${pk2([2, 3, 10, 1000])})` : `(* ${pk2([2, 5, 7])} ${E(env, d - 1)})`;
  if (k < 7) return `(${pk2(['/', 'mod'])} ${E(env, d - 1)} ${E(env, d - 1)})`;
  if (k < 8) return `(cast u64 (get s ${E(env, d - 1)}))`;
  if (k < 11) return `(if ${gC3(env, 1, H)} ${E(env, d - 1)} ${E(env, d - 1)})`;
  if (k < 13) { const v = 'vv' + (vn++); return `(let ((${v} ${E(env, d - 1)})) ${E(env.concat([v]), d - 1)})`; }
  const i = 'iv' + (vn++), acc = 'cv' + (vn++); const env2 = env.concat([i, acc]); const limS = pk2(['(len s)', '(len s)', pk2(env), '6']); const lim = limS === '6' ? U(6) : limS;
  const invs = [`(<= ${i} ${limS})`, `(< ${i} ${limS})`, `(and (<= ${i} ${limS}) (>= ${i} 1))`, `(and (<= ${i} ${limS}) (<= ${acc} ${i}))`, `(<= ${i} (len s))`, `(< ${i} (len s))`, `(>= ${i} 1)`, `(and (>= ${i} 1) (<= ${i} (len s)))`, `(<= ${acc} ${i})`, `(< ${acc} (len s))`];
  const inv = rnd2(6) === 0 ? '' : ':inv ' + (rnd2(5) ? pk2(invs) : gSpec(env2));
  const accE = rnd2(3) === 0 ? `(+% ${acc} ${E(env2, d - 1)})` : rnd2(2) ? E(env2, d - 1) : `(+% ${acc} ${sharp2([i, i, acc, pk2(env)], H)})`;
  if (rnd2(4) === 0) return `(loop ((${i} ${pk2([lim, lim, E(env, 1)])}) (${acc} ${E(env, 1)})) ${inv} (if (= ${i} 0) ${acc} (recur (- ${i} 1) ${accE})))`;
  const eq = rnd2(3) === 0, cond = eq ? `(= ${i} ${lim})` : pk2([`(>= ${i} ${lim})`, `(>= ${i} ${lim})`, `(> ${i} ${lim})`]); const i0 = eq ? pk2([U(0), U(0), U(1)]) : pk2([U(0), U(0), U(1), E(env, 1)]);
  const step = eq ? '1' : pk2(['1', '1', '2']);
  const body = rnd2(4) === 0 ? `(if ${gC3(env2, 1, H)} (recur (+ ${i} ${step}) ${accE}) (recur (+ ${i} 1) ${acc}))` : `(recur (+ ${i} ${step}) ${accE})`;
  return `(loop ((${i} ${i0}) (${acc} ${E(env, 1)})) ${inv} (if ${cond} ${acc} ${body}))`; };
var sharp2 = (env, H) => { const V = () => pk2(env), k = rnd2(13);
  if (k === 0) return `(cast u64 (get s ${V()}))`; if (k === 1) return `(cast u64 (get s (- ${V()} 1)))`; if (k === 2) return `(- ${V()} ${V()})`; if (k === 3) return `(- ${V()} 1)`;
  if (k === 4) return `(/ ${V()} ${V()})`; if (k === 5) return `(- (len s) ${V()})`;
  if (k === 6) { const m = 'mv' + (vn++); return `(let ((${m} (cast% u8 ${V()}))) (cast u64 (* ${m} ${pk2([2, 3])})))`; }
  if (k === 7) { const m = 'mv' + (vn++); return `(let ((${m} (cast% u8 ${V()}))) (if (< ${m} ${pk2([100, 128, 129])}) (cast u64 (* ${m} 2)) (the u64 0)))`; }
  if (k === 8) return `(* ${V()} ${pk2([1000, 3])})`;
  if (k === 9) { const m = 'mv' + (vn++); return `(let ((${m} (cast% i8 ${V()}))) (cast% u64 (* ${pk2([2, 1])} ${m})))`; }
  if (H > 0) { const h = rnd2(H), x = V(), y = V(); const call = `(h${h} s ${x} ${y})`; if (k === 10 || !HP[h]) return call;
    const g = HP[h].split(' a').join(' ' + x).split(' b').join(' ' + y); return `(if ${g} ${call} (the u64 0))`; }
  return `(+ ${V()} ${pk2([1, 2])})`; };
var gSpec = (env, d = 2) => { const k = rnd2(8); if (d > 0 && k === 0) return `(and ${gSpec(env, d - 1)} ${gSpec(env, d - 1)})`; if (d > 0 && k === 1) return `(or ${gSpec(env, d - 1)} ${gSpec(env, d - 1)})`; if (d > 0 && k === 2) return `(not ${gSpec(env, d - 1)})`;
  return `(${pk2(['<', '<=', '>', '>=', '=', '!='])} ${gT(env)} ${gT(env)})`; };
var gT = env => { const v = pk2(env); const k = rnd2(6); return k < 3 ? v : k === 3 ? String(pk2([0, 1, 2, 3, 5, 8, 20])) : k === 4 ? '(len s)' : `(${pk2(['+', '-'])} ${v} ${pk2([1, 2, 3])})`; };
var HU = [["(- X v)"],["(- v 1)","(- (- v X) 1)"],["(- (len s) v)"],["(- 19 v)"]];
var postT = [["","(<= r a)",["(if (< a b) a b)","b","(if (< b a) b a)","(if (< a 5) a (the u64 5))"],["(- X v)"]],["","(< r (len s))",["(if (< a (len s)) a (the u64 0))","(if (< a (len s)) a (if (< b (len s)) b a))"],["(cast u64 (get s v))"]],["(> (len s) 0)","(< r (len s))",["(if (< a (len s)) a (the u64 0))","(if (<= a (len s)) a (the u64 0))"],["(cast u64 (get s v))"]],["","(>= r 1)",["(if (= a 0) (the u64 1) a)","a","(if (= a 0) b a)"],["(/ X v)","(- v 1)"]],["","(and (>= r a) (>= r b))",["(if (< a b) b a)","(if (< a b) a b)"],["(- v Y)","(- v X)"]],["","(= r (+ a 1))",["(+ a 1)","(+ a 2)"],["(- v 1)","(- (- v X) 1)"]],["","(<= r 100)",["(if (< a 100) a (the u64 100))","(if (< a 200) a (the u64 100))"],["(cast u64 (* (cast u8 v) 2))"]],["(< a 10)","(< r 20)",["(+ a 5)","(+ a 10)"],["(- 19 v)"]],["","(<= r a)",["(if (or (= a 0) (> a 50)) a (let ((k (SELF s (- a 1) b))) k))","(if (or (= a 0) (> a 50)) b (let ((k (SELF s (- a 1) b))) k))"],["(- X v)"]],["","(<= r (len s))",["(loop ((i (the u64 0))) :inv (<= i (len s)) (if (or (= i (len s)) (= i a)) i (recur (+ i 1))))","(loop ((i (the u64 0))) :inv (<= i (len s)) (if (or (>= i (len s)) (= i a)) i (recur (+ i 2))))"],["(- (len s) v)"]]];
var gProg6 = () => { vn = 0; const SIG = ':rgn (q) :in ((s (& q (arr u8))) (a u64) (b u64)) :out (r u64) :eff (div)';
  const L = rnd2(3) ? rnd2(40) : rnd2(200); const ka = pk2([2, 3, 5, 8, 12, 20]), kb = pk2([2, 4, 6, 10, 16]);
  const la = rnd2(3) === 0 ? pk2([1, 2, 3]) : 0;
  const conds = ['(< a ' + ka + ')', '(< b ' + kb + ')']; if (la) conds.push('(>= a ' + la + ')'); if (rnd2(2)) conds.push('(>= (len s) ' + pk2([L, L, Math.max(0, L - 1), L + 1, Math.floor(L / 2)]) + ')');
  const cond = '(and ' + conds.join(' ') + ')'; const body = gE6(['a', 'b'], 3 + rnd2(2));
  let s = '';
  if (rnd2(2)) { s += '(publish (defn h ' + SIG + ' :pre ' + cond + ' :body ' + body + '))\n';
    s += '(publish (defn w ' + SIG + ' :body ' + (rnd2(2) ? '(if ' + cond + ' (h s a b) (the u64 1))' : '(h s a b)') + '))\n'; }
  else s += '(publish (defn w ' + SIG + ' :body (if ' + cond + ' ' + body + ' (the u64 1))))\n';
  const sets = Array.from({length: Math.min(L, 12)}, (_, j) => '(set-at t ' + j + ' ' + (rnd2(3) ? rnd2(8) : rnd2(256)) + ')').join(' ');
  s += '(publish (defn top :in ((x u64) (y u64)) :out (r u64) :eff (heap div (err oom)) :body (region g (let ((t (new-arr g ' + L + ' (the u8 ' + rnd2(6) + ')))) (do ' + sets + ' (borrow t s (w s x y)))))))\n';
  return s; };
var gE6 = (vars, d) => { const C = () => '(the u64 ' + pk2([0, 1, 2, 3, 4, 5, 7, 8, 12, 16, 31]) + ')';
  if (d <= 0 || rnd2(5) === 0) return rnd2(3) ? pk2(vars) : C();
  const E = () => gE6(vars, d - 1); const r = rnd2(20);
  if (r < 4) return '(+ ' + E() + ' ' + E() + ')';
  if (r < 6) return '(- ' + E() + ' ' + E() + ')';
  if (r < 9) return '(* ' + E() + ' ' + E() + ')';
  if (r < 11) return '(* ' + pk2([2, 3, 4, 9]) + ' ' + E() + ')';
  if (r < 13) { const v = 'lv' + (vn++); return '(let ((' + v + ' ' + E() + ')) ' + gE6(vars.concat([v, v]), d - 1) + ')'; }
  if (r < 16) return '(cast u64 (get s ' + E() + '))';
  if (r < 17) return '(if (< ' + E() + ' ' + C() + ') ' + E() + ' ' + E() + ')';
  if (r < 18) return '(do ' + E() + ' ' + E() + ')';
  const T = pk2(['u8', 'u8', 'u16', 'u32', 'i8', 'i16', 'i64']); const op = pk2(['+', '-', '*', '+', '*']);
  return '(cast u64 (' + op + ' (cast ' + T + ' ' + E() + ') (cast ' + T + ' ' + E() + ')))'; };
var gT7 = (d, A, B) => { // returns {s, lo, hi}
  if (d <= 0 || rnd2(6) === 0) { const r = rnd2(5); if (r < 2) return {s: 'a', lo: A[0], hi: A[1]}; if (r < 4) return {s: 'b', lo: B[0], hi: B[1]}; const c = rnd2(9); return {s: U6(c), lo: c, hi: c}; }
  for (;;) { const x = gT7(d - 1, A, B), y = gT7(d - 1, A, B); const r = rnd2(10);
    if (r < 4) return {s: '(+ ' + x.s + ' ' + y.s + ')', lo: x.lo + y.lo, hi: x.hi + y.hi};
    if (r < 7) return {s: '(* ' + x.s + ' ' + y.s + ')', lo: x.lo * y.lo, hi: x.hi * y.hi};
    if (x.lo >= y.hi) return {s: '(- ' + x.s + ' ' + y.s + ')', lo: x.lo - y.hi, hi: x.hi - y.lo};
    if (r === 9) { const c = y.hi + rnd2(3); return {s: '(- (+ ' + x.s + ' ' + U6(c) + ') ' + y.s + ')', lo: x.lo + c - y.hi, hi: x.hi + c - y.lo}; } } };
var U6 = n => '(the u64 ' + n + ')';
var gProg13 = () => { const s = gProg11(); const key = '(publish (defn top'; const i = s.indexOf(key); const j = s.lastIndexOf(' (get t (+ ', i); if (j < 0) return s;
  const V = () => rnd2(10), K = () => 1 + rnd2(4);
  const wr = () => pk2(['(set-at t 0 ' + V() + ')', '(set-at t 0 ' + V() + ')', '(set-at t 0 a)', '()', '(if (< b 3) (set-at t b 99) ())']);
  const c = rnd2(5); let x;
  if (c === 0) x = '(if (and (< a ' + K() + ') (do ' + wr() + ' true)) () ())';
  else if (c === 1) x = '(if (and (do ' + wr() + ' true) (< a ' + K() + ') (do ' + wr() + ' true)) () ())';
  else if (c === 2) x = '(if (or (< a ' + K() + ') (do ' + wr() + ' false) (do ' + wr() + ' false)) () ())';
  else x = '(match (the col13 (if (< a ' + K() + ') col13.red (if (< b ' + K() + ') (col13.blue b) col13.green))) (col13.red ' + wr() + ') ((col13.blue k) ' + pk2([wr(), '(set-at t 0 k)']) + ') (_ ' + wr() + '))';
  return '(publish (deftype col13 :body (enum (red) (green) (blue u64))))\n' + s.slice(0, j) + ' ' + x + s.slice(j); };
const XS = [0,1,2,3,4,5,6,7,9,130,300];
const YS = [0,1,2,3,5,6,8,200,"4611686018427387904"];
const GENS = { g4: gProg4, g5: gProg5, g6: gProg6b, g7: gProg7, g8: gProg8, g9: gProg9, g10: gProg10, g11: gProg11, g12: gProg12, g13: gProg13 };

// ---- one generator against one kic ----
const fuzz = async (kic, N, targets, G, tag) => { const st = { ok: 0, ab: 0, diff: 0, skip: 0, rej: 0, both: 0, kicerr: 0, ex: [] };
  // the programs and their arguments are drawn before anything runs, so that they do not depend on what finishes first
  const progs = Array.from({ length: N }, () => ({ p: G(), xy: Array.from({ length: 4 }, () => [pk2(XS), pk2(YS)]) }));
  await Promise.all(progs.map(async ({ p, xy }, i) => { const f = dir + "/" + tag + "-" + i;
    for (let k = 0; k < 4; k++) { const [x, y] = xy[k];
      fs.writeFileSync(f + ".r.ki", EXTH + p + "(run top " + x + " " + y + ")\n");
      fs.writeFileSync(f + ".ki", EXTH + p + "(publish (defn kic-main :in () :out (code u64) :eff (heap div (err oom)) :body (+% (mod (top " + x + " " + y + ") 200) 10)))\n");
      const ro = (await sh("rm -rf " + q(f + ".st") + "; timeout 5 target/debug/ki -s " + q(f + ".st") + " < " + q(f + ".r.ki") + " 2>&1; rm -rf " + q(f + ".st"))).out;
      const r = (ro.match(/^\((returned|aborted)[^\n]*/m) || [""])[0]; const m = r.match(/^\(returned (\d+)\)/);
      const want = m ? String(Number(BigInt(m[1]) % 200n) + 10) : /^\(aborted/.test(r) ? "3" : null;
      if (!want) { if (/severity error/.test(ro)) {
        // a wrong program (the generators make a few): kic must refuse it too
        const o = (await sh(q(kic) + " arm64 " + q(f + ".ki") + " " + q(f + ".bin-x") + " 2>&1")).out;
        if (/severity error/.test(o)) st.both++; else { st.rej++; if (st.ex.length < 3) st.ex.push({ why: "the Rust implementation refuses the program, kic does not", file: f + ".r.ki" }); }
        break; } st.skip++; continue; }
      for (const t of targets) { const o = (await sh(q(kic) + " " + t + " " + q(f + ".ki") + " " + q(f + ".bin-" + t) + " stats 2>&1; timeout 5 " + q("./" + f + ".bin-" + t) + " >/dev/null 2>&1; echo \"exit=$?\"")).out;
        const e = (o.match(/exit=(\d+)/) || [])[1];
        if (!/checks \d+, left out \d+/.test(o)) { st.kicerr++; if (st.ex.length < 3) st.ex.push({ why: "kic fails", out: o.slice(0, 200), file: f + ".ki" }); continue; }
        if (e === "124") { st.skip++; continue; }
        if (e === want) { st.ok++; if (want === "3") st.ab++; } else { st.diff++; if (st.ex.length < 3) { const keep = f + ".differs-" + t + ".ki"; fs.copyFileSync(f + ".ki", keep); st.ex.push({ why: "differ", target: t, want, got: e, x, y, file: keep }); } } } } }));
  return st; };
const line = st => "ok=" + st.ok + " (stopped by a check: " + st.ab + ") differ=" + st.diff + " refused by both=" + st.both + " refused by Rust only=" + st.rej + " kic-failed=" + st.kicerr + " skipped=" + st.skip;

// ---- the numbers of the proof tests, as build-kic.sh checks them ----
const proofDiffs = async (kic, od = dir) => { const bad = [];
  const rows = fs.readFileSync("examples/kic-tests/proof/expected.txt", "utf8").split("\n").filter(l => l.trim()).map(l => l.trim().split(/\s+/));
  await Promise.all(rows.map(async ([n, m, name], i) => {
    const o = (await sh(q(kic) + " arm64 examples/kic-tests/proof/" + name + ".ki " + q(od + "/proof-" + i + ".bin") + " stats 2>&1")).out.trim();
    if (o !== "kic: checks " + n + ", left out " + m) bad.push(name); }));
  return bad; };

// The tests of function types with :pre and :post (ct-*), of macros (mac-*), of where recur may stand (recur-*) and of
// which definition a name stands for (name-*): what
// such a program gives when run, and that the wrong ones (bad/ct-bad-*, bad/recur-*) are refused. A spoiled compiler may
// count the checks right and still call the wrong entry.
const ctDiffs = async (kic, od = dir) => { const bad = [];
  const rows = fs.readFileSync("examples/kic-tests/expected.txt", "utf8").split("\n").filter(l => l.trim()).map(l => l.trim().split(/\s+/)).filter(r => r[1].startsWith("ct-") || r[1].startsWith("mac-") || r[1].startsWith("recur-") || r[1].startsWith("name-") || r[1] === "fns-many");
  for (const tg of ["arm64", "riscv64", "x86_64"]) await Promise.all(rows.map(async ([code, name]) => { const out = od + "/ct-" + tg + "-" + name + ".bin"; fs.rmSync(out, { force: true });
    await sh(q(kic) + " " + tg + " examples/kic-tests/" + name + ".ki " + q(out) + " 2>&1");
    if (!fs.existsSync(out) || (await sh(q(out) + " > /dev/null 2>&1")).code !== Number(code)) bad.push(name + " (" + tg + ")"); }));
  const wrong = fs.readdirSync("examples/kic-tests/bad").filter(f => (f.startsWith("ct-bad-") || f.startsWith("recur-")) && f.endsWith(".ki"));
  await Promise.all(wrong.map(async f => { const out = od + "/ctb-" + f + ".bin"; fs.rmSync(out, { force: true });
    await sh(q(kic) + " arm64 examples/kic-tests/bad/" + f + " " + q(out) + " 2>&1");
    if (fs.existsSync(out)) bad.push("bad/" + f.slice(0, -3)); }));
  return bad; };

// What a refusal says (diag/*): the code, the line and the column, the types.
const diagDiffs = async (kic, od = dir) => { const bad = [];
  const fsx = fs.readdirSync("examples/kic-tests/diag").filter(f => f.endsWith(".ki"));
  await Promise.all(fsx.map(async f => { const r = await sh("timeout 10 " + q(kic) + " arm64 examples/kic-tests/diag/" + f + " " + q(od + "/dg-" + f + ".bin") + " 2>&1");
    if (r.code !== 1 || r.out.trim() !== fs.readFileSync("examples/kic-tests/diag/" + f.slice(0, -3) + ".expected", "utf8").trim()) bad.push("diag/" + f.slice(0, -3)); }));
  const pv = fs.readdirSync("examples/kic-tests/prove").filter(f => f.endsWith(".ki"));
  await Promise.all(pv.map(async f => { const r = await sh("timeout 10 " + q(kic) + " arm64 examples/kic-tests/prove/" + f + " " + q(od + "/pv-" + f + ".bin") + " prove 2>&1");
    if (r.code !== 0 || r.out.trim() !== fs.readFileSync("examples/kic-tests/prove/" + f.slice(0, -3) + ".expected", "utf8").trim()) bad.push("prove/" + f.slice(0, -3)); }));
  return bad; };

// ---- ways to spoil the prover: function, the text to replace (once in that function), the wrong text ----
// Not here: spoiling the checks of templates in gen-tmpl and gen (unq, unq*, quasi out of place) and of a binding in
// gen-let. Since shape-at checks the form of every definition first, those mistakes are reported there, and the
// checks in gen only keep the compiler from going on with a form it cannot compile: no test can see them.
const MUTANTS = [
 [
  "in-bounds",
  "(sle (sadd (sadd b2 (deref (. ks ivhi))) 1) 0)",
  "(sle (sadd b2 (deref (. ks ivhi))) 0)"
 ],
 [
  "gen",
  "                  (set! (. ks ivkeep) 0)\n                  (set! (. ks ivk) 0))",
  "                  (set! (. ks ivkeep) 0)\n                  (set! (. ks ivkeep) 0))"
 ],
 [
  "iv-join",
  "(set! (. ks ivhi) (if (< u1 u2) u2 u1))",
  "(set! (. ks ivhi) (if (< u1 u2) u1 u2))"
 ],
 [
  "cell-store",
  "(borrow! ks ksq (cell-kill ksq ra 0 4611686018427387904))",
  "()"
 ],
 [
  "cell-call",
  "(if (or (= pt 11) (= pt 13) (>= pt 50000))",
  "(if (= pt 999)"
 ],
 [
  "cell-call",
  "(if (and (>= pt 20000) (< pt 30000))",
  "(if (= pt 999)"
 ],
 [
  "cell-if",
  "(if (or (> sl sh) (> ol oh))",
  "(if (> sl sh)"
 ],
 [
  "cell-store",
  "(borrow! ks ksq (cell-kill ksq ra ixl ixu))",
  "()"
 ],
 [
  "cell-call",
  "(if (or (= (get (. ks fpost) ci) 0) (!= (get (. ks fpostbad) (+ (* 2 ci) (deref (. ks rescopy)))) 0))",
  "(if (= (get (. ks fpost) ci) 0)"
 ],
 [
  "cell-loop",
  "(if (and (> (get (. ks cwr) i) mc0) (< id 800))",
  "(if (and (> mc0 mc0) (< id 800))"
 ],
 [
  "cell-loop",
  "(if (!= (bit-and (shr mask i) 1) 0)\n                            (borrow! ks ksq (cell-set ksq i 1 0))",
  "(if (!= mask mask)\n                            (borrow! ks ksq (cell-set ksq i 1 0))"
 ],
 [
  "cell-seq",
  "(borrow! ks ksq (snap-join ksq d 0))",
  "()"
 ],
 [
  "cell-seq",
  "(borrow! ks ksq (snap-join ksq d 1))",
  "()"
 ],
 [
  "cell-match",
  "(borrow! ks ksq (snap-load ksq d))",
  "()"
 ],
 [
  "cell-match",
  "(borrow! ks ksq (snap-join ksq (+ d 1) 0))",
  "()"
 ],
 [
  "snap-join",
  "(or (> sl sh) (> ol oh))",
  "(> sl sh)"
 ],
 [
  "iv-arith",
  "(if (and (!= ok 3) (< hi2 1152921504606846975) (or (= h 4611686018427387904) (<= hi2 h))) 2 1)",
  "(if (and (!= ok 3) (or (= h 4611686018427387904) (<= hi2 h))) 2 1)"
 ],
 [
  "iv-arith",
  "(if (= w 45) (- ua lb)",
  "(if (= w 45) (- ua ub)"
 ],
 [
  "iv-cmp",
  "(if (and (< ua 1152921504606846975) (< ua lb)) 1 0)",
  "(if (and (< ua 1152921504606846975) (<= ua lb)) 1 0)"
 ],
 [
  "iv-cmp",
  "(if (and (< ub 1152921504606846975) (<= ub la)) 1 0)",
  "(if (and (< ub 1152921504606846975) (<= lb la)) 1 0)"
 ],
 [
  "iv-arith",
  "(if (and (!= ok 3) (< hi2 1152921504606846975) (or (= h 4611686018427387904) (<= hi2 h))) 2 1)",
  "2"
 ],
 [
  "iv-arith",
  "(if (and (!= ok 3) (< hi2 1152921504606846975)",
  "(if (and (< hi2 1152921504606846975)"
 ],
 [
  "iv-arith",
  "(if (and un (< ua 1152921504606846975) (>= ua lb)) 3 0)",
  "(if (and (< ua 1152921504606846975) (>= ua lb)) 3 0)"
 ],
 [
  "gen-call",
  "(= (deref (. ks sfown)) p)",
  "(= p p)"
 ],
 [
  "gen-set",
  "(do (borrow! ks ksq (cell-kill-refs ksq)) 0)",
  "0"
 ],
 [
  "cell-call",
  "(borrow! ks ksq (cell-kill-refs ksq))",
  "()"
 ],
 [
  "cell-call",
  "(do (borrow! ks ksq (cell-kill ksq rt 0 4611686018427387904))",
  "(do ()"
 ],
 [
  "cmp-iv",
  "(do (borrow! ks ksq (cmp-half ksq w x ca hi 0)) (borrow! ks ksq (cmp-half ksq w x ca lo 1)))",
  "(do (borrow! ks ksq (cmp-half ksq w x ca lo 0)) (borrow! ks ksq (cmp-half ksq w x ca hi 1)))"
 ],
 [
  "cmp-iv",
  "(do (borrow! ks ksq (cmp-half ksq w x ca lo 0)) (borrow! ks ksq (cmp-half ksq w x ca hi 1)))",
  "(do (borrow! ks ksq (cmp-half ksq w x ca hi 0)) (borrow! ks ksq (cmp-half ksq w x ca lo 1)))"
 ],
 [
  "cmp-half",
  "(borrow! ks ksq (reg-add ksq 0 x 256 d 0)) (borrow! ks ksq (reg-add ksq 1 256 x e1 0))",
  "(borrow! ks ksq (reg-add ksq 0 x 256 d1 0)) (borrow! ks ksq (reg-add ksq 1 256 x e1 0))"
 ],
 [
  "fn-forget",
  "(borrow! ks ksq (cell-kill ksq 1000000 0 0))",
  "()"
 ],
 [
  "cell-cond",
  "(if (= neg 0) op0 (if (= op0 60) 15678",
  "(if (= neg 0) op0 (if (= op0 60) 60"
 ],
 [
  "cell-cond",
  "(if (= op 60) (- u2 1)",
  "(if (= op 60) u2"
 ],
 [
  "cell-cond",
  "(if (= op 62) (+ l2 1)",
  "(if (= op 62) l2"
 ],
 [
  "cell-cond",
  "(if (or (= cp 0) (!= (deref (. ks ccpos)) cp))",
  "(if (= cp 0)"
 ],
 [
  "gen-if",
  "(the u64 (if (= t1 5) 3 (if (= t2 5) 4 2)))",
  "(the u64 (if (= t1 5) 4 (if (= t2 5) 3 2)))"
 ],
 [
  "gen-binop",
  "(the u64 (if (= w 60) 62 (if (= w 62) 60 (if (= w 15676) 15678 (if (= w 15678) 15676 w)))))",
  "w"
 ],
 [
  "gen-deref",
  "(set! (. ks rdcell) (bit-or (shl rfr 8) rfi))",
  "(set! (. ks rdcell) (bit-or (shl rfr 8) 0))"
 ],
 [
  "val-call",
  "(if (= ok 1) (do (set! (. ks proved) (+ (deref (. ks proved)) 1)) 1) 0)",
  "(do (set! (. ks proved) (+ (deref (. ks proved)) 1)) 1)"
 ],
 [
  "val-call",
  "(!= (bit-and (shr (deref (. ks tpostbad)) ci) 1) 0)",
  "false"
 ],
 [
  "form-same",
  "(if (or (= pe p) (= qe q) (!= ka kb) (and (= ka 1000000)",
  "(if (or (= pe p) (= qe q) (and (= ka 1000000)"
 ],
 [
  "fn-fits",
  "(if (or (= tp 0) (form-same src tp",
  "(if (or true (form-same src tp"
 ],
 [
  "fnty-intern",
  "(if (and (borrow! ks ksq (fnty-same ksq (* 24 i) (* 24 n) 21)) (borrow! ks ksq (ctr-same src ksq (* 24 i) (* 24 n))))",
  "(if (borrow! ks ksq (fnty-same ksq (* 24 i) (* 24 n) 21))"
 ],
 [
  "call-ind",
  "(if (= tr 1) 3506442768 3506438672)",
  "(if (= tr 1) 3506438672 3506442768)"
 ],
 [
  "call-ind",
  "(if (= tr 1) 4290969831 196839)",
  "(if (= tr 1) 196839 4290969831)"
 ],
 [
  "fn-arg",
  "(if (not (and (borrow! ks ksq (fnty-same ksq a b 12)) (borrow! ks ksq (ctr-same src ksq a b))))",
  "(if (not (borrow! ks ksq (fnty-same ksq a b 12)))"
 ],
 [
  "deftype-at",
  "(if (or (not (is-fn ft)) (borrow! ks ksq (ty-names ksq ft ti))) (borrow ks ksq (diag ksq 41 b1 0 0)) ())",
  "(if (not (is-fn ft)) (borrow ks ksq (diag ksq 41 b1 0 0)) ())"
 ],
 [
  "say-where",
  "(recur (+ i 1) (+ ln 1) (the u64 1))",
  "(recur (+ i 1) (+ ln 1) (the u64 0))"
 ],
 [
  "use-var",
  "47 8)) pos (+ k 1) 0))",
  "47 6)) pos (+ k 1) 0))"
 ],
 [
  "assert-at",
  "(borrow! ks ksq (spec-walk src ksq a nl 0 0)))))",
  "(borrow! ks ksq (spec-walk src ksq a nl 1 0)))))"
 ],
 [
  "assert-at",
  "(let ((r (borrow! ks ksq (spec-walk src ksq a nl 0 1)))) ()))",
  "(let ((r (borrow! ks ksq (spec-walk src ksq a nl 1 1)))) ()))"
 ],
 [
  "use-at",
  "(let ((ok (the u64 (if (= pre 0) 1 (borrow! ks ksq (spec-walk src ksq pre nl 0 0))))))",
  "(let ((ok (the u64 (if (= pre 0) 1 (borrow! ks ksq (spec-walk src ksq pre nl 1 0))))))"
 ],
 [
  "use-at",
  "(if (and (!= (get (. ks lems) (+ 5 (* 8 li))) 0) (or (!= li (deref (. ks nlem)))",
  "(if (and (!= (get (. ks lems) (+ 5 (* 8 li))) 7) (or (!= li (deref (. ks nlem)))"
 ],
 [
  "lemma-walk",
  "(if (= (borrow! ks ksq (spec-walk src ksq post nl 0 0)) 1) () (set! (. ks lembad) 1))",
  "(if (= (borrow! ks ksq (spec-walk src ksq post nl 0 0)) 1) () (set! (. ks lembad) 0))"
 ],
 [
  "spec-params",
  "(if (or (= tw 7630441) (!= el 0)) 7 (if",
  "(if (or (= tw 7630441) (!= el 0)) 1 (if"
 ],
 [
  "lemma-walk",
  "(let ((c2 (borrow! ks ksq (spec-walk src ksq a nl 1 1))))",
  "(let ((c2 (borrow! ks ksq (spec-walk src ksq a nl 0 1))))"
 ],
 [
  "app-kill",
  "(recur (+ j 1) (the u64 (if (or (and (= k 3) (or (= mode 2) (= x v)))",
  "(recur (+ j 1) (the u64 (if (or (and (= k 3) (= mode 7))"
 ],
 [
  "gen-loop",
  "(if (= (deref (. ks inv)) 0) (borrow! ks ksq (app-kill ksq 2 0)) ())",
  "(if (= (deref (. ks inv)) 0) () ())"
 ],
 [
  "meas-down",
  "(let ((dv (the u64 (if (= good 1) (borrow! ks ksq (holds2 ksq 60 lx lc rx rc nl)) 0))))",
  "(let ((dv (the u64 (if (= good 1) (borrow! ks ksq (holds2 ksq 15676 lx lc rx rc nl)) 0))))"
 ],
 [
  "meas-down",
  "(recur (skip-form src t) ev (bit-and nn dv))",
  "(recur (skip-form src t) ev dv)"
 ],
 [
  "meas-down",
  "(= (the u64 (if (< a0 128) (if (>= a0 bound) 1 0) (if (< a0 256) (if (>= (- a0 128) bound) 1 0) 0))) 0) (= (the u64 (if (< b0 128) (if (>= b0 bound) 1 0) (if (< b0 256) (if (>= (- b0 128) bound) 1 0) 0))) 0)",
  "(= (the u64 (if (< a0 128) (if (>= a0 1000) 1 0) (if (< a0 256) (if (>= (- a0 128) 1000) 1 0) 0))) 0) (= (the u64 (if (< b0 128) (if (>= b0 1000) 1 0) (if (< b0 256) (if (>= (- b0 128) 1000) 1 0) 0))) 0)"
 ],
 [
  "meas-term",
  "(set! (. ks mb) (the u64 (if (= k2 2) x2 256)))",
  "(set! (. ks mb) (the u64 (if (= k2 2) 256 x2)))"
 ],
 [
  "qsame",
  "(if (and (= nx ny) (> nx 0) (same src x y nx)) 1 0)",
  "(if (and (= nx ny) (> nx 0)) 1 0)"
 ],
 [
  "q-lit",
  "(if (and (!= bl 0) (< (qb-index src bl p (- (sym-end src p) p)) 8)) 1 0)",
  "(if (and (!= bl 0) (< (qb-index src bl p (- (sym-end src p) p)) 8)) 0 0)"
 ],
 [
  "lemma-walk",
  "(let ((held (the u64 (if (= nd 1000000) 0 (borrow! ks ksq (q-holds ksq nd 0 nl))))))",
  "(let ((held (the u64 (if (= nd 1000000) 0 1))))"
 ],
 [
  "lemma-walk",
  "(let ((ok (the u64 (if (and (= kn 1) (= (deref (. ks lembad)) 0) (!= lp 0)) 1 0))))",
  "(let ((ok (the u64 (if (and (= kn 1) (!= lp 0)) 1 0))))"
 ],
 [
  "spec-walk",
  "(if (!= o q) (let ((rr (borrow! ks ksq (spec-walk src ksq o nl (- 1 neg) 1)))) ()) ())",
  "(if (!= o q) (let ((rr (borrow! ks ksq (spec-walk src ksq o nl neg 1)))) ()) ())"
 ],
 [
  "spec-walk",
  "(the u64 (if (= cnt 1) last 0))",
  "(the u64 (if (>= cnt 1) last 0))"
 ],
 [
  "inst-at",
  "(if (or (= nd 1000000) (and (= want 0) (= (borrow! ks ksq (q-holds ksq nd 0 nl)) 0)))",
  "(if (= nd 1000000)"
 ],
 [
  "quant-node",
  "(if (and (= (get (. ks apps) e) kind)",
  "(if (and (= kind kind)"
 ],
 [
  "spec-term",
  "(set-at (. ks syms) 2203 2) (set-at (. ks syms) 2204 ix) (set-at (. ks syms) 2205 ic)",
  "(set-at (. ks syms) 2203 2) (set-at (. ks syms) 2204 ix) (set-at (. ks syms) 2205 0)"
 ],
 [
  "gen-get",
  "(if (= nd 1000000) () (borrow! ks ksq (sym-set ksq 2 nd 0)))",
  "(if (= nd 1000000) () (borrow! ks ksq (sym-set ksq 2 nd 1)))"
 ],
 [
  "node-diff",
  "(if (and (!= w2 4611686018427387904) (sle w2 (-% c1 c2))) (recur (+ j 1)) (the u64 4611686018427387904))",
  "(if true (recur (+ j 1)) (the u64 4611686018427387904))"
 ],
 [
  "fact-holds",
  "(= c (-% (-% e1 fc) e2))",
  "(= c (-% (+% e1 fc) e2))"
 ],
 [
  "push-fact",
  "(set-at (. ks facts) (+ 2 (* 4 top)) c) (set-at (. ks facts) (+ 3 (* 4 top)) 1)",
  "(set-at (. ks facts) (+ 2 (* 4 top)) c) (set-at (. ks facts) (+ 3 (* 4 top)) 0)"
 ],
 [
  "inv-case",
  "(let ((rr (borrow! ks ksq (spec-walk src ksq c nl neg 1)))) ())",
  "(let ((rr (borrow! ks ksq (spec-walk src ksq c nl 0 1)))) ())"
 ],
 [
  "unfold-at",
  "(if (and (!= pre 0) (= (deref (. ks copy)) 0) (= quiet 0))",
  "(if (and (!= pre 0) (= (deref (. ks copy)) 0))"
 ],
 [
  "app-intern",
  "(= (borrow! ks ksq (node-diff ksq (+ 257 i) (+ 257 n) nl)) 0))",
  "(= (borrow! ks ksq (node-diff ksq (+ 257 i) (+ 257 n) nl)) 1000000))"
 ],
 [
  "node-diff",
  "(= (get (. ks apps) bx) 1) (= (get (. ks apps) by) 1) (= (get (. ks apps) (+ bx 1)) (get (. ks apps) (+ by 1)))",
  "(= (get (. ks apps) bx) 1) (= (get (. ks apps) by) 1)"
 ],
 [
  "program",
  "(set! (. ks npub) (- (deref (. ks npub)) 1))",
  "(set! (. ks npub) (deref (. ks npub)))"
 ],
 [
  "dec-walk",
  "(let ((ls (borrow! ks ksq (tri-cmp ksq 60 k1 x1 c1 nl))))",
  "(let ((ls (borrow! ks ksq (tri-cmp ksq 15676 k1 x1 c1 nl))))"
 ],
 [
  "use-at",
  "(let ((ls (borrow! ks ksq (tri-cmp ksq 60 k1 x1 c1 nl))))",
  "(let ((ls (borrow! ks ksq (tri-cmp ksq 15676 k1 x1 c1 nl))))"
 ],
 [
  "use-at",
  "(let ((nn (borrow! ks ksq (tri-cmp ksq 15676 1 0 0 nl))))",
  "(let ((nn (the u64 1)))"
 ],
 [
  "unfold-at",
  "(borrow! ks ksq (push-fact ksq nd gb gh 0 nl))",
  "(borrow! ks ksq (push-fact ksq nd gb gl 0 nl))"
 ],
 [
  "defn-at",
  "(if (= (get (. ks fpostbad) (* 2 nf)) 0)",
  "(if (< (get (. ks fpostbad) (* 2 nf)) 2)"
 ],
 [
  "inv-fail",
  "(if (and (= (get (. ks linv) idx) kind) (= (deref (. ks strict)) 1)",
  "(if (and (!= (get (. ks linv) idx) 0) (= (deref (. ks strict)) 1)"
 ],
 [
  "inv-fail",
  "(set-at (. ks linv) idx kind)",
  "(set-at (. ks linv) idx 1)"
 ],
 [
  "program",
  "(rq (the u64 (if (= hk 1) 2272",
  "(rq (the u64 (if (= hk 1) 2144"
 ],
 [
  "program",
  "(if (and (!= seen 0) (<= fi last))",
  "(if (and (!= seen 0) (< fi last))"
 ],
 [
  "skip-form",
  "(recur (+ i 1) (+ d 1) (if (= d 1) i lc))",
  "(recur (+ i 1) (+ d 1) lc)"
 ],
 [
  "skip-form",
  "(if (and (= (peek src q) 0) (or (= q (+ i 1)) (!= (peek src (- q 1)) 34))) (src-fail src 4 i) ())",
  "()"
 ],
 [
  "node-diff",
  "(if (!= t2 4611686018427387904) (+% t1 t2) (the u64 4611686018427387904))",
  "(the u64 4611686018427387904)"
 ],
 [
  "node-diff",
  "(let ((s2 (the u64 (if (= s1 4611686018427387904) s1 (borrow! ks ksq (node-diff ksq a1 b1 nl))))))",
  "(let ((s2 (the u64 (if (= s1 4611686018427387904) s1 0))))"
 ],
 [
  "spec-range",
  "(if (and (!= b1 256) (!= b2 256)) (borrow! ks ksq (app-intern",
  "(if (and (!= b1 256) (!= b2 256) false) (borrow! ks ksq (app-intern"
 ],
 [
  "app-intern",
  "(set-at (. ks syms) 2204 (bit-and (- d0 3000) 511))",
  "(set-at (. ks syms) 2204 (bit-and (- d0 3000) 255))"
 ],
 [
  "app-intern",
  "(borrow! ks ksq (push-edge ksq (+ 257 i) res (sneg dd)))",
  "()"
 ],
 [
  "app-intern",
  "(borrow! ks ksq (push-edge ksq res (+ 257 i) dd))",
  "(borrow! ks ksq (push-edge ksq res (+ 257 i) (sadd dd 18446744073709551615)))"
 ],
 [
  "fn-value",
  "(get (. ks fcode2) (+ 1280 jc))",
  "(get (. ks fcode2) (+ 1024 jc))"
 ],
 [
  "inst-of",
  "                          (+ 1024 i)\n                          (recur (+ i 1))",
  "                          (+ 1004 i)\n                          (recur (+ i 1))"
 ],
 [
  "bad-name",
  "(if (loop ((i p)) (if (>= i e) false (if (= (peek src i) 46) true (recur (+ i 1)))))",
  "(if (loop ((i p)) (if (>= i e) false (recur (+ i 1))))"
 ],
 [
  "bad-name",
  " i64 u8 u16 u32 u64 f32 f64 bool",
  " i64 u8 u16 u32 u64 f33 f64 bool"
 ],
 [
  "mac-tmpl",
  "(recur we (if (renamed orig i we mt)",
  "(recur we (if false"
 ],
 [
  "back-map",
  "(if (< q (get xm (+ b 4)))\n                        (get xm (+ b 1))",
  "(if (< q (get xm (+ b 4)))\n                        q"
 ],
 [
  "back-map",
  "(recur (+ j 1) (+ (get xm (+ b 2)) (- q (get xm (+ b 4)))))",
  "(recur (+ j 1) q)"
 ],
 [
  "mac-check-args",
  "(if (if (>= lk 3) (or (< (+ na 1) np) (= na 9999)) (!= na np))",
  "(if (if (>= lk 3) (or (< (+ na 1) np) (= na 9999)) false)"
 ],
 [
  "fn-bad",
  "(and (= w 26217) (!= n 4))",
  "(and (= w 26217) (!= n 3))"
 ],
 [
  "mac-tmpl",
  "(let ((a3 (borrow! xa xq (copy-into xq a2 orig xe fe))))",
  "(let ((a3 (borrow! xa xq (borrow! ag aq (mac-tmpl orig (+ xe (* 2097152 fe)) xq aq a2 mt)))))"
 ],
 [
  "mac-eval",
  "(let ((p (borrow xa xr (kid-at xr fm2 i))))",
  "(let ((p (borrow xa xr (kid-at xr fm2 (+ i 1)))))"
 ],
 [
  "mac-op2",
  "(if (< a c) 5 1)",
  "(if (< c a) 5 1)"
 ],
 [
  "mac-eval",
  "(if (= v1 5)\n                                            (borrow! xa xq (borrow! ag aq (mac-eval orig a2 xq aq mt key)))",
  "(if (= v1 1)\n                                            (borrow! xa xq (borrow! ag aq (mac-eval orig a2 xq aq mt key)))"
 ],
 [
  "head-at",
  "(= (peek orig i) 40)",
  "(= (peek orig i) 41)"
 ],
 [
  "mac-atom",
  "(get ag (+ 1163 (* 2 (- j 1))))",
  "(get ag (+ 1163 (* 2 (- (/ key 4096) 1))))"
 ],
 [
  "mac-eval",
  "(+ 4611686018427387904 (+ 3 (* 8 x)))",
  "(+ 4611686018427387904 (+ 3 (* 8 a1)))"
 ],
 [
  "mac-eval",
  "(if (or (>= (get ag 134) 200) (>= (get ag 135) 1000000))\n                                                    (+ 4611686018427387904 4)\n                                                      (let ((ne2",
  "(if (>= (get ag 135) 1000000)\n                                                    (+ 4611686018427387904 4)\n                                                      (let ((ne2"
 ],
 [
  "mac-eval",
  "(set-at ag 136 vs)\n                                                (set-at ag 133 en)",
  "(set-at ag 133 en)"
 ],
 [
  "mac-eval",
  "(set-at ag (+ 1163 (* 2 (+ ne j))) (get ag (+ (- (get ag 136) k) j)))",
  "(set-at ag (+ 1163 (* 2 (+ ne j))) (get ag (+ 1163 (* 2 (+ ne j)))))"
 ],
 [
  "mac-defer",
  "(set-at (. ks xdef) 1 kind)",
  "(set-at (. ks xdef) 1 33)"
 ],
 [
  "mac-eval",
  "(if (= w 6645876)\n                          (borrow! xa xq (borrow! ag aq (mac-eval orig a2 xq aq mt key)))",
  "(if (= w 6645876)\n                          (borrow! xa xq (borrow! ag aq (mac-eval orig a1 xq aq mt key)))"
 ],
 [
  "mac-eval",
  "(mac-eval orig (skip-ws orig (skip-form orig nm)) xq aq mt (+ k0 (* 4096 n2)))",
  "(mac-eval orig (skip-ws orig (skip-form orig nm)) xq aq mt (+ k0 (* 4096 ne)))"
 ],
 [
  "mac-eval",
  "(if (= w 6581857) 5 1)",
  "(if (= w 6581857) 1 5)"
 ],
 [
  "mac-eval",
  "(set-at ag (+ 1163 (* 2 n2)) v)",
  "(set-at ag (+ 1163 (* 2 n2)) 4)"
 ],
 [
  "fn-bad",
  "(and (= w 1886351212) (< n 3))",
  "(and (= w 1886351212) (< n 4))"
 ],
 [
  "gen-quasi",
  "(borrow! ks ksq (gen-tmpl src ksq g t0 nl 1)))\n          (borrow! ks ksq (add-eff ksq 32))",
  "(borrow! ks ksq (gen-tmpl src ksq g t0 nl 1)))"
 ],
 [
  "gen-len",
  "(borrow! ks ksq (add-eff ksq 32))",
  "()"
 ],
 [
  "gen-tmpl",
  "(borrow ks ksq (diag ksq 3 a 1000007 t))",
  "()"
 ],
 [
  "gen-tree",
  "(if (!= n want)",
  "(if false"
 ],
 [
  "gen",
  "(and (tree-word w) (!= (bit-and (get (. ks feff) (* 3 (deref (. ks curfn)))) 32) 0)",
  "(and (tree-word w) true"
 ],
 [
  "mac-eval",
  "(tree-word w0)) (the u64 0) w0)",
  "false) (the u64 0) w0)"
 ],
 [
  "fn-fx",
  "(if (= (word orig p (sym-end orig p)) 110425243940965)\n              true",
  "(if (= (word orig p (sym-end orig p)) 110425243940965)\n              false"
 ],
 [
  "mac-pass",
  "(and (= (word src h he) 1852204388) (fn-fx src i))",
  "false"
 ],
 [
  "mac-head",
  "(if (or (>= j (get mt (+ b 2))) (>= j 12))",
  "(if (or (>= j 1) (>= j 12))"
 ],
 [
  "mac-defer",
  "(<= (get (. ks xdef) 0) f)",
  "false"
 ],
 [
  "diag",
  "(>= (+ (back-map (. ks xmap) pos (get (. ks xmap) 1)) 1) (get (. ks xdef) 0))",
  "true"
 ],
 [
  "kic-main",
  "(do (borrow ks ksq (diag-late ksq)) a0)",
  "a0"
 ],
 [
  "fn-fx",
  "8030590355653420388)\n        true",
  "8030590355653420388)\n        false"
 ],
 [
  "mac-eval",
  "(head-at orig (get mt (+ 1 (* 32 (- m 1)))))",
  "(the u64 0)"
 ],
 [
  "mac-pass",
  "(set-at (. ks xmap) (+ x 2) bs)",
  "(set-at (. ks xmap) (+ x 2) qe)"
 ],
 [
  "pat-bind",
  "(if (= (= v 5) (= w 1702195828)) ne 4611686018427387903)",
  "(if (!= (= v 5) (= w 1702195828)) ne 4611686018427387903)"
 ],
 [
  "pat-bind",
  "(if (= v n) ne 4611686018427387903)",
  "(if true ne 4611686018427387903)"
 ],
 [
  "pat-bind",
  "(if (!= (get ag hp) (mod c 2097152))",
  "(if false"
 ],
 [
  "ctor-find",
  "(= (- ce cn) (- e (+ d 1)))",
  "true"
 ],
 [
  "rec-new",
  "(get ag (+ (- (get ag 136) k) j))",
  "(get ag (+ (- (get ag 136) k) 0))"
 ],
 [
  "mac-eval",
  "(if (or (>= v 4611686018427387904) (= (peek orig nx) 41) (= (peek orig nx) 0)) v (recur nx))",
  "(if (or (>= v 4611686018427387904) true (= (peek orig nx) 0)) v (recur nx))"
 ],
 [
  "mac-eval",
  "(mac-eval orig (skip-ws orig (skip-form orig pt)) xq aq mt (+ k0 (* 4096 n2)))",
  "(mac-eval orig (skip-ws orig (skip-form orig pt)) xq aq mt (+ k0 (* 4096 ne)))"
 ],
 [
  "mac-eval",
  "(if (or (< c 2097152) (>= c 4194304)) v (borrow! ag aq (rec-new aq (mod c 2097152) 0)))",
  "v"
 ],
 [
  "mac-op2",
  "(if (> a (shr 1099511627775 s)) 1099511627776 (shl a s))",
  "(if (> a (shr 1099511627775 s)) 1099511627776 (shl a 1))"
 ],
 [
  "mac-op2",
  "(if (= w0 9517) (the u64 45)",
  "(if (= w0 9517) (the u64 43)"
 ],
 [
  "mac-cast",
  "(bit-and x (- (shl (the u64 1) bits) 1))",
  "x"
 ],
 [
  "mac-eval",
  "(let ((c0 (if (and fresh (= w 9419994776629090)) (borrow! ag aq (rec-copy aq xv)) xv)))",
  "(let ((c0 xv))"
 ],
 [
  "mac-eval",
  "(let ((nv (get ag (- (/ rf 4) 34359738368))))",
  "(let ((nv xv))"
 ],
 [
  "field-index",
  "(recur (skip-ws orig (skip-form orig q)) (+ i 1))",
  "(recur (skip-ws orig (skip-form orig q)) i)"
 ],
 [
  "catch-fits",
  "(and (!= d 0) (> c d) (< c (skip-form orig d)))",
  "(!= d 0)"
 ],
 [
  "mac-eval",
  "(set-at ag 33931 v)",
  "(set-at ag 33931 9)"
 ],
 [
  "mac-eval",
  "(let ((cv (get ag (- (/ r 4) 34359738368))))\n                                    (borrow! ag aq (rec-copy aq cv)))",
  "(let ((cv (get ag (- (/ r 4) 34359738368))))\n                                    cv)"
 ],
 [
  "mac-eval",
  "; the steps of proofs do nothing when the program runs, nor here\n                            9",
  "; the steps of proofs do nothing when the program runs, nor here\n                            (+ 4611686018427387904 6)"
 ],
 [
  "rec-copy",
  "(set-at ag n (get ag h))",
  "(set-at ag n 0)"
 ],
 [
  "mac-eval",
  "(if (>= ne 16383)\n                                                  (+ 4611686018427387904 5)\n                                                  (do\n                                                    (set-at ag (+ 1162 (* 2 ne)) xn)",
  "(if (>= ne 0)\n                                                  (+ 4611686018427387904 5)\n                                                  (do\n                                                    (set-at ag (+ 1162 (* 2 ne)) xn)"
 ],
 [
  "lookup-fn",
  "(borrow ks ksq (diag ksq 17 p 0 b))",
  "()"
 ],
 [
  "gen-region",
  "(set! (. ks tail) (bit-and tl 1))",
  "(set! (. ks tail) tl)"
 ],
 [
  "gen-the",
  "(set! (. ks tail) (bit-and tl 2))",
  "(set! (. ks tail) 0)"
 ],
 [
  "gen-recur",
  "(if (= (bit-and tl 2) 0) (borrow ks ksq (diag ksq 27 p1 0 0)) ())",
  "()"
 ],
 [
  "gen-do",
  "(if (= (peek src (skip-ws src (skip-form src x))) 41) tl 0)",
  "tl"
 ],
 [
  "gen-loop",
  "(set! (. ks tail) (bit-or (bit-and tl 1) 2))",
  "(set! (. ks tail) (bit-and tl 3))"
 ],
 [
  "mac-order",
  "(diag ks 17 h 0 0)",
  "(recur (+ i 1))"
 ],
 [
  "mac-order",
  "(or (= (word orig h he) 8030590355653420388) (and (= (word orig h he) 1852204388) (fn-fx orig i)))",
  "(and (= (word orig h he) 1852204388) (fn-fx orig i))"
 ],
 [
  "arg-type",
  "(= (get mt (+ b (+ 7 (* 2 k)))) 0)",
  "(= (get mt (+ b (+ 7 (* 2 k)))) 1)"
 ],
 [
  "mac-tmpl",
  "(let ((tp (borrow ag ar (arg-type orig mt ar v))))",
  "(let ((tp (the u64 0)))"
 ],
 [
  "put-out",
  "(let ((at (arg-type orig mt ag v)))",
  "(let ((at (the u64 0)))"
 ],
 [
  "out-type",
  "(= (word orig p pe) 1953853242)",
  "(= (word orig p pe) 0)"
 ],
 [
  "syn-type",
  "(= (word orig k (sym-end orig k)) 1919973477)",
  "(= (word orig k (sym-end orig k)) 0)"
 ],
 [
  "mac-eval",
  "(let ((en (borrow! xa xq (copy-into xq st orig a1 (skip-form orig a1)))))",
  "(let ((en (borrow! xa xq (copy-into xq st orig a1 (+ a1 1)))))"
 ],
 [
  "fn-bad",
  "(and (or (= w 452907332977) (= w 435745158513) (= w 7234924)) (or (not fx) (!= n 2)))",
  "(= w 435745158513) (and (or (= w 452907332977) (= w 7234924)) (or (not fx) (!= n 2)))"
 ],
 [
  "gen-quasi",
  "(if (= qt 1) () (borrow! ks ksq (gen-tmpl src ksq g t0 nl 1)))",
  "(borrow! ks ksq (gen-tmpl src ksq g t0 nl 1))"
 ],
 [
  "gen-do",
  "(borrow ks ksq (diag ksq 36 pp 4 prevt))",
  "(borrow ks ksq (diag ksq 1 pp 4 prevt))"
 ],
 [
  "gen-cast",
  "(borrow ks ksq (diag ksq 32 x 1 0))",
  "(borrow ks ksq (diag ksq 1 x 1 0))"
 ],
 [
  "parse-type",
  "(do (borrow ks ksq (diag ksq 37 pos (borrow ks ksq (td-gens (. ksq types) ti)) n)) 0)",
  "(do (borrow ks ksq (diag ksq 37 pos n (borrow ks ksq (td-gens (. ksq types) ti)))) 0)"
 ],
 [
  "pq-term",
  "(if (and (= r0 1) (or (= t 1) (= t 2) (= t 15) (= t 16))) () (borrow ks ksq (diag ksq 40 p 0 0)))))",
  "(if (and (= r0 1) (or (= t 1) (= t 2) (= t 15) (= t 16))) () (borrow ks ksq (diag ksq 1 p 0 0)))))"
 ],
 [
  "fop",
  "(borrow ks ksq (diag ksq 3 pos 1000011 ty))",
  "(borrow ks ksq (diag ksq 3 pos 1000008 ty))"
 ],
 [
  "pat",
  "(borrow ks ksq (diag ksq 38 z cnt i))",
  "(borrow ks ksq (diag ksq 18 z cnt i))"
 ],
 [
  "str-bytes",
  "(if (= b 256) (do (borrow ks ksq (diag ksq 46 p 0 0)) n)",
  "(if (= b 256) (do (borrow ks ksq (diag ksq 0 p 0 0)) n)"
 ],
 [
  "use-var",
  "(= (deref (. ks outer)) (deref (. ks tryouter)))) 47 8)",
  "(= (deref (. ks outer)) (deref (. ks tryouter)))) 8 8)"
 ],
 [
  "gen-try",
  "(diag ksq 11 tn (+ 1 (bit-diff (get (. ks vbits) 2) (get (. ks vbits) 3) s28 s29)) 0)",
  "(diag ksq 8 tn 0 0)"
 ],
 [
  "mmio-eff",
  "(borrow ks ksq (diag ksq 14 pos 0 0))",
  "(borrow ks ksq (diag ksq 2 pos 0 0))"
 ],
 [
  "gen-call",
  "(the u64 (if (= nrg 0) 48 23))",
  "(the u64 (if (= nrg 0) 23 23))"
 ],
 [
  "call-allocs",
  "(the u64 (if (= a 1000000) 49 2))",
  "(the u64 (if (= a 1000000) 2 2))"
 ],
 [
  "gen-if",
  "(join ksq pt t1 t2 1)",
  "(join ksq pt t1 t2 0)"
 ],
 [
  "gen-match",
  "(join ksq x rt tb 2)) 1 ca cb",
  "(join ksq x rt tb 0)) 1 ca cb"
 ],
 [
  "say-mm",
  "(if (and (= c 46) (or (= c2 32) (= c2 10))) (say \"field access\") (say-rep-word ks pos q))",
  "(say-rep-word ks pos q)"
 ],
 [
  "say-mm",
  "(form-at ks pos)",
  "pos"
 ],
 [
  "pat",
  "(borrow ks ksq (diag ksq 51 hn ty (+ 100 pti)))",
  "(borrow ks ksq (diag ksq 3 hn ty (+ 100 pti)))"
 ],
 [
  "use-var",
  "(the u64 (if (= bw 1) 1 (if (= mode 2) 2 0)))))\n        (if (and",
  "(the u64 (if (= mode 2) 2 0))))\n        (if (and"
 ],
 [
  "lin-close",
  "(diag ksq 9 pos (+ k 1) why)",
  "(diag ksq 9 pos (+ k 1) 0)"
 ],
 [
  "say-lin",
  "(if (= b 2) (say \" is still live at recur\") (say \" is never consumed\"))",
  "(say \" is never consumed\")"
 ],
 [
  "gen-borrow",
  "(diag ksq 12 x (skip-ws src e) 2)",
  "(diag ksq 12 x (skip-ws src e) 1)"
 ],
 [
  "say-copy",
  "(if (and (= (rep-ch ks pos (+ f0 1)) 46) (> f0 0)) (form-at ks (- f0 1)) f0)",
  "f0"
 ],
 [
  "merge-moved",
  "(+ 1 (bit-diff (get (. ks vbits) 2) (get (. ks vbits) 3) a1 b1))",
  "0"
 ],
 [
  "find-variant",
  "(diag ksq 17 p (+ (+ d 1) (shl (+ ti 1) 40)) 2)",
  "(diag ksq 17 p (+ d 1) 2)"
 ],
 [
  "say-ef",
  "(if (= kind 10) (say \"consumed-before \") (if (= kind 11) (say \"consumed-on-every-path \") (say \"consumed-once \")))",
  "(say \"consumed-once \")"
 ],
 [
  "say-effs",
  "(say-type0 ks (+ 52 k))",
  "(say-type0 ks (+ 53 k))"
 ],
 [
  "say-form",
  "(if (= sp 1) (os-put 32) ())",
  "(if (= sp 0) () (os-put 32))"
 ],
 [
  "say-membs",
  "(do (if (> k 0) (os-put 32) ())",
  "(do ()"
 ],
 [
  "say-ef",
  "(if (= (bit-and b 2) 0) (if (= (bit-and b 1) 0) (say \"true false\") (say \"true\")) (say \"false\"))",
  "(if (= (bit-and b 1) 0) (if (= (bit-and b 2) 0) (say \"true false\") (say \"true\")) (say \"false\"))"
 ],
 [
  "say-ef",
  "(bit-xor u4 (bit-and u4 d4))",
  "0"
 ],
 [
  "fn-fits",
  "(+ 3000000 (deref (. ks nfnty)))",
  "1000000"
 ],
 [
  "gen-call",
  "(lin-escape ksq nl p1 cr2)",
  "(lin-escape ksq nl p1 0)"
 ],
 [
  "pat",
  "(if (= w 1702195828)\n                      (do\n                        (borrow! ks ksq (check ksq pos 3 ty))",
  "(if (= w 1702195828)\n                      (do\n                        (borrow! ks ksq (check ksq pos ty 3))"
 ],
 [
  "say-type",
  "(if (= t 6) (say \"integer-literal\")",
  "(if (= t 6) (say \"int\")"
 ],
 [
  "program",
  "(diag ksq 24 x (+ 300 fi) al)",
  "(diag ksq 24 x (+ 300 fi) 0)"
 ],
 [
  "defn-body",
  "(diag ksq 14 np (+ nf 1) 0)",
  "(diag ksq 14 np 0 0)"
 ],
 [
  "mac-define",
  "(diag ks 25 nm 0 1)",
  "(diag ks 25 nm 0 0)"
 ],
 [
  "use-var",
  "(diag ksq 6 pos (+ k 1) bw)",
  "(diag ksq 6 pos (+ k 1) 0)"
 ],
 [
  "gen-set",
  "(the u64 (if (= (peek src p1) 109) ta 1000000))",
  "ta"
 ],
 [
  "gen-binop",
  "(borrow ks ksq (diag ksq 3 p1 1000016 tj))",
  "(borrow ks ksq (diag ksq 3 p1 1000003 tj))"
 ],
 [
  "diag-say",
  "(if (= kind 4) (do (os-put 10) (say \"            :found \") (say-form ks pos pos)) ())",
  "()"
 ],
 [
  "gen-match",
  "(diag ksq 20 e ts seen)",
  "(diag ksq 20 e ts 0)"
 ],
 [
  "gen-raise",
  "(the u64 (if (and (>= ta 100) (< ta 163)) (shl 1 (- ta 100)) (if (= ta 97) (shl 1 63) (if (!= (err-bit ta) 1000000) (shl 1 (err-bit ta)) 0))))",
  "0"
 ],
 [
  "spec-names",
  "(let ((fi (borrow! ks ksq (lookup-fn src ksq p (- e p) 0)))) ())",
  "()"
 ],
 [
  "spec-names",
  "(borrow ks ksq (diag ksq 21 fp (+ 1 sh) 0))",
  "()"
 ],
 [
  "spec-names",
  "(borrow! ks ksq (spec-names src ksq hp np rn))",
  "()"
 ],
 [
  "defn-body",
  "(borrow! ks ksq (spec-names src ksq t497 t498 0))",
  "()"
 ],
 [
  "spec-names",
  "(or (= w 119212747157350) (= w 126943989692517)",
  "(or false (= w 126943989692517)"
 ],
 [
  "spec-names",
  "(and (!= rn 0) (= (- (sym-end src rn) rn) (- e p)) (same src rn p (- e p)))",
  "false"
 ],
 [
  "defn-body",
  "(borrow! ks ksq (spec-names src ksq t499 t498 t500))",
  "()"
 ],
 [
  "defn-body",
  "(let ((g (borrow! ks ksq (spec-ty src ksq q t498 0 0 999998)))) ())",
  "()"
 ],
 [
  "assert-at",
  "(borrow! ks ksq (spec-names src ksq a nl 0))",
  "()"
 ],
 [
  "gen-loop",
  "(borrow! ks ksq (spec-names src ksq t472 n2 0))",
  "()"
 ],
 [
  "lemma-at",
  "(borrow! ks ksq (spec-names src ksq post nl 0))",
  "()"
 ],
 [
  "defspec-check",
  "(do (borrow! ks ksq (spec-names src ksq bd nl 0))",
  "(do ()"
 ],
 [
  "field-shape",
  "(if (and (= c 40) (= (count-forms src (+ v 1)) 2)) () (diag ks 50 v 3 0))",
  "()"
 ],
 [
  "field-shape",
  "(if (and (= hw 1836412517) (= n 0)) (diag ks 50 v 9 0) ())",
  "()"
 ],
 [
  "field-shape",
  "(diag ks 50 np 8 0)",
  "()"
 ],
 [
  "program",
  "(borrow ks ksq (field-shape src ksq v (the u64 (if (and (= fi 11) (= hk 5)) 12 fi))))",
  "(borrow ks ksq (field-shape src ksq v fi))"
 ],
 [
  "field-shape",
  "(if (or (= fi 1) (= fi 2) (= fi 5) (= fi 7) (= fi 10))",
  "(if (or (= fi 1) (= fi 2) (= fi 5) (= fi 7))"
 ],
 [
  "spec-view",
  "(if (or (= u 3) (= u 4)) u",
  "(if (= u 4) u"
 ],
 [
  "spec-ty",
  "(if (and (!= want 0) (!= got 0) (!= got want)) (borrow ks ksq (diag ksq 3 p want got)) ())",
  "()"
 ],
 [
  "spec-ty",
  "(borrow ks ksq (diag ksq 3 p 1000017 tt))",
  "()"
 ],
 [
  "spec-ty",
  "(borrow ks ksq (diag ksq 52 a3 t2 t3))",
  "()"
 ],
 [
  "shape-at",
  "(if (and (!= (- n 1) ar) (not (in-fnty-cond src p))) (diag ks 56 p ar (- n 1)) ())",
  "()"
 ],
 [
  "shape-at",
  "(if (and (= n 1) (not (in-fnty-cond src p))) (diag ks 56 p 0 0) ())",
  "()"
 ],
 [
  "shape-at",
  "(diag ks 50 p 10 (+ args (shl sp 16)))",
  "()"
 ],
 [
  "spec-ty",
  "(spec-view fty)",
  "(the u64 0)"
 ],
 [
  "spec-ty",
  "(spec-view rt)",
  "(the u64 0)"
 ],
 [
  "spec-ty",
  "(if (or (= w 6581857) (= w 29295) (= w 7630702))",
  "(if (or (= w 6581857) (= w 29295))"
 ],
 [
  "defn-body",
  "(let ((g (borrow! ks ksq (spec-ty src ksq t497 t498 0 0 3)))) ())",
  "()"
 ],
 [
  "defn-body",
  "(spec-ty src ksq q t498 0 0 999998)",
  "(spec-ty src ksq q t498 0 0 0)"
 ],
 [
  "assert-at",
  "(let ((g (borrow! ks ksq (spec-ty src ksq a nl 0 0 3)))) ())",
  "()"
 ],
 [
  "gen-loop",
  "(let ((g (if (= (deref (. ks strict)) 1) (borrow! ks ksq (spec-ty src ksq t472 n2 0 0 3)) 0))) ())",
  "()"
 ],
 [
  "lemma-at",
  "(spec-ty src ksq post nl 0 0 3)",
  "(spec-ty src ksq post nl 0 0 0)"
 ],
 [
  "defspec-check",
  "(spec-ty src ksq pre nl 0 0 3)",
  "(spec-ty src ksq pre nl 0 0 0)"
 ],
 [
  "diag-say",
  "(if (and (= kind 56) (= a 0)) (do (os-put 34) (say \"1 or more\") (os-put 34)) (digits a))",
  "(digits a)"
 ],
 [
  "say-type",
  "(if (= t 999998) (say \"int\")",
  "(if (= t 999998) (say \"u64\")"
 ],
 [
  "say-mm",
  "(or (and (= a 1000017) form) ",
  "(or false "
 ],
 [
  "spec-view",
  "(is-int (- u (the u64 (if (>= u 50000) 50000 40000)))))) 999996",
  "(is-int (- u (the u64 (if (>= u 50000) 50000 40000)))))) 0"
 ],
 [
  "spec-view",
  "(if (or (= u 18) (= u 19) (= u 97) (= u 99)) u",
  "(if (or (= u 18) (= u 19) (= u 97) (= u 99)) 0"
 ],
 [
  "spec-ty",
  "(if (or (= want 18) (= want 19)) want (do (borrow ks ksq (diag ksq 32 p 2 0)) (the u64 0)))",
  "(the u64 0)"
 ],
 [
  "spec-ty",
  "(if (or (= want 18) (= want 19)) want",
  "(if false want"
 ],
 [
  "spec-ty",
  "(!= tt 18) (!= tt 19))",
  ")"
 ],
 [
  "spec-ty",
  "(if (or (= ta 0) (= ta 999996) (= ta 999995) (= ta 999994) (= ta 999993) (= ta 999992) (= ta 999991) (= ta 999990) (= ta 999979) (= ta 999989) (= ta 999988) (= ta 999997) (and (>= ta 999980) (<= ta 999986))) () (borrow ks ksq (diag ksq 3 a1 (the u64 (if (= w 7234924) 1000018 1000019)) ta)))",
  "()"
 ],
 [
  "spec-ty",
  "(spec-ty src ksq (skip-ws src (skip-form src a1)) np rn rt 999998)",
  "(spec-ty src ksq (skip-ws src (skip-form src a1)) np rn rt 0)"
 ],
 [
  "spec-ty",
  "(the u64 (if (= ta 0) 0 (if (= ta 999995) 3 (if (= ta 999994) 18 (if (= ta 999993) 19 (if (= ta 999992) 999997 (if (= ta 999991) 99 (if (= ta 999990) 4 (if (= ta 999979) 97 (if (= ta 999989) 999988 (if (= ta 999988) 0 (if (and (>= ta 999980) (<= ta 999986)) (+ ta 10) 999998))))))))))))",
  "(the u64 0)"
 ],
 [
  "shape-at",
  "(diag ks 50 p 18 0)",
  "()"
 ],
 [
  "spec-names",
  "(or (= (word src p e) 1702195828) (= (word src p e) 435728179558)",
  "(or (= (word src p e) 435728179558)"
 ],
 [
  "program",
  "(if (and (= (deref (. ks npub)) 0) (!= w 29400294205060464)) (borrow ks ksq (diag ksq 50 p (the u64",
  "(if false (borrow ks ksq (diag ksq 50 p (the u64"
 ],
 [
  "say-mm",
  "(if (= a 1000019) (say \"get needs an array\")",
  "(if (= a 1000019) (say \"len needs an array\")"
 ],
 [
  "say-shape",
  "(do (os-put 10) (say \"            :found \") (digits (bit-and b 65535)))",
  "()"
 ],
 [
  "shape-at",
  "(diag ks 50 q 20 0)",
  "()"
 ],
 [
  "shape-at",
  "(if (!= n 2) (diag ks 50 p 16 0) (shape-at src ks (nth-item src p 1) 1))",
  "(shape-at src ks (nth-item src p 1) 1)"
 ],
 [
  "shape-at",
  "(diag ks 50 p 22 0)",
  "()"
 ],
 [
  "shape-at",
  "(diag ks 50 p 23 0)",
  "()"
 ],
 [
  "shape-at",
  "(if (= tk 5) () (diag ks 50 p (+ mode 15) 0))",
  "()"
 ],
 [
  "shape-at",
  "(if (or (= tk 2) (bad-name src p (sym-end src p))) (diag ks 25 p 0 0) ())",
  "()"
 ],
 [
  "shape-at",
  "(diag ks 50 q (the u64 (if (= mode 4) 19 4)) 0)",
  "()"
 ],
 [
  "shape-at",
  "(diag ks 50 p 27 0)",
  "()"
 ],
 [
  "shape-at",
  "(if (= (count-forms src r2) 1) (shape-at src ks r2 0) (diag ks 50 p 13 0))",
  "(shape-at src ks r2 0)"
 ],
 [
  "shape-at",
  "(diag ks 50 p 14 0)",
  "()"
 ],
 [
  "shape-at",
  "(diag ks 50 p 15 0)",
  "()"
 ],
 [
  "shape-at",
  "(diag ks 50 q 21 0)",
  "()"
 ],
 [
  "shape-at",
  "(if (> n 2) (diag ks 50 p 11 (- n 1))",
  "(if false (diag ks 50 p 11 (- n 1))"
 ],
 [
  "shape-at",
  "(diag ks 50 p 12 (- n 1))",
  "()"
 ],
 [
  "shape-at",
  "(if (or (!= n 3) (!= (tok-kind src b) 0) (!= (count-forms src (+ b 1)) 2))",
  "(if false"
 ],
 [
  "field-walk",
  "(if (= fi 7) (shape-at src ks v 103)",
  "(if (= fi 7) ()"
 ],
 [
  "field-walk",
  "(if (= fi 5) (shape-at src ks v 114)",
  "(if (= fi 5) ()"
 ],
 [
  "program",
  "(borrow ks ksq (diag ksq 50 p 30 0))",
  "()"
 ],
 [
  "program",
  "(borrow ks ksq (diag ksq 50 x 29 0))",
  "()"
 ],
 [
  "program",
  "(= (peek src nm) 58)",
  "false"
 ],
 [
  "say-shape",
  "(= a 28) (= a 30) (= a 32)) ()",
  "(= a 28) (= a 29) (= a 30) (= a 32)) ()"
 ],
 [
  "say-shape",
  "(do (os-put 10) (say \"            :found \") (say-form ks pos pos))",
  "()"
 ],
 [
  "say-shape",
  "(if (= a 28) (say \"E-SHAPE-UNSUPPORTED\")",
  "(if (= a 28) (say \"E-SHAPE-KIND\")"
 ],
 [
  "say-shape",
  "(if (= c 66) (say \"((name expr)...)\")",
  "(if (= c 66) (say \"...\")"
 ],
 [
  "gen-binop",
  "(if (and (or (= la 0) (!= ta 6)) (or (is-int ta) (is-float ta))) ta ",
  "(if false ta "
 ],
 [
  "gen-call",
  "(if (or (= ar 255) (= na ar)) () (borrow ks ksq (diag ksq 18 p1 ar na)))",
  "()"
 ],
 [
  "parse-type",
  "(borrow ks ksq (diag ksq 17 p1 0 bk))",
  "(borrow ks ksq (diag ksq 17 pos 0 bk))"
 ],
 [
  "parse-type",
  "(let ((t (borrow! ks ksq (parse-type src ksq q))))\n                          (recur (skip-form src q)))",
  "(recur (skip-form src q))"
 ],
 [
  "gen-borrow",
  "(find-name src ksq nl x (- xe x) 3)",
  "(find-name src ksq nl x (- xe x) 0)"
 ],
 [
  "gen-len",
  "(if (= ta 6) (borrow ks ksq (diag ksq 32 e 1 0))",
  "(if false (borrow ks ksq (diag ksq 32 e 1 0))"
 ],
 [
  "gen-len",
  "(diag ksq 3 e 1000018 ",
  "(diag ksq 3 e 1000012 "
 ],
 [
  "gen-get",
  "(diag ksq 3 e 1000019 ",
  "(diag ksq 3 e 1000002 "
 ],
 [
  "lookup-fn",
  "(if (or (!= (borrow! ks ksq (find-region src ksq p n)) 1000000) (!= (borrow! ks ksq (find-gen src ksq p n)) 1000000)) 4 ",
  "(if (or false (!= (borrow! ks ksq (find-gen src ksq p n)) 1000000)) 4 "
 ],
 [
  "lookup-fn",
  "(if (!= (borrow! ks ksq (find-type src ksq p n)) 1000000) 6 (if (and (= hd 0) (!= (borrow! ks ksq (find-spec src ksq p n)) 1000000)) 11 (if (and (= hd 0) (!= (borrow! ks ksq (find-lem src ksq p n)) 1000000)) 14 (borrow! ks ksq (dot-what src ksq p n hd)))))",
  "(the u64 0)"
 ],
 [
  "not-type",
  "(if (and (!= fj 1000000) (< (borrow ks ksq (fn-name (. ksq funs) fj)) p) (not (in-def src (borrow ks ksq (fn-name (. ksq funs) fj)) p)))",
  "(if (!= fj 1000000)"
 ],
 [
  "parse-type",
  "(let ((bk (borrow! ks ksq (not-type src ksq pos (- e1 pos)))))",
  "(let ((bk (the u64 1)))"
 ],
 [
  "effects-at",
  "(borrow ks ksq (diag ksq (the u64 (if (= ti 1000002) 22 (if (>= ti 1000000) 17 1))) an 0 bk))",
  "(borrow ks ksq (diag ksq 1 an 0 0))"
 ],
 [
  "fn-effs",
  "(borrow ks ksq (diag ksq (the u64 (if (= ti 1000002) 22 (if (>= ti 1000000) 17 1))) an 0 bk))",
  "(borrow ks ksq (diag ksq 1 an 0 0))"
 ],
 [
  "diag-say",
  "(if (and (= kind 17) (= b 4)) (say \" is not a value\") ())",
  "()"
 ],
 [
  "diag-say",
  "(if (= b 6) (say \"a deftype cannot be used as a value here\")",
  "(if (= b 6) (say \"a deftype\")"
 ],
 [
  "spec-val",
  "(= (word src p e) 95))\n            (borrow ks ksq (diag ksq 17 p 0 0))",
  "(= (word src p e) 95))\n            ()"
 ],
 [
  "spec-val",
  "(borrow ks ksq (diag ksq 17 p 0 6))",
  "()"
 ],
 [
  "spec-val",
  "(= (word src p e) 95)",
  "false"
 ],
 [
  "spec-names",
  "(borrow! ks ksq (spec-val src ksq x np rn))",
  "()"
 ],
 [
  "spec-names",
  "(if (or (= w 6645876) (= w 1953718627) (= w 1701605224)) () (borrow! ks ksq (spec-val src ksq q np rn)))",
  "()"
 ],
 [
  "spec-ty",
  "(let ((tv (spec-view (borrow! ks ksq (parse-type src ksq a1)))))",
  "(let ((tv (the u64 0)))"
 ],
 [
  "spec-ty",
  "(do (if (!= th 0) (borrow ks ksq (diag ksq 19 hp 0 th)) ()) (the u64 0))",
  "(the u64 0)"
 ],
 [
  "spec-ty",
  "(if (= na npar) () (borrow ks ksq (diag ksq 18 p npar na)))",
  "()"
 ],
 [
  "spec-ty",
  "(sv-at src (skip-ws src (sym-end src (skip-ws src (+ pp 1)))))",
  "(the u64 0)"
 ],
 [
  "spec-ty",
  "(spec-out src snm))))",
  "(the u64 0))))"
 ],
 [
  "defspec-check",
  "(let ((g (borrow! ks ksq (spec-ty src ksq bd nl 0 0 (spec-out src np))))) ())",
  "()"
 ],
 [
  "spec-params",
  "(if (= tw 1953066613) 4 ",
  "(if (= tw 1953066613) 0 "
 ],
 [
  "spec-tycheck",
  "(let ((g (borrow! ks ksq (parse-type src ksq tp)))) (do (set-at (. ks targs) 466 0) (set-at (. ks targs) 463 s0) (set-at (. ks targs) 464 s4)))",
  "()"
 ],
 [
  "spec-view",
  "(if (or (= u 3) (= u 4)) u",
  "(if (= u 3) u"
 ],
 [
  "sv-at",
  "(if (= w 1819242338) (the u64 3)",
  "(if false (the u64 3)"
 ],
 [
  "deftype-at",
  "(if (borrow ks ksq (held (. ksq types) (. ksq membs) (. ksq ftys) (. ksq tinst) ty (+ 100 ti) 0)) (borrow ks ksq (diag ksq 57 z 0 0)) ())",
  "()"
 ],
 [
  "held",
  "(if (and (>= w 100) (< w 1000) (= b (- w 100)))",
  "(if false"
 ],
 [
  "held",
  "(if (held ty mb ft tn (ft-at ft (+ f0 i)) (+ 40 k) (+ d 1)) true (recur (+ i 1)))",
  "(recur (+ i 1))"
 ],
 [
  "held",
  "(if (and (!= a 0) (held ty mb ft tn a w (+ d 1)))",
  "(if false"
 ],
 [
  "diag-say",
  "(if (= kind 57) (say \"the type holds itself with no reference between: its size would be infinite\")",
  "(if (= kind 57) (say \"the type holds itself\")"
 ],
 [
  "fn-later",
  "(< (borrow ks ksq (fn-name (. ksq funs) j)) p)",
  "true"
 ],
 [
  "resolve",
  "(if (and (!= t0 1000000) (!= (borrow! ks ksq (fn-later src ksq p1 (- e p1) t0)) 1000000)) (the u64 1000000) t0)",
  "t0"
 ],
 [
  "parse-type",
  "(if (and (!= t0 1000000) (!= (borrow! ks ksq (fn-later src ksq pos (- e1 pos) t0)) 1000000)) (the u64 1000000) t0)",
  "t0"
 ],
 [
  "lookup-fn",
  "(< (borrow ks ksq (td-name (. ksq types) t0)) (borrow ks ksq (fn-name (. ksq funs) j)))",
  "true"
 ],
 [
  "effects-at",
  "(if (and (!= t0 1000000) (!= (borrow! ks ksq (fn-later src ksq an (- ae an) t0)) 1000000)) (the u64 1000001) (if",
  "(if false (the u64 1000001) (if"
 ],
 [
  "parse-type",
  "(borrow ks ksq (diag ksq 17 pos 0 20))",
  "()"
 ],
 [
  "fact-direct",
  "(if (= strict 0) (sle (get (. ks facts) (+ b 2)) lim) (slt (get (. ks facts) (+ b 2)) lim))",
  "(sle (get (. ks facts) (+ b 2)) lim)"
 ],
 [
  "fact-direct",
  "(= (get (. ks facts) (+ b 1)) y)",
  "true"
 ],
 [
  "fact-direct",
  "(= (get (. ks facts) (+ b 3)) 0)",
  "true"
 ],
 [
  "sa-look",
  "(if (and (= (get (. ks fcache) e) (+ p 1)) (= (get (. ks fcache) (+ e 1)) ty))\n                            (let ((f (bit-and (get (. ks fcache) (+ e 2)) 65535)))\n                              (and (= (borrow ks ksq (mb-size (. ksq membs) (+ first f))) n) (borrow ks ksq (same src (mb-name (. ksq membs) (+ first f)) p n))))\n                            false)",
  "(= (get (. ks fcache) (+ e 1)) ty)"
 ],
 [
  "sa-look",
  "(* before 65536)",
  "(* total 65536)"
 ],
 [
  "sa-look",
  "(* total 4294967296)",
  "(* before 4294967296)"
 ],
 [
  "spec-ty",
  "                              ()))\n                          (the u64 4))",
  "                              ()))\n                          (the u64 0))"
 ],
 [
  "spec-ty",
  "                                  (recur nx g)))))",
  "                                  (recur nx (the u64 0))))))"
 ],
 [
  "spec-params",
  "(if (= tw 1819242338) 3 ",
  "(if (= tw 1819242338) 0 "
 ],
 [
  "spec-params",
  "(if (= tw 3421798) 18 ",
  "(if (= tw 3421798) 0 "
 ],
 [
  "spec-params",
  "(if (= tw 3289958) 19 (if",
  "(if (= tw 3289958) 0 (if"
 ],
 [
  "spec-ty",
  "(if (or (= (peek src nx) 41) (= (peek src nx) 0) (= g 0) (= g 4) (= g 5)) () (borrow ks ksq (diag ksq 36 q 4 g)))",
  "()"
 ],
 [
  "gen-loop",
  "(do (borrow! ks ksq (spec-names src ksq q n2 0)) (let ((g (if (= (deref (. ks strict)) 1) (borrow! ks ksq (spec-ty src ksq q n2 0 0 999998)) 0))) ())",
  "(do ()"
 ],
 [
  "gen",
  "(borrow! ks ksq (spec-names src ksq (skip-ws src e) nl 0)) (let ((g (borrow! ks ksq (spec-ty src ksq (skip-ws src e) nl 0 0 0)))) ()))",
  "())"
 ],
 [
  "defspec-check",
  "(do (borrow! ks ksq (spec-names src ksq q nl 0)) (let ((g (borrow! ks ksq (spec-ty src ksq q nl 0 0 999998)))) ())",
  "(do ()"
 ],
 [
  "defn-body",
  "(do (borrow! ks ksq (spec-names src ksq q t498 0)) (let ((g",
  "(do (let ((g"
 ],
 [
  "spec-val",
  "8 7)",
  "8 8)"
 ],
 [
  "spec-val",
  "(borrow ks ksq (diag ksq 17 p 0 8))\n                    ())",
  "()\n                    ())"
 ],
 [
  "extern-named",
  "(!= p2 p)",
  "(= p2 p)"
 ],
 [
  "use-at",
  "(if (= na npar) () (borrow ks ksq (diag ksq 18 pos npar na)))",
  "()"
 ],
 [
  "use-at",
  "                          (borrow! ks ksq (spec-val src ksq q nl 0))\n",
  ""
 ],
 [
  "use-at",
  "                          (borrow! ks ksq (spec-names src ksq q nl 0))\n",
  ""
 ],
 [
  "use-at",
  "(let ((g (borrow! ks ksq (spec-ty src ksq q nl 0 0 w2)))) ())",
  "()"
 ],
 [
  "lemma-walk",
  "(borrow! ks ksq (spec-names src ksq a nl 0)) (let ((g (borrow! ks ksq (spec-ty src ksq a nl 0 0 0)))) ()))",
  "())"
 ],
 [
  "defspec-check",
  "(if (= sc 0) () (borrow ks ksq (diag ksq 17 sc 0 9)))",
  "()"
 ],
 [
  "self-call",
  "(!= h nm)",
  "(= h nm)"
 ],
 [
  "spec-val",
  "(borrow ks ksq (diag ksq 17 p 0 bb))",
  "()"
 ],
 [
  "spec-ty",
  "(do (borrow ks ksq (diag ksq 19 hp 0 vt)) (the u64 0))",
  "(the u64 0)"
 ],
 [
  "spec-tycheck",
  "(borrow ks ksq (diag ksq 17 (skip-ws src (+ tp 1)) 0 1))",
  "()"
 ],
 [
  "spec-names",
  "                      (do\n                        (borrow! ks ksq (spec-names src ksq (skip-ws src (skip-form src b)) (+ np m) rn))",
  "                      (do\n                        ()"
 ],
 [
  "spec-ty",
  "(let ((g (borrow! ks ksq (spec-ty src ksq (skip-ws src (skip-form src b)) (+ np m) rn rt 3)))) ())",
  "()"
 ],
 [
  "q-open",
  "(let ((g (borrow! ks ksq (parse-type src ksq tp)))) (do (set-at (. ks targs) 466 0) (set-at (. ks targs) 463 s0) (set-at (. ks targs) 464 s4)))",
  "()"
 ],
  [
  "q-open",
  "(if (= tw 7500915) 17 (if (= tw 1953066613)",
  "(if (= tw 7500915) 0 (if (= tw 1953066613)"
 ],
 [
  "q-open",
  "(borrow! ks ksq (var-new (. ksq vars) k pn (- pe pn) ty))",
  "(borrow! ks ksq (var-new (. ksq vars) k pn (- pe pn) 0))"
 ],
 [
  "q-close",
  "(borrow! ks ksq (var-new (. ksq vars) k a b c))",
  "()"
 ],
 [
  "deftype-at",
  "(do (borrow ks ksq (diag ksq 17 z 0 20)) (the u64 98))",
  "(the u64 98)"
 ],
 [
  "say-type",
  "(if (= t 98) (say \"str\") (if (= t 97)",
  "(if (= t 98) (say \"a\") (if (= t 97)"
 ],
 [
  "spec-names",
  "(borrow ks ksq (diag ksq 58 p 0 0))",
  "()"
 ],
 [
  "diag-say",
  "(do (say-word (. ks text) (+ pos 1)) (say \" is not allowed in specifications and proofs\"))",
  "(do (say-word (. ks text) (+ pos 2)) (say \" is not allowed in specifications and proofs\"))"
 ],
 [
  "lemma-at",
  "(do (borrow! ks ksq (spec-names src ksq q nl 0)) (let ((g (borrow! ks ksq (spec-ty src ksq q nl 0 0 999998)))) ()) (recur",
  "(do (recur"
 ],
 [
  "lemma-walk",
  "                                          (do (if (and (= (deref (. ks copy)) 0) (= (deref (. ks strict)) 1)) (do (borrow! ks ksq (spec-names src ksq q nl 0)) (let ((g (borrow! ks ksq (spec-ty src ksq q nl 0 0 4)))) ())) ()) 0)",
  "                                          0"
 ],
 [
  "use-at",
  "(= (get (. ks lems) (+ 7 (* 8 li))) 0)",
  "(= (get (. ks lems) (+ 7 (* 8 li))) 7)"
 ],
 [
  "lemma-at",
  "(if (= kw 1667589178) (set-at (. ks lems) (+ 7 (* 8 li)) 1) ())",
  "()"
 ],
 [
  "gen-try",
  "(if (= tid 1000001) 97 (if",
  "(if (= tid 1000001) 0 (if"
 ],
 [
  "gen-raise",
  "(if (= ta 97) (borrow! ks ksq (add-err ksq 63)) (if",
  "(if false (borrow! ks ksq (add-err ksq 63)) (if"
 ],
 [
  "lin-escape",
  "(recur (- up 1) s left)",
  "()"
 ],
 [
  "lin-escape",
  "(bit-xor m (bit-and m (get (. ks tlev) s)))",
  "m"
 ],
 [
  "say-type",
  "(if (= t 97) (say \"oom\") (if (= t 96) (say \"int\") (say \"a\")))",
  "(say \"a\")"
 ],
 [
  "oom-check",
  "(borrow! ks ksq (throw-site ksq))",
  "()"
 ],
 [
  "oom-check",
  "(borrow! ks ksq (emit4 ksq 1409286216))",
  "(borrow! ks ksq (emit4 ksq 1409286217))"
 ],
 [
  "oom-check",
  "(borrow! ks ksq (emit4 ksq 3533719554))",
  "(borrow! ks ksq (emit4 ksq 3533717506))"
 ],
 [
  "oom-check",
  "(borrow! ks ksq (num ksq 1000001))",
  "(borrow! ks ksq (num ksq 1000002))"
 ],
 [
  "emit-new-t",
  "(borrow! ks ksq (oom-check ksq 4 (the u64 (if (= s 0) 1 s))))",
  "()"
 ],
 [
  "gen-new",
  "(borrow! ks ksq (oom-check ksq 0 nr))",
  "()"
 ],
 [
  "emit-new",
  "(borrow! ks ksq (oom-check ksq 1 (the u64 (if (= kind 1) 1 8))))",
  "()"
 ],
 [
  "use-at",
  "(borrow ks ksq (diag ksq 59 a 0 0))",
  "()"
 ],
 [
  "diag-say",
  "(if (= kind 59) (if (= a 1) (say \"E-PROOF-UNFOLD\") (say \"E-PROOF-USE\"))",
  "(if (= kind 58) (if (= a 1) (say \"E-PROOF-UNFOLD\") (say \"E-PROOF-USE\"))"
 ],
 [
  "spec-params",
  "(if (= tw 1819242338) (mk-arr 3 0) (if",
  "(if (= tw 1819242338) 0 (if"
 ],
 [
  "q-open",
  "(if (= tw 1819242338) (mk-arr 3 0) (if",
  "(if (= tw 1819242338) 0 (if"
 ],
 [
  "spec-view",
  "(if (or (= u 40003) (= u 50003) (= u 60003)) 999995",
  "(if (or (= u 40004) (= u 50003) (= u 60003)) 999995"
 ],
 [
  "spec-ty",
  "(if (= ta 999995) 3 (if",
  "(if (= ta 999995) 999998 (if"
 ],
 [
  "sv-at",
  "(= w 1819242338)) 999995 (if",
  "(= w 1819242338)) 999996 (if"
 ],
 [
  "gen-region",
  "(borrow ks ksq (diag ksq 60 x 0 0))",
  "()"
 ],
 [
  "gen-region",
  "(< (borrow! ks ksq (has-local src ksq nl x (- xe x))) nl)",
  "false"
 ],
 [
  "diag-say",
  "(if (= kind 60) (say \"E-NAME-SHADOW\")",
  "(if (= kind 61) (say \"E-NAME-SHADOW\")"
 ],
 [
  "parse-type",
  "(if (= w 7171951) 97",
  "(if (= w 7171952) 97"
 ],
 [
  "spec-names",
  "(and (= ch 45) (>= (peek src (+ p 1)) 48)",
  "(and (= ch 45) (>= (peek src (+ p 1)) 0)"
 ],
 [
  "spec-names",
  "(and (bad-name src p e) (!= ch 37) (or (= (word src p e) 1702195828)",
  "(and (bad-name src p e) (!= ch 37) (or true (= (word src p e) 1702195828)"
 ],
 [
  "spec-names",
  "(if (or (and (!= (peek src hp) 40) (!= (peek src hp) 37) (bad-name src hp he) (= (dot-at src hp he) 0)) (and",
  "(if (or false (and"
 ],
 [
  "spec-names",
  "(if (or (= w 6645876) (= w 1953718627)) (skip-form src (skip-ws src he)) he)",
  "he"
 ],
 [
  "fn-value",
  "(if (!= (get (. ks fnrgn) j) 0) (borrow! ks ksq (fn-poly ksq j p)) (borrow! ks ksq (fn-own ksq j)))",
  "(borrow! ks ksq (fn-own ksq j))"
 ],
 [
  "fn-poly1",
  "(+ 970 cur)",
  "(+ 971 cur)"
 ],
 [
  "fn-poly1",
  "(set-at (. ks fnty) 608 (+ k 1))",
  "()"
 ],
 [
  "fn-poly",
  "(let ((v (borrow! ks ksq (fn-poly2 ksq c 0 pos)))) (set-at (. ks fnty) (+ b 12) v))",
  "()"
 ],
 [
  "fix-meet",
  "(set-at (. ks fnty) (+ 600 (- v 970)) r)",
  "()"
 ],
 [
  "fix-type",
  "(let ((v (borrow! ks ksq (fix1 ksq c)))) (set-at (. ks fnty) (+ b i) v))",
  "()"
 ],
 [
  "gen-call",
  "(if (!= cur nt) (borrow ks ksq (diag ksq 23 p1 0 0)) ())",
  "()"
 ],
 [
  "fn-arg1",
  "(if (and (>= pv 970) (< pv 978)) () (borrow! ks ksq (bind-region ksq fr pc pv x)))",
  "(borrow! ks ksq (bind-region ksq fr pc pv x))"
 ],
 [
  "gen-call",
  "(borrow! ks ksq (fix-args src ksq ci fr as nl))",
  "()"
 ],
 [
  "fix1",
  "(if (= a 1000000) c a)",
  "c"
 ],
 [
  "own-rgn",
  "(if (and (>= c 970) (< c 978)) (- c 970) 1000000)",
  "1000000"
 ],
 [
  "spec-params",
  "(if (= tw 3421798) (mk-arr 18 0)",
  "(if (= tw 3421798) 0"
 ],
 [
  "q-open",
  "(if (= tw 3289958) (mk-arr 19 0)",
  "(if (= tw 3289958) 0"
 ],
 [
  "spec-view",
  "(or (= u 40018) (= u 50018) (= u 60018)) 999994",
  "(or (= u 40018) (= u 50018) (= u 60018)) 0"
 ],
 [
  "spec-view",
  "(or (= u 40019) (= u 50019) (= u 60019)) 999993",
  "(or (= u 40019) (= u 50019) (= u 60019)) 999994"
 ],
 [
  "sv-at",
  "(= w 3421798)) 999994",
  "(= w 3421798)) 0"
 ],
 [
  "say-type",
  "(say \"(arr f64)\")",
  "(say \"(arr f32)\")"
 ],
 [
  "spec-ty",
  "(if (= ta 999994) 18",
  "(if (= ta 999994) 999998"
 ],
 [
  "gen-binop",
  "(if (and (= tj 6) (not (or (is-int hint) (is-float hint))))",
  "(if false"
 ],
 [
  "gen-if",
  "(if (and (= t1 6) (not (or (is-int hint) (is-float hint)))) (if (= hint 0) (borrow ks ksq (diag ksq 32 (skip-ws src pc) 1 0)) (borrow! ks ksq (check ksq (skip-ws src pc) 6 hint))) ())",
  "()"
 ],
 [
  "gen-match",
  "(if (= ts 6) (borrow ks ksq (diag ksq 32 (skip-ws src e) 1 0)) ())",
  "()"
 ],
 [
  "gen-match",
  "(borrow ks ksq (diag ksq 32 (skip-ws src bodyp) 1 0))",
  "()"
 ],
 [
  "gen-do",
  "(if (= prevt 6) (borrow ks ksq (diag ksq 32 pp 1 0))",
  "(if false (borrow ks ksq (diag ksq 32 pp 1 0))"
 ],
 [
  "gen-new-arr",
  "(if (= ti 6) (borrow ks ksq (diag ksq 32 ip 1 0)) ())",
  "()"
 ],
 [
  "gen-get",
  "(do (set! (. ks hint) 1) (borrow! ks ksq (g src ksq pa nl)))",
  "(borrow! ks ksq (g src ksq pa nl))"
 ],
 [
  "gen-set-at",
  "(do (set! (. ks hint) 1) (borrow! ks ksq (g src ksq pa nl)))",
  "(borrow! ks ksq (g src ksq pa nl))"
 ],
 [
  "gen-set-at",
  "(if (is-array ta) (elv (elem-of ta)) 0)",
  "(if (>= ta 40000) (elv (elem-of ta)) 0)"
 ],
 [
  "gen-new-arr",
  "(set! (. ks hint) 1) (borrow! ks ksq (g src ksq xe nl)))",
  "(borrow! ks ksq (g src ksq xe nl)))"
 ],
 [
  "gen-recur",
  "(do (set! (. ks hint) (let ((sh9 (+ (deref (. ks lpvar)) n))) (borrow ks ksq (var-type (. ksq vars) sh9)))) (borrow! ks ksq (g src ksq x nl)))",
  "(borrow! ks ksq (g src ksq x nl))"
 ],
 [
  "gen-binop",
  "(if (= tj 6) (borrow ks ksq (diag ksq 32 (skip-ws src e) 3 0))",
  "(if (= tj 6) (borrow ks ksq (diag ksq 32 p1 3 0))"
 ],
 [
  "gen-if",
  "(set! (. ks hint) (the u64 (if (= hint 0) (if (= t1 6) 0 t1) hint)))",
  "(set! (. ks hint) hint)"
 ],
 [
  "gen-match",
  "(set! (. ks hint) (the u64 (if (= hint 0) (if (or (= rt 5) (= rt 6)) 0 rt) hint)))",
  "(set! (. ks hint) hint)"
 ],
 [
  "gen-if",
  "(if (and (= hint 0) (= t1 5) (= t2 6)) (borrow ks ksq (diag ksq 3 (skip-ws src pt) 5 6)) ())",
  "()"
 ],
 [
  "gen-match",
  "(if (and (= hint 0) (!= prev 18446744073709551615)) (borrow ks ksq (diag ksq 3 (skip-ws src bodyp) 5 6))",
  "(if false (borrow ks ksq (diag ksq 3 (skip-ws src bodyp) 5 6))"
 ],
 [
  "defspec-check",
  "(if (= op 0) () (borrow! ks ksq (spec-tycheck src ksq op)))",
  "()"
 ],
 [
  "not-type",
  "(not (in-def src (borrow ks ksq (fn-name (. ksq funs) fj)) p))",
  "true"
 ],
 [
  "not-type",
  "(< (borrow ks ksq (fn-name (. ksq funs) fj)) p)",
  "true"
 ],
 [
  "in-def",
  "(< q (skip-form src o))",
  "true"
 ],
 [
  "spec-tycheck",
  "(if (or (= tw 7630441) (and (= (peek src tp) 40) (= (word src (skip-ws src (+ tp 1)) (sym-end src (skip-ws src (+ tp 1)))) 7500385) (= tw 1953066613))) () (let ((s0 (get (. ks targs) 463)) (s4 (get (. ks targs) 464))) (do (set-at (. ks targs) 466 1) (let ((g (borrow! ks ksq (parse-type src ksq tp)))) (do (set-at (. ks targs) 466 0) (set-at (. ks targs) 463 s0) (set-at (. ks targs) 464 s4))))))",
  "()"
 ],
 [
  "spec-out-at",
  "(skip-ws src (sym-end src (skip-ws src (+ fst 1))))",
  "(skip-ws src (+ fst 1))"
 ],
 [
  "spec-names",
  "(borrow! ks ksq (spec-dot src ksq p e))",
  "()"
 ],
 [
  "spec-names",
  "(bad-name src hp he) (= (dot-at src hp he) 0))",
  "(bad-name src hp he))"
 ],
 [
  "spec-dot",
  "(borrow ks ksq (diag ksq 17 p 0 11))",
  "(borrow ks ksq (diag ksq 17 p 0 4))"
 ],
 [
  "spec-dot",
  "(borrow ks ksq (diag ksq 17 p 0 0))",
  "()"
 ],
 [
  "spec-dot",
  "(< (borrow ks ksq (fn-name (. ksq funs) fi)) p)",
  "true"
 ],
 [
  "spec-dot",
  "(let ((v (borrow! ks ksq (find-variant src ksq p e)))) ())",
  "()"
 ],
 [
  "find-variant",
  "(if (= (borrow ks ksq (td-kind (. ksq types) ti)) 2) (borrow ks ksq (td-count (. ksq types) ti)) 0)",
  "(borrow ks ksq (td-count (. ksq types) ti))"
 ],
 [
  "say-ef",
  "(say \"()\")",
  "(say-membs ks (- (shr a 40) 1))"
 ],
 [
  "diag-say",
  "(!= b 10) (!= b 11) (!= b 12) (!= b 14) (!= b 15)",
  "(!= b 10) (!= b 12) (!= b 14) (!= b 15)"
 ],
 [
  "alloc-b",
  "(borrow! ks ksq (emit4 ksq 2853766113)) (borrow! ks ksq (room-chk ksq))",
  "(borrow! ks ksq (emit4 ksq 2853766113))"
 ],
 [
  "room-chk",
  "(borrow! ks ksq (emit4 ksq 1409286274))",
  "(borrow! ks ksq (emit4 ksq 1409286275))"
 ],
 [
  "room-chk",
  "(borrow! ks ksq (emit4 ksq 3944350527))",
  "(borrow! ks ksq (emit4 ksq 3944350559))"
 ],
 [
  "room-chk",
  "(borrow! ks ksq (emit4 ksq 27031651))",
  "(borrow! ks ksq (emit4 ksq 19)) (borrow! ks ksq (emit4 ksq 19)) (borrow! ks ksq (emit4 ksq 19)) (borrow! ks ksq (emit4 ksq 19))"
 ],
 [
  "lemma-walk",
  "(let ((c1 (do (if (and (= (deref (. ks copy)) 0) (= (deref (. ks strict)) 1)) (do (borrow! ks ksq (spec-names src ksq a nl 0))",
  "(let ((c1 (do (if (and (= (deref (. ks copy)) 0) (= (deref (. ks strict)) 1)) (do ()"
 ],
 [
  "inst-at",
  "(borrow! ks ksq (spec-names src ksq a nl 0))",
  "()"
 ],
 [
  "inst-at",
  "(do (borrow! ks ksq (spec-names src ksq t nl 0)) (recur (skip-form src t)))",
  "(recur (skip-form src t))"
 ],
 [
  "fn-value",
  "(if (or (!= (get (. ks feff) (+ 2 (* 3 j))) 0)",
  "(if (or (!= (get (. ks fgens) j) 0) (!= (get (. ks feff) (+ 2 (* 3 j))) 0)"
 ],
 [
  "fn-value",
  "(borrow ks ksq (fn-code (. ksq funs) jc))",
  "(borrow ks ksq (fn-code (. ksq funs) j))"
 ],
 [
  "fn-gen-ty",
  "(set-at (. ks targs) (+ fb k) 1)) ())",
  "()) ())"
 ],
 [
  "fn-gen-ty",
  "(if (and (is-fn hint) (>= hint 20) (< hint 40))",
  "(if false"
 ],
 [
  "fn-gen-bind",
  "(if (= (get (. ks targs) (+ fb (- pat 40))) 1000000) (do (set-at (. ks targs) (+ fb (- pat 40)) ha) ha) 0)",
  "(do (set-at (. ks targs) (+ fb (- pat 40)) ha) ha)"
 ],
 [
  "gen-call",
  "(if (= ck 5) (borrow! ks ksq (gs-res ksq tfr rt p1)) rt)",
  "rt"
 ],
 [
  "gen-call",
  "(if (and (= ck 5) (< (+ 171 (/ (- tfr 16) 2)) 300) (!= (get (. ks targs) (+ 300 (+ 170 (/ (- tfr 16) 2)))) 0))",
  "(if false"
 ],
 [
  "fn-gen-ty",
  "(if (or (= gi 1000000) (is-fn hint)) ()",
  "(if true ()"
 ],
 [
  "gen",
  "(if (and (is-fn hint) (is-fn ty) (!= ty hint))",
  "(if false"
 ],
 [
  "site-of",
  "(< (borrow! ks ksq (gs-find ksq p)) (get (. ks targs) 461))",
  "false"
 ],
 [
  "spec-view",
  "(if (and (>= u 20) (< u 40)) u 0)",
  "0"
 ],
 [
  "spec-ty",
  "(if (and (>= vt 20) (< vt 40))",
  "(if false"
 ],
 [
  "spec-ty",
  "(if (= na nf) () (borrow ks ksq (diag ksq 18 p nf na)))",
  "()"
 ],
 [
  "spec-ty",
  "(let ((w2 (spec-view (get (. ks fnty) (+ (+ fb2 1) i)))))",
  "(let ((w2 (the u64 0)))"
 ],
 [
  "spec-ty",
  "(spec-view (get (. ks fnty) (+ fb2 9)))",
  "(the u64 0)"
 ],
 [
  "dot-what",
  "            12\n",
  "            0\n"
 ],
 [
  "dot-what",
  "(the u64 (if (= hd 1) 12 11))",
  "11"
 ],
 [
  "dot-what",
  "(if (and (= fi 1000000) (extern-named src (len src) p (- d p))) 12 0)",
  "0"
 ],
 [
  "lookup-fn",
  "(borrow! ks ksq (dot-what src ksq p n hd))",
  "0"
 ],
 [
  "diag-say",
  "(if (= b 12) (say \"only types have members\")",
  "(if false (say \"only types have members\")"
 ],
 [
  "fn-value",
  "(if (or (!= (get (. ks feff) (+ 2 (* 3 j))) 0)",
  "(if (or (and (!= (get (. ks fgens) j) 0) (!= (get (. ks fnrgn) j) 0)) (!= (get (. ks feff) (+ 2 (* 3 j))) 0)"
 ],
 [
  "fn-value",
  "(get (. ks fcode2) (+ 1280 jc))",
  "(get (. ks fcode2) (+ 1280 j))"
 ],
 [
  "fn-value",
  "(set-at (. ks fneed2) jc (bit-or nd 2))",
  "(set-at (. ks fneed2) j (bit-or nd 2))"
 ],
 [
  "site-of",
  "(if (or (>= fi 1024) (= (get (. ks fgens) fi) 0) (<",
  "(if (or (>= fi 1024) (= (get (. ks fgens) fi) 0) (!= (get (. ks fnrgn) fi) 0) (<"
 ],
 [
  "fn-gen-ty",
  "(if (and (!= (get (. ks fnrgn) j) 0) (not (is-fn hint))) (borrow! ks ksq (fn-poly ksq j p)) (borrow! ks ksq (fn-own ksq j)))",
  "(borrow! ks ksq (fn-own ksq j))"
 ],
 [
  "fn-gen-ty",
  "(if (and (is-fn hint) (!= (get (. ks fnrgn) j) 0))",
  "(if false"
 ],
 [
  "fn-fits",
  "(if (= bu 1) (borrow! ks ksq (fn-own ksq j)) ())",
  "(borrow! ks ksq (fn-own ksq j))"
 ],
 [
  "gen-call",
  "(if (and (= ta 6) (>= pp 40) (< pp 44) (= (get (. ks targs) (+ tfr (- pp 40))) 1000000)) (borrow ks ksq (diag ksq 32 x 1 0)) ())",
  "()"
 ],
 [
  "gs-arg-hint",
  "(borrow! ks ksq (subst ksq pp tfr))",
  "ah"
 ],
 [
  "gen-call",
  "(borrow! ks ksq (gs-hint-res ksq tfr hint p1))",
  "()"
 ],
 [
  "lemma-walk",
  "(let ((tc (borrow! ks ksq (spec-ty src ksq a nl 0 0 3)))) ())",
  "()"
 ],
 [
  "gen-match",
  "(borrow ks ksq (diag ksq 0 (skip-ws src e) 2 0))",
  "()"
 ],
 [
  "inst-of",
  "(borrow! ks ksq (sig-has ksq ci j))",
  "true"
 ],
 [
  "gen",
  "(borrow! ks ksq (refine-var ksq k hint 0 p))",
  "()"
 ],
 [
  "gen-call",
  "(let ((lo (do (borrow! ks ksq (refine-args src ksq ck ci as nl tfr)) (borrow! ks ksq (loose ksq rt2)))))",
  "(let ((lo (borrow! ks ksq (loose ksq rt2))))"
 ],
 [
  "refine-var",
  "(if (and same (= mode 0))",
  "(if false"
 ],
 [
  "refine-args",
  "(borrow! ks ksq (refine-var ksq k want 1 x))",
  "()"
 ],
 [
  "fn-gen-ty",
  "(if (= (deref (. ks strict)) 1) (borrow ks ksq (diag ksq 0 p 2 0))",
  "(if false (borrow ks ksq (diag ksq 0 p 2 0))"
 ],
 [
  "inst-of",
  "(if (and (!= nk 0) (= (deref (. ks strict)) 1)) (borrow ks ksq (diag ksq 0 pos 2 0)) ())",
  "()"
 ],
 [
  "gen-let",
  "(borrow! ks ksq (let-unknown ksq nl n2))",
  "()"
 ],
 [
  "has-par",
  "(if (= t g)",
  "(if (= t 40)"
 ],
 [
  "spec-params",
  "(if (= tw 1701147252) 99",
  "(if (= tw 1701147252) 0"
 ],
 [
  "spec-params",
  "(if (= tw 7171951) 97",
  "(if (= tw 7171951) 0"
 ],
 [
  "spec-view",
  "(if (or (= u 18) (= u 19) (= u 97) (= u 99)) u",
  "(if (or (= u 18) (= u 19)) u"
 ],
 [
  "spec-ty",
  "(do (if (or (and (!= bt 0) (< bt 100)) (>= bt 40000)) (borrow ks ksq (diag ksq 3 p 1000013 bt)) ()) (the u64 0))",
  "(the u64 0)"
 ],
 [
  "spec-ty",
  "(if (and (or (= w 61) (= w 15649)) (= tt 99)) (borrow ks ksq (diag ksq 3 p 1000003 tt)) ())",
  "()"
 ],
 [
  "spec-ty",
  "(if (= w 439788660068) (borrow! ks ksq (spec-ty src ksq a1 np rn rt 0))",
  "(if false (borrow! ks ksq (spec-ty src ksq a1 np rn rt 0))"
 ],
 [
  "spec-ty",
  "(if (and (= w 46) (= (peek src a1) 40))",
  "(if false"
 ],
 [
  "spec-ty",
  "(if (or (= (peek src hp) 40) (and (>= (peek src hp) 48) (<= (peek src hp) 57)) (and (= (peek src hp) 45) (>= (peek src (+ hp 1)) 48) (<= (peek src (+ hp 1)) 57)) (= (peek src hp) 34) (= w 1702195828) (= w 435728179558))",
  "(if (= (peek src hp) 40)"
 ],
 [
  "lit-head",
  "(if (or (= w 1702195828) (= w 435728179558)) 2 (if (= c0 34) 3 0))",
  "(if (or (= w 1702195828) (= w 435728179558)) 2 0)"
 ],
 [
  "gen",
  "(if (= lh 1) (borrow ks ksq (diag ksq 32 p1 1 0))",
  "(if false (borrow ks ksq (diag ksq 32 p1 1 0))"
 ],
 [
  "gen",
  "(if (!= (lit-head src p1) 0)",
  "(if false"
 ],
 [
  "fn-names",
  "(if dup\n",
  "(if false\n"
 ],
 [
  "site-of",
  "(if (= w 28516)",
  "(if false"
 ],
 [
  "site-of",
  "(if (= w 26217)",
  "(if false"
 ],
 [
  "site-of",
  "(borrow! ks ksq (site-of src ksq s2 k (+ d 1)))",
  "0"
 ],
 [
  "gen",
  "(if (and (= w 499984983137) (= (deref (. ks copy)) 0) (= (deref (. ks strict)) 1))",
  "(if false"
 ],
 [
  "q-open",
  "(if (= tw 1953066613) 4",
  "(if (= tw 1953066613) 0"
 ],
 [
  "q-open",
  "(if (= tw 1701147252) 99",
  "(if (= tw 1701147252) 0"
 ],
 [
  "first-nonlit",
  "(recur (skip-ws src (skip-form src q)))",
  "a1"
 ],
 [
  "rgn-seen",
  "(if (> (borrow ks ksq (var-name (. ksq vars) k)) (get (. ks rgns) (* 2 (+ ri 1)))) 1000000 ri)",
  "ri"
 ],
 [
  "name-twice",
  "(if dup np (recur",
  "(if false np (recur"
 ],
 [
  "field-shape",
  "(if (or (= fi 1) (= fi 2) (= fi 5)) (let ((d",
  "(if false (let ((d"
 ],
 [
  "gen-binop",
  "(if (and (or (= la 0) (!= ta 6)) (or (is-int ta) (is-float ta))) ta",
  "(if (and (= la 0) (or (is-int ta) (is-float ta))) ta"
 ],
 [
  "site-of",
  "(< (borrow! ks ksq (gs-find ksq p)) (get (. ks targs) 461))",
  "(!= (borrow! ks ksq (gs-find ksq p)) 1000000)"
 ],
 [
  "program",
  "(set-at (. ks targs) 461 (get (. ks targs) 460))",
  "()"
 ],
 [
  "bind-region",
  "(borrow ks ksq (diag ksq 23 pos 1 0))\n",
  "(borrow ks ksq (diag ksq 23 pos 0 0))\n"
 ],
 [
  "bind-region",
  "(if (!= actual 999) (borrow ks ksq (diag ksq 23 pos 1 0)) ())",
  "(if (!= actual 999) (borrow ks ksq (diag ksq 23 pos 0 0)) ())"
 ],
 [
  "fn-rgn-arg",
  "(diag ksq 23 x 1 0)",
  "(diag ksq 23 x 0 0)"
 ],
 [
  "fn-gen-ty",
  "(set-at (. ks targs) 462 (+ (get (. ks targs) 462) 1))",
  "()"
 ],
 [
  "gs-res",
  "(if (or guess (!=",
  "(if (or false (!="
 ],
 [
  "diag-late",
  "(if (= (get (. ks targs) 463) 0) (if",
  "(if true (if"
 ],
 [
  "parse-type",
  "(set-at (. ks targs) 463 (+ pos 1))",
  "()"
 ],
 [
  "spec-tycheck",
  "(set-at (. ks targs) 463 s0)",
  "()"
 ],
 [
  "q-open",
  "(set-at (. ks targs) 463 s0)",
  "()"
 ],
 [
  "spec-view",
  "(if (or (= u 40017) (= u 50017) (= u 60017)) 999992",
  "(if false 999992"
 ],
 [
  "spec-view",
  "(if (or (= u 17) (= u 98)) 999997",
  "(if (= u 17) 999997"
 ],
 [
  "spec-params",
  "(if (= tw 7500915) (mk-arr 17 0) (if (= tw 1701147252)",
  "(if (= tw 7500915) 0 (if (= tw 1701147252)"
 ],
 [
  "unfold-shape",
  "(!= (borrow! ks ksq (find-spec src ksq hp (- (sym-end src hp) hp))) 1000000)",
  "true"
 ],
 [
  "gen",
  "(= (deref (. ks strict)) 1)) (do (borrow! ks ksq (spec-names src ksq (skip-ws src e) nl 0)) (let ((g (borrow! ks ksq (spec-ty src ksq (skip-ws src e) nl 0 0 0)))) ()))",
  "(= (deref (. ks strict)) 1)) (do () (let ((g (borrow! ks ksq (spec-ty src ksq (skip-ws src e) nl 0 0 0)))) ()))"
 ],
 [
  "lemma-walk",
  "(borrow! ks ksq (unfold-shape src ksq a))",
  "()"
 ],
 [
  "diag-say",
  "(if (= a 1) (say \"E-PROOF-UNFOLD\") (say \"E-PROOF-USE\"))",
  "(say \"E-PROOF-USE\")"
 ],
 [
  "shape-at",
  "(if (= mode 5) (let ((d (name-twice src p 1)))",
  "(if false (let ((d (name-twice src p 1)))"
 ],
 [
  "gen-try",
  "(if (and (= hint 0) (!= tb 6) (or (is-int tb) (is-float tb))) tb hint)",
  "hint"
 ],
 [
  "sv-at",
  "(if (and (!= (peek src ep) 40) (= w 7500915)) 999992 (if",
  "(if (and (!= (peek src ep) 40) (= w 7500915)) 0 (if"
 ],
 [
  "sv-at",
  "(if (= w 7500915) (the u64 999997) (if (= w 1701147252)",
  "(if false (the u64 999997) (if (= w 1701147252)"
 ],
 [
  "gen-binop",
  "(borrow ks ksq (diag ksq 32 (skip-ws src e) 1 0))) ())\n",
  "()) ())\n"
 ],
 [
  "lemma-walk",
  "(if (or (= g 0) (= g 4) (= g 5)) () (borrow ks ksq (diag ksq 36 f 4 g)))",
  "()"
 ],
 [
  "spec-params",
  "(if (and (>= t0 100) (< t0 10000)) t0 0)",
  "0"
 ],
 [
  "spec-params",
  "(if (= tw 1701147252) (mk-arr 99 0) (if",
  "(if (= tw 1701147252) 0 (if"
 ],
 [
  "q-open",
  "(if (= tw 1701147252) (mk-arr 99 0) (if",
  "(if (= tw 1701147252) 0 (if"
 ],
 [
  "spec-view",
  "(if (or (= u 40099) (= u 50099) (= u 60099)) 999991",
  "(if false 999991"
 ],
 [
  "spec-ty",
  "(if (= ta 999991) 99 (if",
  "(if (= ta 999991) 999998 (if"
 ],
 [
  "q-open",
  "(and (= (peek src tp) 40) (= (word src (skip-ws src (+ tp 1)) (sym-end src (skip-ws src (+ tp 1)))) 7500385) (= tw 1953066613)) (and",
  "false (and"
 ],
 [
  "spec-tycheck",
  "(if (or (= tw 7630441) (and (= (peek src tp) 40) (= (word src (skip-ws src (+ tp 1)) (sym-end src (skip-ws src (+ tp 1)))) 7500385) (= tw 1953066613))) ()",
  "(if (= tw 7630441) ()"
 ],
 [
  "pat",
  "(borrow ks ksq (diag ksq 17 hn 0 13))",
  "(borrow ks ksq (diag ksq 1 hn 0 0))"
 ],
 [
  "pat",
  "(borrow ks ksq (diag ksq 38 z cnt (+ i 1)))",
  "(borrow ks ksq (diag ksq 1 z 0 0))"
 ],
 [
  "diag-say",
  "(if (= b 13) (say \"unknown constructor \")",
  "(if (= b 99) (say \"unknown constructor \")"
 ],
 [
  "parse-type",
  "(= et 0) (and (>= et 5) (<= et 6)) (and (or",
  "(= et 0) (and (>= et 4) (<= et 6)) (and (or"
 ],
 [
  "diag-late",
  "(if (= (get (. ks targs) 464) 0) (if (= (get (. ks targs) 465) 0)",
  "(if true (if (= (get (. ks targs) 465) 0)"
 ],
 [
  "not-type",
  "(if (and (!= fj 1000000)",
  "(if (and false (!= fj 1000000)"
 ],
 [
  "not-type",
  "(if (and (!= sj 1000000)",
  "(if (and false (!= sj 1000000)"
 ],
 [
  "fn-effs",
  "(borrow! ks ksq (not-type src ksq an (- ae an)))",
  "1"
 ],
 [
  "effects-at",
  "(borrow! ks ksq (not-type src ksq an (- ae an)))",
  "1"
 ],
 [
  "catch-mask",
  "(if (= ti 1000000) (let ((bk",
  "(if false (let ((bk"
 ],
 [
  "spec-params",
  "(if (= tw 1953066613) (mk-arr 4 0) (if",
  "(if false (mk-arr 4 0) (if"
 ],
 [
  "q-open",
  "(if (= tw 1953066613) (mk-arr 4 0) (if",
  "(if false (mk-arr 4 0) (if"
 ],
 [
  "spec-view",
  "(if (or (= u 40004) (= u 50004) (= u 60004)) 999990",
  "(if false 999990"
 ],
 [
  "sv-at",
  "(if (and (!= (peek src ep) 40) (= w 1953066613)) 999990 (if",
  "(if false 999990 (if"
 ],
 [
  "spec-ty",
  "(= ta 999990) (= ta 999979) (= ta 999989)",
  "(= ta 999979) (= ta 999989)"
 ],
 [
  "spec-ty",
  "(if (= ta 999990) 4 (if",
  "(if (= ta 999990) 999998 (if"
 ],
 [
  "val-par",
  "(if (and (>= t 1000) (< t 10000))",
  "(if false"
 ],
 [
  "val-par",
  "(if (= t g)\n      true",
  "(if (= t g)\n      false"
 ],
 [
  "sig-has",
  "(if (borrow! ks ksq (val-par ksq rt (+ 40 k)))",
  "(if (borrow! ks ksq (has-par ksq rt (+ 40 k)))"
 ],
 [
  "sig-has",
  "(if (borrow! ks ksq (val-par ksq pt (+ 40 k))) true",
  "(if (borrow! ks ksq (has-par ksq pt (+ 40 k))) true"
 ],
 [
  "defn-body",
  "(if (!= sp0 0) (do (borrow! ks ksq (spec-names src ksq sp0 sn0 0))",
  "(if false (do (borrow! ks ksq (spec-names src ksq sp0 sn0 0))"
 ],
 [
  "fn-effs",
  "(if (>= ti 1000000) (borrow! ks ksq (not-type",
  "(if (= ti 1000000) (borrow! ks ksq (not-type"
 ],
 [
  "effects-at",
  "(if (>= ti 1000000) (borrow! ks ksq (not-type",
  "(if (= ti 1000000) (borrow! ks ksq (not-type"
 ],
 [
  "gen-if",
  "(if (= hint 0) (borrow ks ksq (diag ksq 32 (skip-ws src pc) 1 0)) (borrow! ks ksq (check ksq (skip-ws src pc) 6 hint)))",
  "(borrow ks ksq (diag ksq 32 (skip-ws src pc) 1 0))"
 ],
 [
  "gen-match",
  "(if (= hint 0) (borrow ks ksq (diag ksq 32 (skip-ws src bodyp) 1 0)) (borrow! ks ksq (check ksq (skip-ws src bodyp) 6 hint)))",
  "(borrow ks ksq (diag ksq 32 (skip-ws src bodyp) 1 0))"
 ],
 [
  "gen-binop",
  "(if (= hint 0) (borrow ks ksq (diag ksq 32 (skip-ws src e) 3 0)) (borrow! ks ksq (check ksq (skip-ws src e) 6 hint)))",
  "(borrow ks ksq (diag ksq 32 (skip-ws src e) 3 0))"
 ],
 [
  "bool-hint",
  "    :body\n    3))",
  "    :body\n    0))"
 ]
 ,
 [
  "gen-not",
  "(let ((bh (borrow! ks ksq (bool-hint src ksq (skip-ws src e))))) (set! (. ks hint) bh))",
  "()"
 ],
 [
  "gen-if",
  "(let ((bh (borrow! ks ksq (bool-hint src ksq (skip-ws src e))))) (set! (. ks hint) bh))",
  "()"
 ],
 [
  "gen-andor",
  "(let ((bh (borrow! ks ksq (bool-hint src ksq x)))) (set! (. ks hint) bh))",
  "()"
 ],
 [
  "form-hint",
  "(if (= (borrow! ks ksq (bool-hint src ksq p)) 3) hint 0)",
  "hint"
 ],
 [
  "form-hint",
  "(if (or (= hint 0) (is-int hint) (is-float hint) (!= (peek src p) 40))\n      0",
  "(if true\n      0"
 ],
 [
  "q-open",
  "(and (= (peek src tp) 40) (= (word src (skip-ws src (+ tp 1)) (sym-end src (skip-ws src (+ tp 1)))) 7500385) (= tw 1953066613))",
  "(and (= (peek src tp) 40) (= tw 1953066613))"
 ],
 [
  "gen-recur",
  "(if (= cn (deref (. ks lpcnt))) () (borrow ks ksq (diag ksq 54 p1 (deref (. ksq lpcnt)) cn)))",
  "()"
 ],
 [
  "parse-type",
  "(do (if (= (get (. ks targs) 466) 0) (borrow ks ksq (diag ksq 1 pos 0 0)) ()) 0)",
  "(do (borrow ks ksq (diag ksq 1 pos 0 0)) 0)"
 ],
 [
  "parse-type",
  "(if (= (get (. ks targs) 466) 0) (borrow ks ksq (diag ksq 1 ip 0 0)) ())",
  "(borrow ks ksq (diag ksq 1 ip 0 0))"
 ],
 [
  "parse-type",
  "(if (or (= (get (. ks targs) 466) 0) (!= (peek src (skip-ws src (skip-form src ep))) 41)) (borrow ks ksq (diag ksq 1 pos 0 0)) ())",
  "(borrow ks ksq (diag ksq 1 pos 0 0))"
 ],
 [
  "q-open",
  "(do (set-at (. ks targs) 466 1) (let",
  "(do (set-at (. ks targs) 466 0) (let"
 ],
 [
  "spec-tycheck",
  "(do (set-at (. ks targs) 466 1) (let",
  "(do (set-at (. ks targs) 466 0) (let"
 ],
 [
  "strip-ref",
  "(if (= hw 7239535)",
  "(if false"
 ],
 [
  "strip-ref",
  "(if (or (= hw 38) (= hw 8486))",
  "(if false"
 ],
 [
  "q-open",
  "(let ((ep (strip-ref src (the u64 (if (= (peek src (strip-ref src tp)) 40) (skip-ws src (sym-end src (skip-ws src (+ (strip-ref src tp) 1)))) (strip-ref src tp))))))",
  "(let ((ep (the u64 (if (= (peek src tp) 40) (skip-ws src (sym-end src (skip-ws src (+ tp 1)))) tp))))"
 ],
 [
  "spec-params",
  "(let ((ep (strip-ref src (the u64 (if (= (peek src (strip-ref src tp)) 40) (skip-ws src (sym-end src (skip-ws src (+ (strip-ref src tp) 1)))) (strip-ref src tp))))))",
  "(let ((ep (the u64 (if (= (peek src tp) 40) (skip-ws src (sym-end src (skip-ws src (+ tp 1)))) tp))))"
 ],
 [
  "sv-at",
  "(let ((tp (strip-ref src tp)))",
  "(let ((tp tp))"
 ],
 [
  "q-open",
  "(if (and (= (peek src ep) 40) (= (word src (skip-ws src (+ ep 1)) (sym-end src (skip-ws src (+ ep 1)))) 7500385)) (arr2-view src ep)",
  "(if false 999989"
 ],
 [
  "spec-params",
  "(if (and (= (peek src ep) 40) (= (word src (skip-ws src (+ ep 1)) (sym-end src (skip-ws src (+ ep 1)))) 7500385)) (arr2-view src ep)",
  "(if false 999989"
 ],
 [
  "spec-ty",
  "(if (= ta 999989) 999988 (if (= ta 999988) 0 (if (and (>= ta 999980) (<= ta 999986)) (+ ta 10) 999998)))",
  "999998"
 ],
 [
  "spec-ty",
  "(= ta 999989) (= ta 999988) (= ta 999997) (and (>= ta 999980) (<= ta 999986))) ()",
  "(= ta 999997)) ()"
 ],
 [
  "err-bit",
  "(if (= c 1) 48",
  "(if (= c 1) 1000000"
 ],
 [
  "scalar-word",
  "(if (= w 3421813) 1",
  "(if (= w 3421813) 0"
 ],
 [
  "gen-try",
  "(do (borrow! ks ksq (load ksq (+ nl 2))) (if (= (deref (. ks target)) 0) (borrow! ks ksq (emit4 ksq 4181722112)) (borrow! ks ksq (emit4 ksq 8729859))) (borrow! ks ksq (store ksq (+ nl 2))))",
  "()"
 ],
 [
  "gen-raise",
  "(if (!= (err-bit ta) 1000000) (borrow! ks ksq (add-err ksq (err-bit ta))) ())",
  "()"
 ],
 [
  "gen-raise",
  "(if (!= (err-bit ta) 1000000) (err-bit ta) 0)",
  "0"
 ],
 [
  "gen-raise",
  "(if (= ta 6) (borrow ks ksq (diag ksq 32 e 1 0))",
  "(if false (borrow ks ksq (diag ksq 32 e 1 0))"
 ],
 [
  "gen-raise",
  "(= ta 97) (!= (err-bit ta) 1000000))",
  "(= ta 97))"
 ],
 [
  "say-effs",
  "(say-bit-name (- k 48))",
  "(say-bit-name (+ 52 k))"
 ],
 [
  "catch-mask",
  "(if (!= (scalar-word (word src tn tne)) 0) (err-bit",
  "(if false (err-bit"
 ],
 [
  "effects-at",
  "(let ((ti (if (!= (scalar-word (word src an ae)) 0)",
  "(let ((ti (if false"
 ],
 [
  "fn-effs",
  "(let ((ti (if (!= (scalar-word (word src an ae)) 0)",
  "(let ((ti (if false"
 ],
 [
  "spec-names",
  "(if (or (!= (borrow! ks ksq (find-fn src ksq p (- e p))) 1000000) (!= (borrow! ks ksq (find-spec src ksq p (- e p))) 1000000)) (borrow! ks ksq (spec-val src ksq p np rn))",
  "(if false (borrow! ks ksq (spec-val src ksq p np rn))"
 ],
 [
  "spec-val",
  "(if (in-pre src fp p)\n                        (borrow ks ksq (diag ksq 40 p 0 0))",
  "(if false\n                        (borrow ks ksq (diag ksq 40 p 0 0))"
 ],
 [
  "spec-val",
  "(if (!= (get (. ks fgens) fi) 0)\n                          (borrow ks ksq (diag ksq 17 p 0 7))\n                          ())",
  "(borrow ks ksq (diag ksq 17 p 0 7))"
 ],
 [
  "in-pre",
  "(= (word src i (sym-end src i)) 1701998650)",
  "true"
 ],
 [
  "spec-val",
  "(if (in-def src fp p)\n                      ;",
  "(if false\n                      ;"
 ],
 [
  "parse-type",
  "(do (set-at (. ks targs) 467 a0) (if (= t 98) (set-at (. ks targs) 463 s0) ()) t)))))\n; an array of unit",
  "(do (set-at (. ks targs) 467 a0) (if false (set-at (. ks targs) 463 s0) ()) t)))))\n; an array of unit"
 ],
 [
  "parse-type",
  "(do (set-at (. ks targs) 467 a0) (if (= t 98) (set-at (. ks targs) 463 s0) ()) t)))))\n(let ((el-once",
  "(do (set-at (. ks targs) 467 a0) (if false (set-at (. ks targs) 463 s0) ()) t)))))\n(let ((el-once"
 ],
 [
  "arr2-view",
  "(if (and (>= c 999990) (<= c 999996)) (- c 10) 999989)",
  "999989"
 ],
 [
  "sv-at",
  "(if (and (>= c 999990) (<= c 999996)) (- c 10) 999989)",
  "999989"
 ],
 [
  "spec-ty",
  "(if (and (>= ta 999980) (<= ta 999986)) (+ ta 10) 999998)",
  "999998"
 ],
 [
  "spec-view",
  "(if (and (>= t 999979) (<= t 999998)) t",
  "(if (and (>= t 999988) (<= t 999998)) t"
 ],
 [
  "q-open",
  "7500385)) (arr2-view src ep)",
  "7500385)) 999989"
 ],
 [
  "spec-params",
  "7500385)) (arr2-view src ep)",
  "7500385)) 999989"
 ],
 [
  "say-type",
  "(do (say \"(arr \") (say-type ks (+ t 10) (+ d 1)) (os-put 41))",
  "(say \"(arr\")"
 ],
 [
  "pq-arg",
  "(borrow ks ksq (diag ksq 17 p 0 0))\n              ; a defspec",
  "(borrow ks ksq (diag ksq 40 p 0 0))\n              ; a defspec"
 ],
 [
  "gen-binop",
  "(do (if (and (is-flit src (skip-ws src pa)) (is-float tb) (!= ta 6) (!= ta 0) (not (is-float ta)))",
  "(do (if false"
 ],
 [
  "gen-fbinop",
  "(if (is-float tb) () (borrow ks ksq (diag ksq 32 (skip-ws src e) 2 0)))",
  "(if (is-float tb) () (borrow ks ksq (diag ksq 3 e 1000006 tb)))"
 ],
 [
  "gen-fbinop",
  "(set! (. ks hint) (the u64 (if (is-float hint) hint 0))) (borrow! ks ksq (g src ksq bp nl))",
  "(borrow! ks ksq (g src ksq bp nl))"
 ],
 [
  "gen-fbinop",
  "(if (and (not (is-float hint)) (is-flit src (skip-ws src bp))) (borrow ks ksq (diag ksq 32 (skip-ws src e) (the u64 (if (= hint 0) 3 2)) 0)) ())",
  "()"
 ],
 [
  "gen-new",
  "(do (if (= ri 1000000) (borrow ks ksq (diag ksq 15 x 0 0)) ()) (set! (. ks newrgn) (+ ri 1))",
  "(do (set! (. ks newrgn) (+ ri 1))"
 ],
 [
  "gen-new-arr",
  "(do (if (= ri 1000000) (borrow ks ksq (diag ksq 15 x 0 0)) ()) (set! (. ks hint) 1)",
  "(do (set! (. ks hint) 1)"
 ],
 [
  "pq-arg",
  "(borrow ks ksq (diag ksq 17 p 0 4))",
  "(borrow ks ksq (diag ksq 40 p 0 0))"
 ],
 [
  "pq-arg",
  "(borrow ks ksq (diag ksq 17 p 0 6))",
  "(borrow ks ksq (diag ksq 40 p 0 0))"
 ],
 [
  "defn-body",
  "(let ((pb (do (if (= (deref (. ks copy)) 0)\n",
  "(let ((pb (do (if (and (= (deref (. ks copy)) 0) (= (deref (. ks strict)) 1))\n"
 ],
 [
  "lookup-fn",
  "(or (!= (borrow! ks ksq (find-region src ksq p n)) 1000000) (!= (borrow! ks ksq (find-gen src ksq p n)) 1000000))",
  "(!= (borrow! ks ksq (find-region src ksq p n)) 1000000)"
 ],
 [
  "shape-at",
  "(if (and (!= (- n 1) ar) (not (in-fnty-cond src p)))",
  "(if (!= (- n 1) ar)"
 ],
 [
  "in-fnty-cond",
  "(if (and arrow (or (= kw 1701998650) (= kw 500152889402))) (+ q (shl (the u64 1) 62)) q)",
  "q"
 ],
 [
  "gen",
  "(if (= nr (get (. ks fnrgn) fi)) () (borrow ks ksq (diag ksq 44 p1 (get (. ks fnrgn) fi) nr)))",
  "()"
 ],
 [
  "gen-binop",
  "(if (and (!= hint 0) (not (is-cmp w))) (borrow! ks ksq (check ksq (skip-ws src e) 6 hint))",
  "(if false (borrow! ks ksq (check ksq (skip-ws src e) 6 hint))"
 ],
 [
  "gen-binop",
  "(if (and (!= ta 0) (!= ta 6)) ta (if (and (not (is-cmp w))",
  "(if false ta (if (and (not (is-cmp w))"
 ],
 [
  "gen-fbinop",
  "(the u64 (if (= hint 0) 3 2))",
  "3"
 ],
 [
  "gen",
  "(gen-fbinop src ksq gen p1 e nl w (the u64 (if (is-cmp w) 0 hint)))",
  "(gen-fbinop src ksq gen p1 e nl w (the u64 (if (and (not (is-cmp w)) (is-float hint)) hint 0)))"
 ],
 [
  "parse-type",
  "(if (and (= poly 1) (not (= (peek src (skip-ws src (+ lp0 1))) 41))) (borrow! ks ksq (fn-names src ksq lp0)) 0)",
  "(if (= poly 1) (borrow! ks ksq (fn-names src ksq lp0)) 0)"
 ],
 [
  "lookup-fn",
  "(if (and (= hd 0) (!= (borrow! ks ksq (find-spec src ksq p n)) 1000000)) 11",
  "(if false 11"
 ],
 [
  "gen-deref",
  "(!= (count-forms src e) 1)) (borrow ks ksq (diag ksq 56 p 1 (count-forms src e))) ())",
  "false) (borrow ks ksq (diag ksq 56 p 1 (count-forms src e))) ())"
 ],
 [
  "defspec-check",
  "(if true\n                      (do\n                        (if (!= pre 0)",
  "(if (= (deref (. ks strict)) 1)\n                      (do\n                        (if (!= pre 0)"
 ],
 [
  "say-type",
  "(if (= t 999992) (say \"(arr str)\")",
  "(if false (say \"(arr str)\")"
 ],
 [
  "say-type",
  "(if (or (= t 999979) (= t 999990))",
  "(if (or (= t 999979) false)"
 ],
 [
  "say-type",
  "(if (= t 999991) (say \"(arr tree)\")",
  "(if false (say \"(arr tree)\")"
 ],
 [
  "parse-type",
  "(if (or (= w 7500915) (= w 7630441))",
  "(if (= w 7500915)"
 ],
 [
  "diag-late",
  "(if (= (get (. ks targs) 465) 0) () (diag ks 0 (- (get (. ks targs) 465) 1) 3 0))",
  "()"
 ],
 [
  "diag-say",
  "(if (= a 3) (say \"type int has no run-time representation\")",
  "(if false (say \"type int has no run-time representation\")"
 ],
 [
  "say-type",
  "(if (= t 96) (say \"int\")",
  "(if false (say \"int\")"
 ],
 [
  "is-int",
  "(or (= t 1) (= t 2) (= t 96)",
  "(or (= t 1) (= t 2)"
 ],
 [
  "int-signed",
  "(= t 14) (= t 96))",
  "(= t 14))"
 ],
 [
  "err-bit",
  "(if (or (= c 1000060) (= c 96)) 60",
  "(if (= c 1000060) 60"
 ],
 [
  "mac-define",
  "(if (or (bad-name orig nm nme) (= (peek orig nm) 58)) (diag ks 25 nm 0 1) ())",
  "(if (bad-name orig nm nme) (diag ks 25 nm 0 1) ())"
 ],
 [
  "pat",
  "(if (borrow! ks ksq (is-of ksq ty ti)) () (borrow ks ksq (diag ksq 51 pos ty (+ 100 ti))))",
  "(if (borrow! ks ksq (is-of ksq ty ti)) () (borrow ks ksq (diag ksq 1 pos 0 0)))"
 ],
 [
  "lemma-walk",
  "(do (if (and (= (deref (. ks copy)) 0) (= (deref (. ks strict)) 1)) (do (borrow! ks ksq (spec-names src ksq q nl 0)) (let ((g (borrow! ks ksq (spec-ty src ksq q nl 0 0 4)))) ())) ()) 0))))))))))))))",
  "(do (if (and (= (deref (. ks copy)) 0) (= (deref (. ks strict)) 1)) (do (borrow! ks ksq (spec-names src ksq q nl 0)) (let ((g (borrow! ks ksq (spec-ty src ksq q nl 0 0 0)))) ())) ()) 0))))))))))))))"
 ],
 [
  "lemma-walk",
  "                      (if (!= (peek src q) 40)\n                        (do (if (and (= (deref (. ks copy)) 0) (= (deref (. ks strict)) 1)) (do (borrow! ks ksq (spec-names src ksq q nl 0)) (let ((g (borrow! ks ksq (spec-ty src ksq q nl 0 0 4)))) ())) ()) 0)",
  "                      (if (!= (peek src q) 40)\n                        (do (if (and (= (deref (. ks copy)) 0) (= (deref (. ks strict)) 1)) (borrow! ks ksq (spec-names src ksq q nl 0)) ()) 0)"
 ],
 [
  "spec-names",
  "(if (or (= w 6648693) (= (peek src hp) 40)",
  "(if (or (= (peek src hp) 40)"
 ],
 [
  "spec-ty",
  "(if (or (= (peek src hp) 41) (= w 110416888229493) (= w 6648693) (= w 128034677158753) (= w 7628140))",
  "(if (or (= (peek src hp) 41) (= w 6648693) (= w 128034677158753) (= w 7628140))"
 ],
 [
  "spec-ty",
  "(if (or (= (peek src hp) 41) (= w 110416888229493) (= w 6648693) (= w 128034677158753) (= w 7628140))",
  "(if (or (= (peek src hp) 41) (= w 110416888229493) (= w 128034677158753) (= w 7628140))"
 ],
 [
  "spec-ty",
  "(if (or (= (peek src hp) 41) (= w 110416888229493) (= w 6648693) (= w 128034677158753) (= w 7628140))",
  "(if (or (= (peek src hp) 41) (= w 110416888229493) (= w 6648693) (= w 7628140))"
 ],
 [
  "spec-ty",
  "                                  (borrow ks ksq (diag ksq 59 a1 0 0))",
  "                                  ()"
 ],
 [
  "gen-call",
  "(if (= ft 6) (borrow ks ksq (diag ksq 32 p1 1 0))",
  "(if false (borrow ks ksq (diag ksq 32 p1 1 0))"
 ],
 [
  "spec-names",
  "(if (= (peek src hp) 40)\n                  (loop ((z hp))",
  "(if false\n                  (loop ((z hp))"
 ],
 [
  "gen-set",
  "(if (and (= ta 6) (!= (peek src p1) 109))",
  "(if false"
 ],
 [
  "gen-set",
  "(and (>= ta 10000) (< ta 20000))) 1000005 1000001)",
  "true) 1000005 1000001)"
 ],
 [
  "gen-binop",
  "(or (= w 61) (= w 15649) (not (or (= tj 3) (= tj 4)))))",
  "true)"
 ],
 [
  "gen-binop",
  "1000003 1000017)) tj)",
  "1000003 1000003)) tj)"
 ],
 [
  "gen-box",
  "(= tv 3) (= tv 4)",
  "(= tv 3)"
 ],
 [
  "parse-type",
  "(and (>= it 5) (<= it 6))",
  "(and (>= it 4) (<= it 6))"
 ],
 [
  "gen-region",
  " (= (borrow! ks ksq (find-fn src ksq x (- xe x))) (deref (. ks curfn))))",
  ")"
 ],
 [
  "spec-view",
  "(and (>= u 40000) (< u 60000) (is-int (- u (the u64 (if (>= u 50000) 50000 40000)))))",
  "false"
 ],
 [
  "scalar-word",
  "(if (= w 1701147252) 1000062 0)",
  "0"
 ],
 [
  "err-bit",
  "(if (= c 1000062) 62 1000000)",
  "1000000"
 ],
 [
  "say-effs",
  "(if (= k 110) (say \"(err tree)\")",
  "(if false (say \"(err tree)\")"
 ],
 [
  "say-effs",
  "(say-bit-name (- k 48))",
  "(say-type0 ks (bit-scalar (- k 48)))"
 ],
 [
  "gen-set-at",
  "(if (= ta 6) (borrow ks ksq (diag ksq 32 (skip-ws src e) 1 0))\n                ; no reference",
  "(if false (borrow ks ksq (diag ksq 32 (skip-ws src e) 1 0))\n                ; no reference"
 ],
 [
  "gen-set-at",
  "(if (and (or (< ta 10000) (>= ta 30000)) (not (is-array ta))) (borrow ks ksq (diag ksq 3 e 1000001 ta))",
  "(if false (borrow ks ksq (diag ksq 3 e 1000001 ta))"
 ],
 [
  "gen-set-at",
  "(if (and (>= ta 10000) (< ta 30000)) (- ta (the u64 (if (>= ta 20000) 20000 10000))) ta)",
  "ta"
 ],
 [
  "gen-deref",
  "(if (= ta 6) (borrow ks ksq (diag ksq 32 (skip-ws src e) 1 0)) (borrow ks ksq (diag ksq 3 e 1000001 ta)))",
  "(borrow ks ksq (diag ksq 3 e 1000001 ta))"
 ],
 [
  "borrow-type",
  "(= tx 3) (= tx 4) (= tx 98) (= tx 99) (and (>= tx 20) (< tx 40)))",
  "(= tx 3) (= tx 4) (= tx 98) (= tx 99))"
 ],
 [
  "spec-ty",
  "(or (is-flit src fst) (and (= (peek src fst) 40)",
  "(or (is-flit src fst) (and false"
 ],
 [
  "spec-ty",
  "(or (is-flit src fst) (and (= (peek src fst) 40)",
  "(or false (and (= (peek src fst) 40)"
 ],
 [
  "parse-type",
  "; a parameter of unit too, as Rust has it\n(if (or (= t 0) (and (>= t 5) (<= t 6))",
  "; a parameter of unit too, as Rust has it\n(if (or (= t 0) (and (>= t 4) (<= t 6))"
 ],
 [
  "spec-names",
  "(and (!= (peek src hp) 40) (!= (borrow! ks ksq (find-spec src ksq hp (- he hp))) 1000000))) ()",
  "false) ()"
 ],
 [
  "spec-names",
  "(or (!= (borrow! ks ksq (find-fn src ksq p (- e p))) 1000000) (!= (borrow! ks ksq (find-spec src ksq p (- e p))) 1000000))",
  "(!= (borrow! ks ksq (find-fn src ksq p (- e p))) 1000000)"
 ],
 [
  "spec-val",
  "(if (in-def src (get (. ks dspec) (* 3 si)) p) 4 11)",
  "11"
 ],
 [
  "spec-names",
  "(if (= w 7628140)\n                (let ((b (skip-ws src he)))",
  "(if false\n                (let ((b (skip-ws src he)))"
 ],
 [
  "spec-names",
  "                        (do\n                          (borrow! ks ksq (spec-names src ksq (skip-ws src (skip-form src b)) (+ np m) rn))",
  "                        (do\n                          ()"
 ],
 [
  "spec-names",
  "(or (ty-word w) (= w 7500385) (= w 7239535) (= w 38) (= w 8486))",
  "(ty-word w)"
 ],
 [
  "spec-ty",
  "(if (= w 7628140)\n",
  "(if false\n"
 ],
 [
  "program",
  "(!= (peek src (skip-ws src (+ (skip-ws src e) 1))) 64)))) 32 31)",
  "(!= (peek src (skip-ws src (+ (skip-ws src e) 1))) 64)))) 31 31)"
 ],
 [
  "program",
  "(or (= (peek src (skip-ws src e)) 41) (and (= (peek src (skip-ws src e)) 40) (!= (peek src",
  "(or false (and (= (peek src (skip-ws src e)) 40) (!= (peek src"
 ],
 [
  "program",
  "(= (peek src (+ p1 9)) 115))",
  "(= (peek src (+ p1 9)) 0))"
 ],
 [
  "say-shape",
  "(if (= a 32) (say \"E-OP-ADDR\") (say \"E-SHAPE-KIND\"))",
  "(say \"E-SHAPE-KIND\")"
 ],
 [
  "hint-bind",
  "(and (>= hint 5) (<= hint 6))",
  "(and (>= hint 4) (<= hint 6))"
 ],
 [
  "effects-at",
  "(if (= (word src an ae) 491328529774) (set-at (. ks feff) (* 3 nf) (bit-or (get (. ks feff) (* 3 nf)) 64))",
  "(if false ()"
 ],
 [
  "fn-effs",
  "(if (= (word src an ae) 491328529774) (set-at (. ks fnty) (+ b 10) (bit-or (get (. ks fnty) (+ b 10)) 64))",
  "(if false ()"
 ],
 [
  "say-effs",
  "(if (!= (bit-and e 64) 0) (say \"(err never)\") ())",
  "()"
 ],
 [
  "spec-names",
  "(borrow! ks ksq (code-named src ksq hp (- he hp)))) (borrow ks ksq (diag ksq 58 hp 1 0))",
  "false) (borrow ks ksq (diag ksq 58 hp 1 0))"
 ],
 [
  "code-named",
  "(or (= si 1000000) (> (borrow ks ksq (fn-name (. ksq funs) fi)) (get (. ks dspec) (* 3 si))))",
  "(= si 1000000)"
 ],
 [
  "code-named",
  "(and (= si 1000000) (extern-named src (len src) p n))",
  "false"
 ],
 [
  "spec-names",
  "(!= (borrow! ks ksq (find-lem src ksq hp (- he hp))) 1000000)) (borrow ks ksq (diag ksq 59 hp 2 0))",
  "false) (borrow ks ksq (diag ksq 59 hp 2 0))"
 ],
 [
  "spec-names",
  "(if (!= li 1000000)\n",
  "(if false\n"
 ],
 [
  "spec-names",
  "(if (>= li (deref (. ks nlem))) 4 14)",
  "14"
 ],
 [
  "lemma-at",
  "(set! (. ks lemcur) 1)\n                              (if (!= pre 0)",
  "(if (!= pre 0)"
 ],
 [
  "diag-say",
  "(if (= a 1) (say \"executable functions cannot be called in specifications; use a defspec\")",
  "(if false (say \"executable functions cannot be called in specifications; use a defspec\")"
 ],
 [
  "diag-say",
  "(!= b 10) (!= b 11) (!= b 12) (!= b 14) (!= b 15)",
  "(!= b 10) (!= b 11) (!= b 12) (!= b 15)"
 ],
 [
  "sv-at",
  "(if (and (!= (peek src ep) 40) (= w 7171951)) 999979 0)",
  "0"
 ],
 [
  "sv-at",
  "(if (= w 1701147252) (the u64 99) (if (= w 7171951) (the u64 97) (the u64 0)))",
  "(the u64 0)"
 ],
 [
  "spec-view",
  "(if (or (= u 40097) (= u 50097) (= u 60097)) 999979",
  "(if false 999979"
 ],
 [
  "spec-ty",
  "(= ta 999990) (= ta 999979) (= ta 999989)",
  "(= ta 999990) (= ta 999989)"
 ],
 [
  "spec-ty",
  "(if (= ta 999979) 97",
  "(if (= ta 999979) 0"
 ],
 [
  "say-type",
  "(if (= t 999979) (say \"(arr oom)\") (say \"(arr unit)\"))",
  "(say \"(arr unit)\")"
 ],
 [
  "join-rg",
  "(diag ksq 23 pos 2 0)",
  "(diag ksq 23 pos 0 0)"
 ],
 [
  "spec-val",
  "(> (borrow ks ksq (fn-name (. ksq funs) fi)) p) (not (in-def",
  "false (not (in-def"
 ],
 [
  "gen",
  "(borrow! ks ksq (unfold-shape src ksq (skip-ws src e)))\n",
  ""
 ],
 [
  "gen-unbox",
  "(if (= ta 6) (borrow ks ksq (diag ksq 32 e 1 0))",
  "(if false (borrow ks ksq (diag ksq 32 e 1 0))"
 ],
 [
  "spec-params",
  "(if (= tw 7171951) (mk-arr 97 0) 0)",
  "0"
 ],
 [
  "q-open",
  "(if (= tw 7171951) (mk-arr 97 0) 0)",
  "0"
 ],
 [
  "gen-call",
  "(if (and (= ex 0) (!= ck 4) (= (dot-at src p1 e) 0)",
  "(if (and false (!= ck 4) (= (dot-at src p1 e) 0)"
 ],
 [
  "gen-call",
  "(if (and (= ex 0) (!= ck 4) (= (dot-at src p1 e) 0)",
  "(if (and (= ex 0) (= (dot-at src p1 e) 0)"
 ],
 [
  "diag-say",
  "(if (= a 1) (say \"an enum needs a constructor: type.ctor\") (say \"not a function\"))",
  "(say \"not a function\")"
 ],
 [
  "not-type",
  "(the u64 (if (or (extern-named src p p n) (!= (borrow! ks ksq (find-lem src ksq p n)) 1000000)) 5 1))",
  "1"
 ],
 [
  "not-type",
  "(extern-named src p p n)",
  "(extern-named src (len src) p n)"
 ],
 [
  "refine-var",
  "(if (and (not same) (!= want 0) (!= want 5) (!= want 6) (not (borrow! ks ksq (loose ksq want))))",
  "(if false"
 ],
 [
  "gen-call",
  "(if (and (>= vt 1000) (< vt 10000) (borrow! ks ksq (has-unknown ksq vt))) (borrow ks ksq (diag ksq 19 p1 0 vt)) ())",
  "()"
 ],
 [
  "spec-tycheck",
  "(set-at (. ks targs) 463 s0) (set-at (. ks targs) 464 s4)",
  "(set-at (. ks targs) 463 s0)"
 ],
 [
  "q-open",
  "(set-at (. ks targs) 463 s0) (set-at (. ks targs) 464 s4)",
  "(set-at (. ks targs) 463 s0)"
 ],
 [
  "gen-call",
  "(if (and (is-arr pp) (not (is-arr ta))) (borrow ks ksq (diag ksq 3 x pp ta))",
  "(if false (borrow ks ksq (diag ksq 3 x pp ta))"
 ],
 [
  "gen-call",
  "(if (and (= ta 6) (is-arr pp)) (borrow ks ksq (diag ksq 3 x pp ta))",
  "(if false (borrow ks ksq (diag ksq 3 x pp ta))"
 ],
 [
  "gen-binop",
  "(if (and (= ta 5) (= tb 6)) (borrow ks ksq (diag ksq 3 (skip-ws src pa) 5 6))",
  "(if false (borrow ks ksq (diag ksq 3 (skip-ws src pa) 5 6))"
 ],
 [
  "gen-binop",
  "(if (and (or (= ta 6) (and (!= la 0) (!= ta 5))) (= tb 5))",
  "(if false"
 ],
 [
  "gen-binop",
  "(if (and (= ta 5) (!= tb 5) (not (is-cmp w))) (borrow ks ksq (diag ksq 3 p1 1000016 5)) ())",
  "()"
 ],
 [
  "parse-type",
  "(let ((bk (borrow! ks ksq (not-type src ksq p1 (- e1 p1))))) (borrow ks ksq (diag ksq 17 p1 0 bk)))",
  "(borrow ks ksq (diag ksq 17 p1 0 1))"
 ],
 [
  "not-type",
  "(!= (borrow! ks ksq (find-lem src ksq p n)) 1000000)",
  "false"
 ],
 [
  "gen-box",
  "(if (= tv 6) (borrow ks ksq (diag ksq 32 (skip-ws src e) (the u64 (if (is-flit src (skip-ws src e)) 2 1)) 0))",
  "(if false ()"
 ],
 [
  "fn-value",
  "(if (and (!= hint 0) (!= hint 6) (not (is-fn hint))) (borrow ks ksq (diag ksq 3 p hint 0))",
  "(if false ()"
 ],
 [
  "gen-box",
  "(= tv 3) (= tv 4) (= tv 99) (is-fn tv) (and",
  "(= tv 3) (= tv 4) (and"
 ],
 [
  "gen-new",
  "(= tv 3) (= tv 99) (and",
  "(= tv 3) (and"
 ],
 [
  "gen",
  "(if (and (= fi 1000000) (!= (borrow! ks ksq (find-region src ksq p1 (- e p1))) 1000000)) (borrow ks ksq (diag ksq 17 p1 0 4)) ())",
  "()"
 ],
 [
  "mac-define",
  "(if (and (= (- (sym-end orig y) y) (- xe x)) (same orig y x (- xe x))) (diag ks 50 x 8 0) (recur (+ i 1)))",
  "()"
 ],
 [
  "spec-view",
  "(if (and (>= t 999979) (<= t 999998)) t",
  "(if (and (>= t 999980) (<= t 999989)) t"
 ],
 [
  "lookup-fn",
  "(if (and (= hd 1) (!= (borrow! ks ksq (find-spec src ksq p n)) 1000000)) (borrow ks ksq (diag ksq 58 p 2 0))",
  "(if false ()"
 ],
 [
  "gen-len",
  "(set! (. ks hint) 1000012)",
  "()"
 ],
 [
  "gen-get",
  "(set! (. ks hint) 1000002)",
  "()"
 ],
 [
  "gen-set",
  "(!= (count-forms src e) 2)) (borrow ks ksq (diag ksq 56 (- p1 1) 2 (count-forms src e))) ())",
  "false) (borrow ks ksq (diag ksq 56 (- p1 1) 2 (count-forms src e))) ())"
 ],
 [
  "gen-loop",
  "(if (= (deref (. ks copy)) 0)\n                                                          (if (= (peek src dp) 40)",
  "(if (and (= (deref (. ks copy)) 0) (= (deref (. ks strict)) 1))\n                                                          (if (= (peek src dp) 40)"
 ],
 [
  "gen-loop",
  "(do (if (= (deref (. ks copy)) 0) (do (borrow! ks ksq (spec-names src ksq t472 n2 0))",
  "(do (if (and (= (deref (. ks copy)) 0) (= (deref (. ks strict)) 1)) (do (borrow! ks ksq (spec-names src ksq t472 n2 0))"
 ],
 [
  "lookup-fn",
  "(if (and (= hd 0) (!= (borrow! ks ksq (find-lem src ksq p n)) 1000000)) 14",
  "(if false 14"
 ],
 [
  "gen",
  "(if (= (peek src p1) 40) (let ((z (borrow! ks ksq (gen src ksq p1 nl)))) ()) ())",
  "()"
 ],
 [
  "gen-binop",
  "(not (and (not (is-cmp w)) (or (is-int hint) (is-float hint))))",
  "(not (or (is-int hint) (is-float hint)))"
 ],
 [
  "gen-cast",
  "(let ((xe (skip-form src x)))",
  "(let ((xe (sym-end src x)))"
 ],
 [
  "borrow-type",
  "(= tx 3) (= tx 4) (= tx 98) (= tx 99) (and",
  "(= tx 3) (= tx 98) (= tx 99) (and"
 ],
 [
  "odd-type",
  "(if (and (= (peek src b) 40) (= bw 7500385)) 15\n",
  "(if false 15\n"
 ],
 [
  "odd-type",
  "(the u64 (if (= (word src b (sym-end src b)) 491328529774) 17 0))",
  "0"
 ],
 [
  "odd-type",
  "(if (or (= cw 38) (= cw 8486))\n                            16",
  "(if false\n                            16"
 ],
 [
  "parse-type",
  "(let ((ob (the u64 (if (= (get (. ks targs) 466) 0) (odd-type src pos) 0))))",
  "(let ((ob (the u64 (odd-type src pos))))"
 ],
 [
  "spec-names",
  "(if (= na npar) () (borrow ks ksq (diag ksq 18 p npar na)))",
  "()"
 ],
 [
  "gs-hint-res",
  "(and (>= hint 5) (<= hint 6))",
  "(and (>= hint 4) (<= hint 6))"
 ],
 [
  "borrow-type",
  "(= tx 4) (= tx 98) (= tx 99) (and",
  "(= tx 4) (= tx 99) (and"
 ],
 [
  "gen-len",
  "(= ta 99) (= ta 10098) (= ta 20098))",
  "(= ta 99))"
 ],
 [
  "gen-get",
  "(if (or (is-array ta) (= ta 17) (= ta 10098) (= ta 20098))",
  "(if (or (is-array ta) (= ta 17))"
 ],
 [
  "gen-get",
  "(if (or (= ta 10098) (= ta 20098)) 2 (elv",
  "(if false 2 (elv"
 ],
 [
  "spec-ty",
  "(if (and (!= fi 1000000) (= (get (. ks fgens) fi) 0) (in-def src (borrow ks ksq (fn-name (. ksq funs) fi)) p) (not (in-pre src (borrow ks ksq (fn-name (. ksq funs) fi)) p)))",
  "(if false"
 ],
 [
  "borrow-type",
  "(= tx 98) (= tx 99) (and",
  "(= tx 98) (and"
 ],
 [
  "spec-names",
  "(= w 7239535) (= w 38) (= w 8486)))",
  "(= w 7239535) (= w 8486)))"
 ],
 [
  "spec-names",
  "(= w 7239535) (= w 38) (= w 8486)))",
  "(= w 7239535) (= w 38)))"
 ],
 [
  "odd-type",
  "(if (or (and (= (peek src b) 40) (or (= bw 7239535) (= bw 38) (= bw 8486))) (= (word src b (sym-end src b)) 491328529774)) 18 0)",
  "0"
 ],
 [
  "odd-type",
  "(or (= bw 7239535) (= bw 38) (= bw 8486))",
  "(or (= bw 7239535) (= bw 38))"
 ],
 [
  "odd-type",
  "(if (= cw 7239535) 19",
  "(if false 19"
 ],
 [
  "pat",
  "(if (and (is-arr ft) (< ft 40000)) 999 (get (. ks vrgn) s))",
  "(get (. ks vrgn) s)"
 ],
 [
  "spec-names",
  "(borrow ks ksq (diag ksq 3 a1 1000019 ta)))))",
  "())))"
 ],
 [
  "fn-value",
  "(if (and (!= pp 0) (borrow! ks ksq (pre-bad src ksq pp 0 0))) (borrow ks ksq (diag ksq 40 p 0 0)) ())",
  "()"
 ],
 [
  "pre-bad",
  "(let ((w (word src p (sym-end src p)))) (and (!= w 1702195828) (!= w 435728179558)))",
  "false"
 ],
 [
  "pre-bad",
  "(if (= w 439788660068) (not dot) true)",
  "(if (= w 439788660068) false true)"
 ],
 [
  "pre-bad",
  "(if (or (!= ind 0) (= d 1000000))\n                        true",
  "(if (= d 1000000)\n                        true"
 ],
 [
  "pre-bad",
  "(borrow! ks ksq (pre-bad src ksq bp 1 0))",
  "false"
 ],
 [
  "pre-bad",
  "(if (borrow! ks ksq (pre-bad src ksq a ind 1)) true (borrow! ks ksq (pre-bad src ksq (skip-ws src (skip-form src a)) ind 1)))",
  "(borrow! ks ksq (pre-bad src ksq (skip-ws src (skip-form src a)) ind 1))"
 ],
 [
  "unfold-shape",
  "(or (= li 1000000) (< (get (. ks lems) (* 8 li)) (get (. ks dspec) (* 3 si))))",
  "true"
 ],
 [
  "catch-mask",
  "(if (and (!= fj 1000000) (> (borrow ks ksq (fn-name (. ksq funs) fj)) (borrow ks ksq (td-name (. ksq types) t1)))) (the u64 1000000) t1)",
  "t1"
 ],
 [
  "lemma-at",
  "(if (and (= (deref (. ks strict)) 1) (!= post 0)) (do (set! (. ks lemcur) 1)",
  "(if false (do (set! (. ks lemcur) 1)"
 ],
 [
  "mac-collect",
  "(and (= (word orig h he) 29400294205060464) (!= (count-forms orig (+ p 1)) 2) (do (diag ks 50 p 30 0) true))",
  "false"
 ],
 [
  "mac-define",
  "(if (or (= un 0) (borrow mt mq (name-known orig un (sym-end orig un) orig mq))) () (diag ks 17 un 0 0))",
  "()"
 ],
 [
  "mac-unq-name",
  "(= (tok-count orig p e q (- qe q) 0) (tok-count orig p e q (- qe q) 1))",
  "true"
 ],
 [
  "mac-define",
  "(if (or (= un 0) (borrow mt mq (name-known orig un (sym-end orig un) orig mq))) ()",
  "(if (= un 0) ()"
 ],
 [
  "emit-new-t",
  "(borrow! ks ksq (oom-check ksq 4 (the u64 (if (= s 0) 1 s))))",
  "(borrow! ks ksq (oom-check ksq 4 s))"
 ],
 [
  "gen-new-arr",
  "(if (and (or (is-int ti) (is-float ti) (= ti 3) (= ti 4)",
  "(if (and (or (is-int ti) (is-float ti) (= ti 3)"
 ],
 [
  "gen-box",
  "(= tv 99) (is-fn tv) (and",
  "(= tv 99) (and"
 ],
 [
  "mac-define",
  "(do (shape-at orig ks body 0) (borrow mt mq (mac-unq-name",
  "(do () (borrow mt mq (mac-unq-name"
 ],
 [
  "parse-type",
  "(!= (get (. ks targs) 467) pos)",
  "true"
 ],
 [
  "say-ef",
  "(!= b 10) (or (< b 15) (> b 20)))",
  "(!= b 10) true)"
 ],
 [
  "lemma-walk",
  "(if (= (deref (. ks copy)) 0) (borrow! ks ksq (unfold-shape src ksq a)) ())",
  "()"
 ],
 [
  "program",
  "(if (> nv 1024)",
  "(if (> nv 600)"
 ],
 [
  "inst-of",
  "(>= cnt 256) (= (deref",
  "(>= cnt 100) (= (deref"
 ],
 [
  "inst-of",
  "(if (>= cnt 256) 22 0)",
  "0"
 ],
 [
  "form-same",
  "(let ((pe (if (= (peek src p) 34) (str-end src p) (sym-end src p))))\n                      (let ((qe (if (= (peek src q) 34) (str-end src q) (sym-end src q))))\n                        ",
  "(let ((pe (sym-end src p)))\n                      (let ((qe (sym-end src q)))\n                        "
 ],
 [
  "find-type",
  "(if (= i 0) false (if (and (= (get (. ks rgns) (+ 1 (* 2 i))) n)",
  "(if true false (if (and (= (get (. ks rgns) (+ 1 (* 2 i))) n)"
 ],
 [
  "rep-def-head",
  "(= w 1852204388)",
  "(= w 1852204389)"
 ],
 [
  "say-shape",
  "(if (rep-def-head ks pos (+ pos 1))",
  "(if true"
 ]
];

const buildMutant = async (m, n) => { const [fnName, a, b] = m; const src = fs.readFileSync("examples/kic.ki", "utf8");
  const i = src.indexOf("(publish (defn " + fnName + "\n"); if (i < 0) return "no function " + fnName;
  let j = src.indexOf("\n(publish ", i + 10); if (j < 0) j = src.length;
  const body = src.slice(i, j); if (body.split(a).length !== 2) return "the text to replace is found " + (body.split(a).length - 1) + " times in " + fnName;
  const d = dir + "/mut" + n; fs.rmSync(d, { recursive: true, force: true }); fs.mkdirSync(d, { recursive: true });
  fs.writeFileSync(d + "/kic.ki", src.slice(0, i) + body.split(a).join(b) + src.slice(j) + "\n(build kic-main \"" + d + "/kic.o\")\n");
  const r = await sh("target/debug/ki -s " + q(d + "/store") + " < " + q(d + "/kic.ki") + " > " + q(d + "/check.txt") + " 2>&1; cc -O2 -o " + q(d + "/kic1") + " examples/kic-main.c runtime/ki_rt.c " + q(d + "/kic.o") + " 2>&1");
  return r.code === 0 ? "" : "the spoiled kic.ki does not build (see " + d + "/check.txt)"; };

const args = process.argv.slice(2); const mutants = args.includes("--mutants");
const si = args.indexOf("--seed"); if (si >= 0) st32 = Number(args[si + 1]) | 0;
const oi = args.indexOf("--only"); const only = oi >= 0 ? args[oi + 1].split(",").map(Number) : null;
const nums = args.filter((a, i) => /^\d+$/.test(a) && args[i - 1] !== "--seed"); const N = nums.length ? Number(nums[0]) : 40;
for (const f of ["target/debug/ki", "target/kic/kic1"]) if (!fs.existsSync(f)) { console.log(f + " is missing: run sh examples/build-kic.sh first"); process.exit(2); }
fs.rmSync(dir, { recursive: true, force: true }); fs.mkdirSync(dir, { recursive: true });
let failed = 0;
if (!mutants) {
  for (const [name, G] of Object.entries(GENS)) { const st = await fuzz("target/kic/kic1", N, ["arm64", "riscv64", "x86_64"], G, name);
    console.log(name + ": " + line(st)); if (st.diff || st.kicerr || st.rej) { failed++; for (const e of st.ex) console.log("  " + JSON.stringify(e)); } }
  console.log(failed ? "kic-fuzz: FAILED" : "kic-fuzz: no program differs");
} else {
  // several mutants at once (the commands they run share JOBS); each draws its random programs from a seed of its own
  const todo = MUTANTS.map((m, n) => n).filter(n => !only || only.includes(n)); const said = new Map(); let shown = 0;
  const show = () => { while (shown < todo.length && said.has(todo[shown])) console.log(said.get(todo[shown++])); };
  const seed0 = st32;
  const one = async n => { const m = MUTANTS[n]; const label = "mutant " + n + " (" + m[0] + ")"; const err = await buildMutant(m, n);
    if (err) { failed++; return label + ": " + err; }
    const md = dir + "/mut" + n, kic = md + "/kic1"; const pd = await proofDiffs(kic, md); let how = pd.length ? "proof tests: " + pd.sort().slice(0, 4).join(", ") : "";
    if (!how) { const cd = await ctDiffs(kic, md); if (cd.length) how = "run tests: " + cd.sort().slice(0, 4).join(", "); }
    if (!how) { const dd = await diagDiffs(kic, md); if (dd.length) how = "reports of errors: " + dd.sort().slice(0, 4).join(", "); }
    if (!how) for (const [g, name] of ["g8", "g12", "g11", "g13", "g10", "g7", "g9"].entries()) { st32 = (seed0 + Math.imul(n + 1, 0x9E3779B1) + g) | 0;
      const st = await fuzz(kic, N, ["arm64"], GENS[name], "m" + n + name); if (st.diff) { how = "random programs (" + name + "): " + st.diff + " differ"; break; } }
    if (!how) failed++;
    fs.rmSync(md, { recursive: true, force: true });
    return label + ": " + (how ? "noticed by " + how : "NOT NOTICED"); };
  let next = 0; const MJ = Math.max(1, Math.floor(JOBS / 2));
  await Promise.all(Array.from({ length: Math.min(MJ, todo.length) }, async () => { while (next < todo.length) { const n = todo[next++]; said.set(n, await one(n)); show(); } }));
  console.log(failed ? "kic-fuzz: " + failed + " of " + MUTANTS.length + " mutants not noticed" : "kic-fuzz: every mutant tried was noticed");
}
process.exit(failed ? 1 : 0);
