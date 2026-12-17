"""Soundness test for the prover and the compiler together.

Random u8 functions are proved and compiled; a check that the prover discharged is left out of
the machine code. Each function is then run on edge-case inputs and compared with a direct
evaluation here: a wrongly discharged check shows up as a wrapped result instead of an abort.

    python3 conformance/fuzz_prove.py SEED COUNT [DEPTH] CMD...
"""
import os
import random
import subprocess
import sys
import tempfile

VALS = [0, 1, 2, 3, 9, 15, 16, 99, 100, 127, 128, 200, 254, 255]


class Abort(Exception):
    pass


def gen(r, d):
    if d <= 0 or r.randrange(5) == 0:
        return ('k', r.choice([0, 1, 2, 3, 7, 10, 100, 128, 200, 255])) if r.randrange(3) == 0 else ('v', r.choice('xy'))
    k = r.randrange(10)
    if k < 5:
        return (r.choice('+-*'), gen(r, d - 1), gen(r, d - 1))
    if k < 7:
        return (r.choice(['/', 'mod']), gen(r, d - 1), ('k', r.choice([1, 2, 3, 10])) if r.randrange(2) else gen(r, d - 1))
    return ('if', (r.choice(['<', '<=', '=', '>']), gen(r, d - 1), gen(r, d - 1)), gen(r, d - 1), gen(r, d - 1))


def src(e):
    return str(e[1]) if e[0] in 'kv' else '(%s %s)' % (e[0], ' '.join(src(x) for x in e[1:]))


def ev(e, env):
    op = e[0]
    if op == 'k':
        return e[1]
    if op == 'v':
        return env[e[1]]
    if op == 'if':
        return ev(e[2], env) if ev(e[1], env) else ev(e[3], env)
    a, b = ev(e[1], env), ev(e[2], env)
    if op in ('<', '<=', '=', '>'):
        return {'<': a < b, '<=': a <= b, '=': a == b, '>': a > b}[op]
    if op in ('/', 'mod'):
        if b == 0:
            raise Abort()
        v = a // b if op == '/' else a % b
    else:
        v = a + b if op == '+' else a - b if op == '-' else a * b
    if not 0 <= v <= 255:
        raise Abort()
    return v


def main(argv):
    seed, count = int(argv[0]), int(argv[1])
    depth, cmd = (int(argv[2]), argv[3:]) if argv[2].isdigit() else (3, argv[2:])
    r = random.Random(seed)
    done = skipped = proved = total = aborts = 0
    for _ in range(count):
        body = gen(r, depth)
        pres = []
        if r.randrange(4):
            pres.append((r.choice(['<', '<=', '>']), ('v', r.choice('xy')), ('k', r.choice([2, 10, 16, 100, 128]))))
            if r.randrange(2):
                pres.append((r.choice(['<=', '<', '>']), ('v', 'x'), ('v', 'y')))
        pre = '(and %s)' % ' '.join(map(src, pres)) if len(pres) > 1 else src(pres[0]) if pres else None
        # w calls f only when :pre holds, so it reaches the instance of f that trusts :pre
        script = ['(publish (defn f :in ((x u8) (y u8)) :out (r u8) :eff () %s :body %s))' % (':pre ' + pre if pre else '', src(body)),
                  '(prove f)',
                  '(publish (defn w :in ((x u8) (y u8)) :out (r u8) :eff () :body %s))' % ('(if %s (f x y) 0)' % pre if pre else '(f x y)')]
        want = []
        for _ in range(16):
            env = {'x': r.choice(VALS) if r.randrange(4) else r.randrange(256), 'y': r.choice(VALS) if r.randrange(4) else r.randrange(256)}
            script.append('(run w %d %d)' % (env['x'], env['y']))
            try:
                want.append('(returned %d)' % (ev(body, env) if all(ev(p, env) for p in pres) else 0))
            except Abort:
                want.append('(aborted')
                aborts += 1
                break
        with tempfile.TemporaryDirectory() as d:
            out = subprocess.run(cmd + ['-s', d], input='\n'.join(script), capture_output=True, text=True).stdout
        if 'E-INTERNAL' in out:
            print('INTERNAL ERROR\n' + '\n'.join(script) + '\n' + out[-800:])
            return 1
        if 'rejected' in out or 'not-rebound' in out:   # e.g. a literal expression out of range
            skipped += 1
            continue
        got = [l[:8] if l.startswith('(aborted') else l for l in out.splitlines() if l.startswith(('(returned', '(aborted'))]
        words = out.split()
        if ':obligations' in words:
            total += int(words[words.index(':obligations') + 1])
            proved += int(words[words.index(':proved') + 1])
        if got != want:
            print('MISMATCH\n' + '\n'.join(script) + '\n  got:      %s\n  expected: %s' % (' '.join(got), ' '.join(want)))
            return 1
        done += 1
    print('fuzz_prove seed %d: %d functions agree (%d skipped); %d of %d obligations proved; %d aborts expected and seen'
          % (seed, done, skipped, proved, total, aborts))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
