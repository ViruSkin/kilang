"""Conformance runner.

    python3 conformance/run.py CMD...            compare CMD against the *.expected files
    python3 conformance/run.py --bless CMD...    (re)write the *.expected files from CMD
    python3 conformance/run.py --native CMD...   the scripts in native/ instead: they compile and run
                                                 code, which only the Rust implementation can do
    python3 conformance/run.py --kic CMD...      for kis (KIC=kic1 in the environment): NAME.kic.expected where
                                                 there is one (kic's prover does not know products)

CMD is the implementation's command line, e.g.  target/debug/ki
Each script runs against a fresh store: CMD -s <tmpdir> < script.ki
"""
import glob
import os
import subprocess
import sys
import tempfile

here = os.path.dirname(os.path.abspath(__file__))


def run(cmd, script):
    with tempfile.TemporaryDirectory() as d, open(script, encoding='utf-8') as f:
        r = subprocess.run(cmd + ['-s', d], stdin=f, capture_output=True, text=True, cwd=os.path.dirname(here))
        return r.stdout + r.stderr


def main(argv):
    bless = '--bless' in argv[:2]
    native = '--native' in argv[:2]
    kic = '--kic' in argv[:2]
    cmd = argv[bless + native + kic:]
    bad = 0
    for script in sorted(glob.glob(os.path.join(here, 'native' if native else '', '*.ki'))):
        out, exp = run(cmd, script), script[:-3] + '.expected'
        if kic and os.path.exists(script[:-3] + '.kic.expected'):
            exp = script[:-3] + '.kic.expected'
        if bless:
            with open(exp, 'w', encoding='utf-8') as f:
                f.write(out)
            continue
        with open(exp, encoding='utf-8') as f:
            want = f.read()
        if out != want:
            bad += 1
            a, b = out.splitlines(), want.splitlines()
            i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
            print('FAIL %s at output line %d' % (os.path.basename(script), i + 1))
            print('  got:      ' + (a[i] if i < len(a) else '<end>'))
            print('  expected: ' + (b[i] if i < len(b) else '<end>'))
    print('conformance: %s' % ('blessed' if bless else 'ok' if not bad else '%d failed' % bad))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
