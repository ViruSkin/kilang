#!/usr/bin/env python3
# Is everything checked of a parameter past the eighth? Each function of the test programs gets N parameters more before
# its own (and each call of it as many zeros); kic must say of the program what it says of it as written: the same code
# of a refusal, or the same exit code when it runs.   python3 examples/kic-pad.py KIC [N]
import re, sys, os, glob, subprocess, concurrent.futures as cf
K = os.path.abspath(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 9
R = os.path.dirname(os.path.abspath(__file__)) + '/kic-tests/'
OUT = os.path.dirname(R[:-1]) + '/../target/pad%d/' % N; os.makedirs(OUT, exist_ok=True)
TOK = re.compile(r'"(?:\\.|[^"\\])*"|;[^\n]*|[()]|[^\s()";]+|\s+')
def pad(t):
    k = TOK.findall(t); w = [i for i, x in enumerate(k) if not x.isspace() and x[0] != ';']; at = {i: n for n, i in enumerate(w)}
    v = lambda n: k[w[n]] if 0 <= n < len(w) else ''
    names = {}
    for n in range(len(w)):
        if v(n) == '(' and v(n+1) == 'defn' and v(n+2) not in ('main', 'kic-main'):
            d, m = 1, n+3
            while d and m < len(w):
                x = v(m); d += (x == '(') - (x == ')')
                if d == 1 and x == ':in' and v(m+1) == '(': names[v(n+2)] = m+1; break
                m += 1
    for n in range(len(w)):         # a function used in any way but called by name is left as it is
        x = v(n)
        if x in names and v(n-1) != 'defn' and not (v(n-1) == '(' and v(n-2) != '(') and not (v(n-1) == 'rgn' and v(n-2) == '(' and v(n-3) == '('): names.pop(x)
        if x in names and v(n-1) == '(' and v(n+2) == ')' and re.fullmatch(r'[iuf]\d+|bool', v(n+1)): names.pop(x)   # a parameter of that name
    if '(defmacro' in t or len(re.findall(r'\(defn ', t)) != len(set(re.findall(r'\(defn (\S+)', t))): return None
    ins = {}
    for x, m in names.items(): ins[m] = ''.join('(pad%d u64) ' % i for i in range(N))
    for n in range(len(w)):
        x = v(n)
        if x in names and v(n-1) == '(': ins[n] = ' ' + '0 ' * N
        if x in names and v(n-1) == 'rgn':
            m = n
            while v(m) != ')': m += 1
            ins[m] = ' ' + '0 ' * N
    if not ins: return None
    return ''.join(x + (ins.get(at[i], '') if i in at else '') for i, x in enumerate(k))
def said(src, name):
    o = OUT + name; p = subprocess.run([K, 'x86_64', src, o], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=dict(os.environ, KI_LIB=R + 'lib'))
    if p.returncode: m = re.findall(rb':code (\S+)', p.stdout); return 'refused ' + ' '.join(x.decode() for x in m) if m else 'refused'
    try: q = subprocess.run([o], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL, timeout=20); r = 'exit %d %d' % (q.returncode, hash(q.stdout))
    except subprocess.TimeoutExpired: r = 'slow'
    os.remove(o); return r
def one(f):
    t = pad(open(f).read())
    if t is None: return None
    b = f[len(R):].replace('/', '_'); g = os.path.dirname(f) + '/.pad-%d-' % os.getpid() + os.path.basename(f)
    open(g, 'w').write(t)
    try: return f[len(R):], said(f, 'a-' + b), said(g, 'b-' + b)
    finally: os.remove(g)
fs = sorted(set(sum((glob.glob(R + d + '*.ki') for d in ('', 'bad/', 'diag/', 'proof/', 'prove/', 'stop/')), [])) - {R + 'diag/dg-str.ki'})   # a string without its end
import resource; resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
with cf.ThreadPoolExecutor(max(1, (os.cpu_count() or 4) // 2)) as ex: res = [x for x in ex.map(one, fs) if x]
bad = [x for x in res if x[1] != x[2]]
for f, a, b in bad: print('%s: %s; with %d parameters more: %s' % (f, a, N, b))
print('%d programs (%d of them refused): %d as without, %d not' % (len(res), sum(x[1][0] == 'r' for x in res), len(res) - len(bad), len(bad)))
sys.exit(bool(bad))
