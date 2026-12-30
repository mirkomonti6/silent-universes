"""Common ground: exact polynomial ring, time flow of the states, the linear tower.
State: k_a (expansion eigenvalues), s_a (eigenvalues of E + mu/6), L = Lambda/3.
Coordinates: k1=H+2b, k2=H-b+q, k3=H-b-q, r=q^2, m=(s1+s2+s3)/3 = mu/6,
             s_a - m = B sg_a + G (sg_a^2 - (sg_1^2+sg_2^2+sg_3^2)/3),  sg_a = k_a - H.
"""
import flint, itertools, os, re, subprocess, tempfile
from math import gcd
Fr = flint.fmpq
N = ['H', 'b', 'r', 'B', 'G', 'm', 'L']
W = dict(H=1, b=1, r=2, B=1, G=0, m=2, L=2)            # scaling weights
C = flint.fmpq_mpoly_ctx.get(N, flint.Ordering.degrevlex)
H, b, r, B, G, m, L = C.gens(); Z = 0*H; ONE = Z + 1
third = Fr(1, 3)
FLOW = [-H*H + L - 2*b*b - m - 2*third*r,
        -B*b - G*b*b + third*G*r - 2*H*b - b*b + third*r,
        -2*B*r + 4*G*b*r - 4*H*r + 4*b*r,
        B*B - B*H + 2*G*G*b*b + 2*third*G*G*r + 5*G*b*b + 5*third*G*r - 3*m,
        3*B*G + 4*B + G*H, -3*H*m, Z]
P = 9*b*b - r; gb = B - 2*G*b; k1 = H + 2*b; k2k3 = (H - b)**2 - r
tI = (B + G*b)**2 - G*G*r; psi = 2*(B + G*b)*P

def D(f):
    return sum((f.derivative(i)*FLOW[i] for i in range(7)), Z)

def prim(f):
    """primitive integer multiple of f"""
    if f == 0: return f
    d = g = 0
    d = 1
    for c in f.coeffs(): c = Fr(c); d = d*int(c.q)//gcd(d, int(c.q))
    f = f*d
    for c in f.coeffs(): g = gcd(g, int(Fr(c).p))
    return f*Fr(1, g)

def strip(f, U):
    """divide f by all powers of the polynomials in U, make it primitive"""
    for u in U:
        while True:
            q_, rem = divmod(f, u)
            if rem != 0: break
            f = q_
    return prim(f)

def subs(f, **k):
    return f.compose(*[k.get(n, g)+Z for n, g in zip(N, C.gens())], ctx=C)

# V = (X, c, e): X=e1(k1), c=(c2+c3)/2, e=(c2-c3)/(2q); Y=e1(s1) from the constraint
def lin(*A): return [sum((s*v[i] for s, v in A), Z) for i in range(3)]
eX, ec, ee = [ONE, Z, Z], [Z, ONE, Z], [Z, Z, ONE]
Y = lin((-gb, eX), (-psi, ee))
dX = lin((-3*k1, eX), (-ONE, Y)); dc = lin((-(H-b), ec), (-r, ee)); de = lin((-ONE, ec), (H-b+gb, ee))
dY = lin((-3*m, eX), (-(2*k1 + 2*(H-b)), Y), (-2*psi, ec))
def DV(a): return lin((ONE, [D(z) for z in a]), (a[0], dX), (a[1], dc), (a[2], de))
def tower(n):
    R = [lin((ONE, DV(Y)), (-ONE, dY))]
    for _ in range(n): R.append(DV(R[-1]))
    return R
def det3(a, b_, c):
    return (a[0]*(b_[1]*c[2]-b_[2]*c[1]) - a[1]*(b_[0]*c[2]-b_[2]*c[0]) + a[2]*(b_[0]*c[1]-b_[1]*c[0]))
def generators():
    """F0..F5 and the 3x3 minors of the tower with row sum <= 9: all vanish where V != 0"""
    R = tower(5)
    F = [strip(det3(*R[:3]), [P])]
    for _ in range(5): F.append(prim(D(F[-1])))
    M = [strip(det3(*[R[i] for i in t]), [P]) for t in itertools.combinations(range(6), 3) if 3 < sum(t) <= 9]
    return F + M

def show(f, p=0):
    # with a prime p: honest reduction, no division by the content (it could be a multiple of p)
    if not p: f = prim(f)
    o = []
    names = f.context().names() if hasattr(f.context(), 'names') else [str(g) for g in f.context().gens()]
    for mon, c in f.terms():
        a = int(Fr(c).p)*pow(int(Fr(c).q), -1, p) % p if p else int(Fr(c).p)
        if a: o.append(str(a) + ''.join(f'*{n}^{e}' for n, e in zip(names, mon) if e))
    return '+'.join(o).replace('+-', '-') or '0'

def singular(code, timeout=110):
    with tempfile.NamedTemporaryFile('w', suffix='.sing', delete=False) as fh: fh.write(code + '\nquit;\n')
    try: out = subprocess.run(['Singular', '-q', fh.name], capture_output=True, text=True, timeout=timeout).stdout
    finally: os.unlink(fh.name)
    out = '\n'.join(l for l in out.splitlines() if 'redefin' not in l)
    assert '? ' not in out and 'halt' not in out, out[:900]
    return out

def saturated_dim(vs, eqs, sat, ring='0', timeout=110):
    """dimension of the closure of {eqs=0, all sat != 0}; -1 = empty"""
    code = f'LIB "elim.lib"; ring R={ring},({",".join(vs)}),dp; ideal i=' + ',\n'.join(show(e) for e in eqs if e != 0) + ';\ni=slimgb(i);\n'
    code += ''.join(f'i=sat(i,ideal({show(s)}));\n' for s in sat) + 'i=std(i); print("DIM "+string(dim(i))); i;'
    out = singular(code, timeout); return int(re.search(r'DIM (-?\d+)', out)[1]), out.split('\n', 1)[-1]

def ok(msg, cond=True):
    assert cond, 'FAILED: ' + msg
    print('ok  ' + msg, flush=True)
