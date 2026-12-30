"""Consistency of the stored files. Run after sil.py, esJ.py (run_all.sh does it).
1. the rows r_0..r_6 of the tower computed by sil.py (sympy, from E and sigma) and by verifica.py (FLINT) are equal;
2. JA_new.txt (12 generators) is what esJ.py recomputes; 3. f21_aff.txt, the input of affQ.sing, is JA_new.txt on the slice."""
import os, pickle, sys, contextlib, io
os.chdir(os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    exec(open('n9.py').read().split("if __name__")[0])
import sympy as sp
bad = 0
def ok(name, cond):
    global bad; bad += not cond; print('ok    ' if cond else 'FAILED', name, flush=True)
R = pickle.load(open('R.pkl','rb')); old = sp.symbols('k1:4 s1:4 L'); V = sp.symbols('X Y c2 c3'); im = k+s+[zero]
C7 = flint.fmpq_mpoly_ctx.get([str(y) for y in old]+[str(y) for y in V], 'degrevlex')
def conv(e):                                  # sympy polynomial, linear in V -> four FLINT polynomials in H,b,q,c,v,m
    d = [{} for _ in V]
    for mon, co in sp.Poly(e, *old, *V).terms():
        j = mon[7:].index(1); assert sum(mon[7:]) == 1; d[j][mon[:7]] = fmpq(int(co.p), int(co.q))
    C6o = flint.fmpq_mpoly_ctx.get([str(y) for y in old], 'degrevlex')
    return [C6o.from_dict(y).compose(*im, ctx=C) for y in d]
for n, (r2_, r3_) in enumerate(R):
    a, b_ = conv(r2_), conv(r3_)
    ok(f'row r_{n}: two programs agree', all(x == y and x == -z for x, y, z in zip(a, T[n], b_)))
g = {str(y): y for y in CR.gens()}
rd = lambda f: [eval(y.replace('^','**'), g) for y in open(f).read().split(',\n')]
J = rd('JA_new.txt'); ok('JA_new.txt equals the recomputed generators', J == rd('JA_new_check.txt') and len(J) == 12)
o = Hh**0; w = [prim(f.compose(3*o, o, 2*o-m1, B1, G1c, m1, ctx=CR)) for f in J]
A = [prim(eval(y.replace('^','**'), g)) for y in open('f21_aff.txt').read().replace('\n','').split(',')]
same = lambda x, y: x == y or x == -y
ok(f'f21_aff.txt ({len(A)} polynomials) is JA_new.txt with b=1, H=3, r=2-m', len(A) == len(w) and all(any(same(x, y) for y in w) for x in A) and all(any(same(x, y) for x in A) for y in w))
sys.exit(bad > 0)
