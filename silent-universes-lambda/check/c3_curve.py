"""Step 4 of the paper. No curve of states: if e1(state) = tau * state' with state' != 0, then k1 k2 k3 = 0 or not type I.
Along such a curve  k_b' = p_b (k1-k_b)  with p2=p, p3=q (p_b = c_b/tau), and p_b' = p_b (k1-k_b):
hence (k_b - p_b)' = 0 :  k2 = p+d, k3 = q+e with d, e constants.  Exact over Q."""
import flint
from base import Fr, show, saturated_dim, ok, singular
from concurrent.futures import ThreadPoolExecutor
nm = ['n3','n2','n1','a','p','q','d','e','L']          # a=k1, n1=a', n2=a'', n3=a''' ; here L = Lambda
C = flint.fmpq_mpoly_ctx.get(nm, flint.Ordering.degrevlex); n3,n2,n1,a,p,q,d,e,L = C.gens(); Z = 0*a; T = Fr(1,3)
k2, k3 = p+d, q+e
fl = {'a': n1, 'n1': n2, 'n2': n3, 'p': p*(a-k2), 'q': q*(a-k3)}
D = lambda f: sum((f.derivative(nm.index(v))*w for v, w in fl.items()), Z)
def sub(f, **k): return f.compose(*[k.get(n, g)+Z for n, g in zip(nm, C.gens())], ctx=C)
k = [a, k2, k3]; s = [-D(x)-x*x+L*T for x in k]; S = sum(s, Z)
ok("(k_b-p_b)'=0 ", D(k2-p) == D(p)-D(p) and D(k2) == p*(a-k2))
ok("s_b' = (s1-s_b) p_b holds automatically", all(D(s[i]) == (s[0]-s[i])*pp for i, pp in ((1,p),(2,q))))
eq = [D(s[i]) - (-k[i]*S - (k[j]+k[l])*s[i] + k[j]*s[l] + k[l]*s[j]) for i, j, l in ((0,1,2),(1,2,0),(2,0,1))]
A, B = eq[1]-eq[2], eq[1]+eq[2]                         # two equations linear in n1, L
c = lambda f, v: f.derivative(nm.index(v))
for f in (A, B): assert f.degrees()[0] == f.degrees()[1] == 0 and c(c(f,'n1'),'n1') == c(c(f,'n1'),'L') == c(c(f,'L'),'L') == 0
a1, aL, b1, bL = c(A,'n1'), c(A,'L'), c(B,'n1'), c(B,'L'); a0, b0 = A-a1*n1-aL*L, B-b1*n1-bL*L
det = a1*bL-aL*b1; Nn = -(a0*bL-aL*b0); NL = -(a1*b0-b1*a0)
ok("the equations of s2', s3' give n1=k1' and Lambda, where det != 0", det != 0)
dt = det.factor()[1][0][0]; assert len(det.factor()[1]) == 1
def Dr(f): return c(f,'a')*Nn + det*(c(f,'p')*fl['p'] + c(f,'q')*fl['q'])      # det * D(f)
s23 = a*p-a*q+d*k2-e*k3; ok('s23 = -(s2-s3)', s23 == -(s[1]-s[2]))
def up_to(f, U): return any(f == u*z for u in U for z in (1,-1))
big = lambda f, U: [g for g, n in f.factor()[1] if not up_to(g, U)]
E1 = Dr(NL)*det - NL*Dr(det)                            # Lambda' = 0
fac = big(E1, [dt, s23, p+q]); ok(f"Lambda'=0 : det^i (s2-s3)(p+q) Q = 0, Q has {len(fac[0])} terms, degree {fac[0].total_degree()}", len(fac) == 1)
Q = fac[0]
def nxt(f): return max((g for g, n in Dr(f).factor()[1]), key=len) if len(big(Dr(f),[dt,s23,p,q])) == 1 else None
R1 = nxt(Q); R2 = nxt(R1); R3 = nxt(R2); assert R1 and R2 and R3
ok(f'derivatives of Q: {len(R1)}, {len(R2)}, {len(R3)} terms')
ok('no factor p or q was removed from the derivatives (they are used at p=0 and q=0)', all(len(Dr(f).factor()[1]) == 1 for f in (Q, R1, R2)))
base = [p, q, k2-k3, a-k2, a-k3, s23, a, k2, k3]
V5 = ['a','p','q','d','e']
jobs = []
def job(tag, vs, eqs, sat, lim): jobs.append((tag, vs, eqs, sat, lim))
job('p+q=0', V5, [p+q, Dr(p+q)], base+[dt], -1)
# main branch: eliminate a
T1, T2 = Q.resultant(R1, 'a'), Q.resultant(R2, 'a')
small = [d+e, 2*q+d+2*e, 2*p+2*d+e, k2-k3, k2, k3, dt]
M1, M2 = big(T1, small), big(T2, small); ok('resultants in a: product of small factors and one large factor each', len(M1) == len(M2) == 1)
M1, M2 = M1[0], M2[0]
# 2q+d+2e=0 or 2p+2d+e=0: q (or p) constant and nonzero -> k1=k3 (or k1=k2), excluded.
# large factors: for fixed (d,e) their resultant in p is a polynomial in q; it vanishes identically only for special d/e
g = Z
for v in (1, 2, 3, -1, 5):
    r_ = sub(M1, q=v, e=1).resultant(sub(M2, q=v, e=1), 'p'); g = r_ if g == 0 else g.gcd(r_)
for M in (M1, M2):          # the degree in p does not drop, for every d/e
    dg = M.degrees()[4]; lc = {}
    for mon, cf in M.terms():
        if mon[4] == dg: lc.setdefault(mon[5], []).append((mon, cf))
    h = Z
    for t in lc.values():
        u = sub(C.from_dict(dict(t)), p=1, q=1); h = u if h == 0 else h.gcd(u)
    ok(f'leading coefficient in p (degree {dg}) is not the zero polynomial in q for any (d,e)', h.total_degree() == 0)
sp = [x for x, _ in g.factor()[1]]; ok(f'special ratios d/e: roots of {[str(x) for x in sp]}', all(x.total_degree() == 1 for x in sp))
ok('e=0, d=1 is not special', sub(M1, q=1, e=0, d=1).resultant(sub(M2, q=1, e=0, d=1), 'p') != 0)
ratios = [(-1, 1)] + [(-int((3*sub(x, d=0)).leading_coefficient().p) if sub(x, d=0) != 0 else 0, int((3*x.derivative(6)).leading_coefficient().p)) for x in sp] + [(0, 0)]
print('    (d,e) treated one by one:', ratios)
for dv, ev in ratios:
    f = lambda x: sub(x, d=dv, e=ev)
    job(f'd={dv}, e={ev}', ['a','p','q'], [f(x) for x in (Q,R1,R2,R3)], [f(x) for x in base+[dt]], 0 if (dv, ev) != (0, 0) else -1)
# det=0
f2 = Dr(dt)*0 + c(dt,'p')*fl['p'] + c(dt,'q')*fl['q']; f3 = D(f2)
job('det=0', ['n1']+V5, [dt, Nn, NL, f2, f3, D(Nn), D(NL)], base, -1)
# p=0 (k2 constant), q != 0
z = lambda x: sub(x, p=0); b2 = [z(x) for x in base if x != p]
job('p=0', ['a','q','d','e'], [z(Q), z(R1), z(R2)], b2+[z(dt)], 1)
job('p=0, det=0', ['a','q','d','e'], [z(dt), z(Nn), z(NL)], b2, 2)
w = lambda x: sub(x, q=0); b3 = [w(x) for x in base if x != q]
job('q=0', ['a','p','d','e'], [w(Q), w(R1), w(R2)], b3+[w(dt)], 1)
job('q=0, det=0', ['a','p','d','e'], [w(dt), w(Nn), w(NL)], b3, 2)
y = lambda x: sub(x, p=0, q=0)
job('p=q=0', ['n3','n2','n1','a','d','e','L'], [y(x) for x in (eq[0], eq[1], eq[2], D(eq[1]), D(eq[2]))], [y(x) for x in base if x not in (p, q)], 3)
with ThreadPoolExecutor(4) as ex:
    for (tag, *_, lim), (dm, I) in zip(jobs, ex.map(lambda j: saturated_dim(*j[1:4], timeout=55), jobs)):
        ok(f'{tag}: dimension {dm} (<= {lim})', dm <= lim)
        if dm >= 0: print('      ' + I.strip().replace('\n', '\n      '))
