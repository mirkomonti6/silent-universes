"""Step 5 of the paper. If G is constant along the states (or H=0) the set of states with L=1 has dimension <= 1.
Every set is a cone (scaling), so we show: cone dimension <= 2 for each fixed value of G. Exact over Q."""
from base import *
def coeffs_in_G(f):
    o = {}
    for mon, c in f.terms():
        key = tuple(e for i, e in enumerate(mon) if i != 4)
        o[key] = o.get(key, Z) + C.from_dict({(0,0,0,0,mon[4],0,0): c})
    return list(o.values())
def common_factor(f):
    g = Z
    for c in coeffs_in_G(f): g = c if g == 0 else g.gcd(c)
    return g
# G'=0  <=>  G H = -(3G+4) B.  With B = G y : H = -(3G+4) y (G != 0; y is stored in the slot of B).
y = B; par = dict(B=G*y, H=-(3*G+4)*y)
sB, sH = (subs(FLOW[i], **par) for i in (3, 0))
fl = [subs(f, **par) for f in FLOW]
def Dy(f):   # G * time derivative, y' = B'/G
    return G*(f.derivative(1)*fl[1] + f.derivative(2)*fl[2] + f.derivative(5)*fl[5]) + f.derivative(3)*sB
r1 = divmod((3*G+4)*sB + G*sH, ONE)[0]
cL = r1.derivative(6); ok('first relation linear in L, coefficient 3G^2', prim(cL) == G*G or prim(cL) == G); r0 = r1 - cL*L
def elL(f):
    q_ = f.derivative(6); assert q_.derivative(6) == 0
    return cL*(f - q_*L) - q_*r0
r2 = strip(elL(Dy(r1)), [G]); q_, rem = divmod(r2, G+1); ok('second relation divisible by G+1', rem == 0)
a1 = q_.derivative(5); a0 = q_ - a1*m; print('    coefficient of m:', a1.factor())
ok('... then linear in m, coefficient = const*(3G+4)^i*y', a1.derivative(5) == 0 and strip(a1, [G, y, 3*G+4]).total_degree() == 0)
def elm(f):
    dg = f.degrees()[5]; o = Z
    for mon, c in f.terms():
        e = mon[5]; mm = list(mon); mm[5] = 0; o += C.from_dict({tuple(mm): c})*(-a0)**e*a1**(dg-e)
    return o
r3 = strip(elm(elL(Dy(q_))), [G, y, 3*G+4])
ok(f'third relation: {len(r3)} terms in (y,b,r), not identically zero for any value of G', r3 != 0 and common_factor(r3).total_degree() == 0)
# so for G not in {0,-1,-4/3}, y != 0: L, m are functions of (y,b,r) and r3=0 -> cone dimension <= 2
vs = ['H','b','r','B','m','L']
def cone(tag, eqs, sat, lim=2):
    d, _ = saturated_dim(vs, eqs, sat); ok(f'{tag}: cone dimension {d} <= {lim}', d <= lim)
def at(f, **k): return subs(f, **k)
GEN = generators()
# G=-1 : B=H by G'=0
rel = at(at(FLOW[0]-FLOW[3], G=-1), B=H); cl = rel.derivative(6)
ok('G=-1: B=H, and H\'=B\' gives L', cl.total_degree() == 0 and cl != 0)
Lval = L - divmod(rel, cl)[0]
F0m, F1m = (at(at(at(f, G=-1), B=H), L=Lval) for f in GEN[:2])
ok('G=-1: F0, F1 have no common factor in (H,b,r,m): cone dimension <= 2', F0m != 0 and F1m != 0 and F0m.gcd(F1m).total_degree() == 0)
# G=-4/3 : G'=0 gives H=0
g43 = lambda f: at(at(f, G=Fr(-4,3)), H=0)
cone('G=-4/3', [g43(FLOW[0]), g43(D(FLOW[0])), g43(D(D(FLOW[0]))), H], [r, m])
# y=0, G != 0 : B=H=0, then H'=B'=0
f1, f2 = at(FLOW[0], B=0, H=0), at(FLOW[3], B=0, H=0)
ok('B=H=0: H\'=0 gives L, B\'=0 gives m: cone dimension <= 2', f1.derivative(6) == 1 and f2.derivative(5) == -3 and f2.derivative(6) == 0)
# G=0: G'=4B=0, B'=-3m=0
ok('G=0: forces B=0 and m=0 (excluded)', at(FLOW[4], G=0) == 4*B and at(FLOW[3], G=0, B=0) == -3*m)
# H identically 0 (any G): m constant
h = lambda f: at(f, H=0)
eqs = [h(FLOW[0]), h(D(FLOW[0])), h(D(D(FLOW[0]))), h(D(D(D(FLOW[0])))), h(GEN[0]), h(GEN[1])]
d, _ = saturated_dim(['b','r','B','G','m','L'], [at(x, L=1) for x in eqs]+[L-1], [r, P, m, h(gb), h(k2k3), b, h(tI)])
ok(f'H=0: dimension {d} <= 1 at L=1', d <= 1)
