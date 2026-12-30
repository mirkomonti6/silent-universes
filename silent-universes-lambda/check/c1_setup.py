"""Steps 1 and 3 of the paper. The coordinates, the flow, the tower, and the generators."""
from base import *
from base import N as NAMES
c2 = flint.fmpq_mpoly_ctx.get(['H','b','q','B','G','m','L'], flint.Ordering.degrevlex)
g = list(c2.gens()); H_, b_, q_, B_, G_, m_, L_ = g; z = 0*H_
up = lambda f: f.compose(H_, b_, q_*q_, B_, G_, m_, L_, ctx=c2)
fl = [up(f) for f in FLOW]; fl[2], rem = divmod(fl[2], 2*q_); ok("r'=2qq'", rem == 0)
Dq = lambda f: sum((f.derivative(i)*fl[i] for i in range(7)), z)
sg = [2*b_, -b_+q_, -b_-q_]; k = [H_+x for x in sg]; tr = sum(x*x for x in sg)
s = [B_*x + G_*(x*x - tr*third) + m_ for x in sg]; S = s[0]+s[1]+s[2]
for a, b1, c1 in ((0,1,2),(1,2,0),(2,0,1)):
    ok(f"k{a+1}' = -k^2-s+L", Dq(k[a]) == -k[a]**2 - s[a] + L_)
    ok(f"s{a+1}' = -k S-(kb+kc)s+kb sc+kc sb", Dq(s[a]) == -k[a]*S-(k[b1]+k[c1])*s[a]+k[b1]*s[c1]+k[c1]*s[b1])
ok('(s2-s3)=(k2-k3) gb', s[1]-s[2] == (k[1]-k[2])*up(gb))
ok('(s1-s2)(s1-s3)=P tI', (s[0]-s[1])*(s[0]-s[2]) == up(P*tI) and (k[0]-k[1])*(k[0]-k[2]) == up(P))
ok('psi=(s1-s2)(k1-k3)+(s1-s3)(k1-k2)', (s[0]-s[1])*(k[0]-k[2])+(s[0]-s[2])*(k[0]-k[1]) == up(psi))
for a, b1, c1 in ((0,1,2),(1,2,0),(2,0,1)):
    kap = s[b1]+s[c1]+L_-k[b1]*k[c1]
    ok(f"kappa{a+1}' = -(kb+kc) kappa", Dq(kap) == -(k[b1]+k[c1])*kap)
GEN = generators()
ok(f'{len(GEN)} generators; F0 has {len(GEN[0])} terms', len(GEN) == 22 or len(GEN) == 21)
for f in GEN:
    w = {sum(W[n]*e for n, e in zip(NAMES, mon)) for mon in f.monoms()}; assert len(w) == 1
ok('all generators are weighted homogeneous')
# the linear system for V: unknowns (X,Y,c2,c3)=(e1 k1, e1 s1, c_12, c_13); Codazzi: e1 k_b=(k1-k_b)c_b, e1 s_b=(s1-s_b)c_b
def vec(*A): return [sum((x*v[i] for x, v in A), z) for i in range(4)]
u = [[z+(1 if i == j else 0) for i in range(4)] for j in range(4)]; X, Y_, C2, C3 = u
ek = [X, vec((k[0]-k[1], C2)), vec((k[0]-k[2], C3))]; es = [Y_, vec((s[0]-s[1], C2)), vec((s[0]-s[2], C3))]
eS = vec(*[(z+1, v) for v in es])
def e1kd(i): return vec((-2*k[i], ek[i]), (z-1, es[i]))                                   # e1(k_i')
def e1sd(a, b1, c1): return vec((-S, ek[a]), (-k[a], eS), (-s[a], ek[b1]), (-s[a], ek[c1]), (-(k[b1]+k[c1]), es[a]), (s[c1], ek[b1]), (k[b1], es[c1]), (s[b1], ek[c1]), (k[c1], es[b1]))
dt = {0: vec((z+1, e1kd(0)), (-k[0], X)), 1: vec((z+1, e1sd(0,1,2)), (-k[0], Y_)), 2: vec((-k[1], C2)), 3: vec((-k[2], C3))}   # (e1 f)' = e1(f') - k1 e1 f
ok("X' = -3k1 X - Y", dt[0] == vec((-3*k[0], X), (z-1, Y_)))
ps = up(psi)
ok("Y' = -S X - (2k1+k2+k3) Y - psi (c2+c3)", dt[1] == vec((-S, X), (-(2*k[0]+k[1]+k[2]), Y_), (-ps, C2), (-ps, C3)))
r0 = vec((s[1]-s[2], X), (k[1]-k[2], Y_), (ps, C2), (-ps, C3))
for b1, c1, Cb, sgn in ((1, 2, C2, 1), (2, 1, C3, -1)):
    lhs = vec((z+1, e1kd(b1)), (-k[0], ek[b1])); rhs = vec((Dq(k[0]-k[b1]), Cb), ((k[0]-k[b1])*-k[b1], Cb))
    ok(f"(e1 k{b1+1})' : consistent with Codazzi, no new condition", lhs == rhs)
    lhs = vec((z+1, e1sd(b1, 0, c1)), (-k[0], es[b1])); rhs = vec((Dq(s[0]-s[b1]), Cb), ((s[0]-s[b1])*-k[b1], Cb))
    df = vec((z+1, lhs), (z-1, rhs))
    print('    ', [str(df[i].factor()) if df[i] != 0 else 0 for i in range(2)]) if False else None
    ok(f"(e1 s{b1+1})' : exactly the condition r0 = (s2-s3)X+(k2-k3)Y+psi(c2-c3) = 0", df == r0 or df == vec((z-1, r0)))
