"""Case dim Z <= 1: checks the certificate, without searching for it.
1. builds the three 2x2 minors from the evolution equations and the spatial relations of the paper (Step 5);
2. checks that the polynomials of GB.pkl used by the certificate are those minors and their derivatives along the flow;
3. multiplies out sum c_i G_i and compares it with m v^2 (9c^2 - v^2)^3, exactly over Q."""
import math, os, pickle, sys
import flint
from flint import fmpq
os.chdir(os.path.dirname(os.path.abspath(__file__)))
C = flint.fmpq_mpoly_ctx.get(['H','b','q','c','v','m'], 'degrevlex'); H,b,q,c,v,m = C.gens(); Z = 0*H
k = [H+2*b, H-b+q, H-b-q]; s = [m+2*c, m-c+v, m-c-v]; S = s[0]+s[1]+s[2]
kd = [-k[a]**2-s[a] for a in range(3)]
sd = [-k[a]*S-(k[d]+k[e])*s[a]+k[d]*s[e]+k[e]*s[d] for a,d,e in ((0,1,2),(1,2,0),(2,0,1))]
t = fmpq(1,3); x = fmpq(1,6); h = fmpq(1,2)
flow = [t*(kd[0]+kd[1]+kd[2]), x*(2*kd[0]-kd[1]-kd[2]), h*(kd[1]-kd[2]), x*(2*sd[0]-sd[1]-sd[2]), h*(sd[1]-sd[2]), t*(sd[0]+sd[1]+sd[2])]
D = lambda f: sum((f.derivative(i)*flow[i] for i in range(6)), Z)
def prim(f):
    co = [fmpq(y) for y in f.coeffs()]; L = math.lcm(*[int(y.q) for y in co]); g = math.gcd(*[int(y.p)*(L//int(y.q)) for y in co])
    f = f*fmpq(L,g); return f if fmpq(f.coeffs()[0]) > 0 else -f
def strip(f):
    for u in (3*c+v, 3*c-v, v, q, m):
        while True:
            a, r = divmod(f, u)
            if r != 0: break
            f = a
    return prim(f)
bad = 0
def ok(name, cond):
    global bad; bad += not cond; print('ok    ' if cond else 'FAILED', name, flush=True)
# e_1(k,s) = tau (k',s') + sigma (k,2s): each relation is a row (coefficient of tau, coefficient of sigma)
psi = (k[0]-k[2])*(s[0]-s[1])+(k[0]-k[1])*(s[0]-s[2])
def rows(ek, es):
    r = [(k[0]-k[d])*es[d]-(s[0]-s[d])*ek[d] for d in (1,2)]
    return r+[((s[1]-s[2])*ek[0]+(k[1]-k[2])*es[0])*(s[0]-s[1])*(s[0]-s[2])+psi*(es[1]*(s[0]-s[2])-es[2]*(s[0]-s[1]))]
A, B = rows(kd, sd), rows(k, [2*y for y in s])
M = [strip(A[i]*B[j]-A[j]*B[i]) for i, j in ((0,1),(0,2),(1,2))]
# GB.pkl uses the first minor, and sum and difference of the other two (even and odd under q,v -> -q,-v)
def comb():
    for sg in (1,-1):
        yield [M[0], prim(M[1]+sg*M[2]), prim(M[1]-sg*M[2])]
G = [eval(y, {'H':H,'b':b,'q':q,'c':c,'v':v,'m':m}) for y in pickle.load(open('GB.pkl','rb'))]
cert = {i: C.from_dict({e: fmpq(int(n),int(d)) for e,(n,d) in u.items()}) for i,u in pickle.load(open('certB.pkl','rb')).items()}
ok('the three minors are generators 0, 5, 10 of GB.pkl', any(all(prim(G[5*i]) == w[i] for i in range(3)) for w in comb()))
ok('generators 1-4, 6-9, 11-14 are their successive derivatives', all(prim(D(G[i])) == prim(G[i+1]) for i in range(14) if i % 5 != 4))
ok(f'the certificate uses only generators 0-14 (it uses {sorted(cert)})', max(cert) < 15)
ok('sum c_i G_i = m v^2 (9c^2 - v^2)^3 exactly over Q', sum((u*G[i] for i,u in cert.items()), Z) == m*v**2*(9*c**2-v**2)**3)
sys.exit(bad > 0)
