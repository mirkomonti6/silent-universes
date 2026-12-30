"""Evolution equations, tower and determinants for Lambda = 0. Only python-flint. See paper.tex.
Variables: k1=H+2b, k2=H-b+q, k3=H-b-q; s1=m+2c, s2=m-c+v, s3=m-c-v; mu=6m. Weights: H,b,q 1; c,v,m 2."""
import itertools, math, sys, time
import flint
from flint import fmpq, fmpq_mat, fmpz_mat, nmod_mat
C = flint.fmpq_mpoly_ctx.get(['H','b','q','c','v','m'], 'degrevlex')
H,b,q,c,v,m = X = C.gens(); W = (1,1,1,2,2,2); zero = 0*H
k = [H+2*b, H-b+q, H-b-q]; s = [m+2*c, m-c+v, m-c-v]
# evolution, from the 1+3 equations: k'=-k^2-s ; E'=-theta E+3 sigma E - tr(sigma E) - mu sigma/2 ; mu'=-theta mu ; s=E+mu/6
th = sum(k, zero); mu = 2*sum(s, zero); E = [x-mu*fmpq(1,6) for x in s]; sg = [x-th*fmpq(1,3) for x in k]
tr = sum((x*y for x,y in zip(sg,E)), zero)
kd = [-x*x-y for x,y in zip(k,s)]
sd = [-th*E[i]+3*sg[i]*E[i]-tr-mu*sg[i]*fmpq(1,2)-th*mu*fmpq(1,6) for i in range(3)]
f3, f6 = fmpq(1,3), fmpq(1,6)
dX = [f3*sum(kd,zero), f6*(2*kd[0]-kd[1]-kd[2]), fmpq(1,2)*(kd[1]-kd[2]), f6*(2*sd[0]-sd[1]-sd[2]), fmpq(1,2)*(sd[1]-sd[2]), f3*sum(sd,zero)]
def D(f): return sum((f.derivative(i)*dX[i] for i in range(6)), zero)
# e_1 of a function of (k,s): vector of the coefficients of V=(X,Y,c2,c3)
one = H**0
e1k = [[one,zero,zero,zero],[zero,zero,k[0]-k[1],zero],[zero,zero,zero,k[0]-k[2]]]
e1s = [[zero,one,zero,zero],[zero,zero,s[0]-s[1],zero],[zero,zero,zero,s[0]-s[2]]]
# derivatives with respect to (k_i,s_i) through the variables: d/dk_i, d/ds_i
def dk(f,i): a=[f3*f.derivative(0)]*3; B=[f3,-f6,-f6]; Q=[0,fmpq(1,2),-fmpq(1,2)]; return f3*f.derivative(0)+B[i]*f.derivative(1)+Q[i]*f.derivative(2)
def ds(f,i): B=[f3,-f6,-f6]; Q=[0,fmpq(1,2),-fmpq(1,2)]; return f3*f.derivative(5)+B[i]*f.derivative(3)+Q[i]*f.derivative(4)
def E1(f): return [sum((dk(f,i)*e1k[i][j]+ds(f,i)*e1s[i][j] for i in range(3)), zero) for j in range(4)]
# V' as a matrix acting on rows: (e_1 f)' = e_1(f') - k1 e_1 f ;  c_b' = -k_b c_b
A = [[x-(k[0] if j==0 else zero) for j,x in enumerate(E1(kd[0]))], [x-(k[0] if j==1 else zero) for j,x in enumerate(E1(sd[0]))],
     [zero,zero,-k[1],zero],[zero,zero,zero,-k[2]]]
def nabla(r): return [D(r[j])+sum((r[i]*A[i][j] for i in range(4)), zero) for j in range(4)]
def cons(bb):   # [(s1-sb)cb]' - (e_1(sb') - k1 (s1-sb) cb)
    r=[zero]*4; r[1+bb]=s[0]-s[bb]; L=nabla(r); R=E1(sd[bb]); return [L[j]-R[j]+k[0]*r[j] for j in range(4)]
r2, r3 = cons(1), cons(2)
assert all(x+y==0 for x,y in zip(r2,r3)); print('1. a single condition r0, the same for b=2 and b=3: ok')
kc = [zero]*4; kc[2]=k[0]-k[1]; assert all(x==y-k[0]*z for x,y,z in zip(nabla(kc),E1(kd[1]),kc)); print('   the Codazzi equation of K is preserved: ok')
T=[r2]
for _ in range(7): T.append(nabla(T[-1]))
def det(M):
    if len(M)==1: return M[0][0]
    return sum(((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j]), zero)
wt=lambda f: sum(a*w for a,w in zip(next(iter(f.to_dict())),W))
par=lambda e:(e[2]+e[4])%2
PMAX=int(sys.argv[1]) if len(sys.argv)>1 else 19
G=[det([T[i] for i in I]) for I in itertools.combinations(range(8),4) if sum(I)+9<=PMAX]
print('2. determinants:',len(G),'weights',sorted(wt(g) for g in G))
def monos(d,p,nv=6):
    o=[]
    for n2 in range(d//2+1):
        n1=d-2*n2
        for a in range(n1+1 if nv==6 else 1):
            for bb in range(n1-a+1):
                for x in range(n2+1):
                    for y in range(n2-x+1):
                        e=(a,bb,n1-a-bb,x,y,n2-x-y)
                        if par(e)==p:o.append(e)
    return o
def closure(G,dmax):
    o=[]
    for g in G:
        while wt(g)<=dmax:
            o.append(g); g=D(g)
    return o
def primitive(f):
    d=f.to_dict(); L=math.lcm(*[int(x.q) for x in d.values()]); g=math.gcd(*[int(x.p)*(L//int(x.q)) for x in d.values()]); return f*fmpq(L,g)
