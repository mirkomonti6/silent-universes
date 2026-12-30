# OWN derivation (does not import base.py). coordinates (H,b,q,B,G,m,L), k and s eigenvalues; tower of 4-rows; det4
import flint, sympy as sp, itertools, pickle, sys
S_=sp.symbols('H b q B G m L'); H,b,q,B,G,m,L=S_
k=[H+2*b,H-b+q,H-b-q]; sg=[x-H for x in k]; tr=sum(x**2 for x in sg)
s=[m+B*x+G*(x**2-tr/3) for x in sg]; Sg=sum(s)
kp=[-x**2-y+L for x,y in zip(k,s)]
o=[(0,1,2),(1,2,0),(2,0,1)]
spr=[-k[a]*Sg-(k[c]+k[d])*s[a]+k[c]*s[d]+k[d]*s[c] for a,c,d in o]
Hp=sp.expand(sum(kp)/3); bp=sp.expand((kp[0]-Hp)/2); qp=sp.expand((kp[1]-kp[2])/2); mp=sp.expand(sum(spr)/3)
x,y=sp.symbols('x y')
def rate(f): return sum(sp.diff(f,v)*w for v,w in zip(S_,(Hp,bp,qp,x,y,mp,0)))
sol=sp.solve([sp.expand(rate(s[0])-spr[0]),sp.expand(rate(s[1]-s[2])-(spr[1]-spr[2]))],[x,y],dict=True)[0]
Bp,Gp=sp.expand(sp.cancel(sol[x])),sp.expand(sp.cancel(sol[y]))
assert sp.simplify(rate(s[1]).subs({x:Bp,y:Gp})-spr[1])==0
print('Hp',Hp,'\nbp',bp,'\nqp',qp,'\nBp',Bp,'\nGp',Gp,'\nmp',mp)
C=flint.fmpq_mpoly_ctx.get([str(z) for z in S_],flint.Ordering.degrevlex); g=C.gens(); Z=0*g[0]
def cv(e):
    P=sp.Poly(sp.expand(e),*S_); return C.from_dict({mo:flint.fmpq(int(c.p),int(c.q)) for mo,c in P.terms()}) if P!=0 else Z
F=[cv(e) for e in (Hp,bp,qp,Bp,Gp,mp,sp.Integer(0))]
D=lambda f: sum((f.derivative(i)*F[i] for i in range(7)),Z)
# V=(X,Y,c2,c3); derive V' with e1 acting as a derivation on k',s' : (e1 f)'=e1(f')-k1 e1 f
kk=sp.symbols('k1:4'); ss=sp.symbols('s1:4'); X,Y,c2,c3=sp.symbols('X Y c2 c3'); V=(X,Y,c2,c3)
e1={kk[0]:X,ss[0]:Y,kk[1]:(kk[0]-kk[1])*c2,kk[2]:(kk[0]-kk[2])*c3,ss[1]:(ss[0]-ss[1])*c2,ss[2]:(ss[0]-ss[2])*c3}
SS=sum(ss); LL=sp.Symbol('L')
kd=[-a**2-c+LL for a,c in zip(kk,ss)]; sd=[-kk[a]*SS-(kk[c]+kk[d])*ss[a]+kk[c]*ss[d]+kk[d]*ss[c] for a,c,d in o]
E1=lambda f: sum(sp.diff(f,v)*w for v,w in e1.items())
Vd={X:E1(kd[0])-kk[0]*X, Y:E1(sd[0])-kk[0]*Y, c2:-kk[1]*c2, c3:-kk[2]*c3}
tot={**dict(zip(kk,kd)),**dict(zip(ss,sd)),**Vd}
DD=lambda f: sum(sp.diff(f,v)*w for v,w in tot.items())
r=[]
for i,ci in ((1,c2),(2,c3)):
    assert sp.expand(DD((kk[0]-kk[i])*ci)-(E1(kd[i])-kk[0]*e1[kk[i]]))==0
    r.append(sp.expand(DD((ss[0]-ss[i])*ci)-(E1(sd[i])-kk[0]*e1[ss[i]])))
psi=(kk[0]-kk[2])*(ss[0]-ss[1])+(kk[0]-kk[1])*(ss[0]-ss[2])
paper=(ss[1]-ss[2])*X+(kk[1]-kk[2])*Y+psi*(c2-c3)
print('r0 agrees with paper up to sign:',[any(sp.expand(z-e*paper)==0 for e in (1,-1)) for z in r], 'L in r0:',any(z.has(LL) for z in r))
sb=dict(zip(kk,k)); sb.update(dict(zip(ss,s)))
A=[[cv(sp.expand(sp.diff(sp.expand(Vd[V[i]]),V[j])).subs(sb,simultaneous=True)) for j in range(4)] for i in range(4)]
R=[[cv(sp.diff(paper,v).subs(sb,simultaneous=True)) for v in V]]
for n in range(6):
    u=R[-1]; R.append([D(u[j])+sum((u[i]*A[i][j] for i in range(4)),Z) for j in range(4)])
gH,gb_,gq,gB,gG,gm,gL=g
# column reduce using r0: r0=(2q gb, 2q, psi,-psi) => divide by 2q
r0=R[0]; print('r0 divisible by q:',[divmod(z,gq)[1]==0 for z in r0])
def det(M):
    if len(M)==1: return M[0][0]
    return sum(((-1)**j*M[0][j]*det([w[:j]+w[j+1:] for w in M[1:]]) for j in range(len(M)) if M[0][j]!=0),Z)
def red3(n): # eliminate Y exactly: row - Y-coefficient * r0/(2q)*...
    # basis X,c=(c2+c3)/2, e=(c2-c3)/(2q)
    y=R[n][1]; h=[divmod(z,2*gq)[0] if divmod(z,2*gq)[1]==0 else None for z in r0]
    assert h[1]==1 or h[1]==Z+1
    row=[R[n][j]-y*h_ if h_ is not None else None for j,h_ in enumerate(h)]
    return row
hdiv=[divmod(z,gq) for z in r0]
P=9*gb_**2-gq**2
def strip(f,U):
    for u in U:
        while f!=0:
            a,c=divmod(f,u)
            if c!=0: break
            f=a
    if f==0: return f
    from math import gcd
    d=1
    for c in f.coeffs(): d=d*int(c.q)//gcd(d,int(c.q))
    f=f*d; e=0
    for c in f.coeffs(): e=gcd(e,int(c.p))
    return f*flint.fmpq(1,e)
def gen(i,j,l): return strip(det([R[0],R[i],R[j],R[l]]),[gq,3*gb_-gq,3*gb_+gq])
f0=gen(1,2,3); gens=[f0]
for _ in range(5): gens.append(strip(D(gens[-1]),[]))
print('F0 terms',len(f0),'only even q:',all(mo[2]%2==0 for mo in f0.monoms()))
for t in [(1,2,4),(1,2,5),(1,3,4),(2,3,4),(1,3,5),(1,2,6),(2,3,5),(1,4,5),(1,3,6)]:
    gens.append(gen(*t)); print(t,len(gens[-1]),flush=True)
out=[]
for f in gens:
    assert all(mo[2]%2==0 for mo in f.monoms()) or print('odd q')
    out.append({(mo[0],mo[1],mo[2]//2)+tuple(mo[3:]):int(c.p) for mo,c in f.terms()})
pickle.dump(out,open('own_gens.pkl','wb'))
