"""Case dim Z <= 1, exact over Q: finds the certificate that m*v^2*(9c^2-v^2)^3 is in the ideal of GB.pkl (weight 18)."""
import pickle,flint,math,time,sys
from flint import fmpq,fmpz_mat,fmpq_mat,nmod_mat
C=flint.fmpq_mpoly_ctx.get(['H','b','q','c','v','m'],'degrevlex'); H,b,q,c,v,m=C.gens()
G=[eval(s.replace('**','**')) for s in pickle.load(open('GB.pkl','rb'))]
W=(1,1,1,2,2,2); wt=lambda f: sum(a*w for a,w in zip(next(iter(f.to_dict())),W)); par=lambda e:(e[2]+e[4])%2
def monos(d,p):
    o=[]
    for n2 in range(d//2+1):
        n1=d-2*n2
        for a in range(n1+1):
            for bb in range(n1-a+1):
                for x in range(n2+1):
                    for y in range(n2-x+1):
                        e=(a,bb,n1-a-bb,x,y,n2-x-y)
                        if par(e)==p:o.append(e)
    return o
T=m*v**2*(9*c**2-v**2)**3; d=wt(T); p=par(next(iter(T.to_dict()))); L=monos(d,p); ix={e:i for i,e in enumerate(L)}
P=1073741789; rows=[];lab=[]
for gi,g in enumerate(G):
    ps={par(e) for e in g.to_dict()}; assert len(ps)==1
    w=wt(g)
    if w>d: continue
    pg=ps.pop(); D=g.to_dict()
    for e in monos(d-w,(p+pg)%2): rows.append({ix[tuple(a+x for a,x in zip(e,y))]:int(z.p) for y,z in D.items()}); lab.append((gi,e))
print('monomials',len(L),'rows',len(rows),[wt(g) for g in G],flush=True)
tt=[0]*len(L)
for y,z in T.to_dict().items(): tt[ix[y]]=int(z.p)
M=nmod_mat(len(L),len(rows)+1,P)
for j,r in enumerate(rows):
    for i,z in r.items(): M[i,j]=z%P
for i,z in enumerate(tt): M[i,len(rows)]=z%P
R,rk=M.rref(); piv=[]
for i in range(rk):
    j=piv[-1]+1 if piv else 0
    while int(R[i,j])==0:j+=1
    piv.append(j)
print('rank',rk,'belongs mod p:',piv[-1]!=len(rows),flush=True)
if piv[-1]==len(rows): sys.exit()
sup=[piv[i] for i in range(rk) if int(R[i,len(rows)])]; print('support',len(sup),flush=True)
# independent rows on the support
S=nmod_mat(len(sup),len(L),P)
for a,j in enumerate(sup):
    for i,z in rows[j].items(): S[a,i]=z%P
R2,r2=S.rref(); rw=[]
for i in range(r2):
    j=rw[-1]+1 if rw else 0
    while int(R2[i,j])==0:j+=1
    rw.append(j)
n=len(sup); assert r2==n
t0=time.time(); X=fmpz_mat(n,n,[rows[j].get(i,0) for i in rw for j in sup]).solve(fmpz_mat(n,1,[tt[i] for i in rw])); print('solved, seconds',time.time()-t0,flush=True)
cert={}
for a,j in enumerate(sup): cert.setdefault(lab[j][0],{})[lab[j][1]]=X[a,0]
tot=sum((C.from_dict(u)*G[gi] for gi,u in cert.items()),0*H)
print('EXACT IDENTITY OVER Q:',tot==T,'bits',max(int(x.p).bit_length() for u in cert.values() for x in u.values()),max(int(x.q).bit_length() for u in cert.values() for x in u.values()))
pickle.dump({gi:{e:(int(x.p),int(x.q)) for e,x in u.items()} for gi,u in cert.items()},open('certB.pkl','wb'))
