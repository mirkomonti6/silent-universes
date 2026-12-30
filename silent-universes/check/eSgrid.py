"""e_S >= 25, exact: the rank over Q(H,r) of the matrix M (120x46) is <= 31. All 32x32 minors vanish on a grid larger
than their degrees in H and in r (at most the sum of the degrees of the rows), so they vanish identically."""
import pickle, flint, sys, time
from flint import fmpz_mat
cols,rows=pickle.load(open('eSmat.pkl','rb'))
C2=flint.fmpz_mpoly_ctx.get(['H','r'],'degrevlex')
Q2=flint.fmpq_mpoly_ctx.get(['H','r'],'degrevlex')
R=[]
for rw in rows:
    d={}
    for c,s in rw.items():
        f=eval(s.replace('^','**'),{'H':Q2.gens()[0],'r':Q2.gens()[1]})
        if not hasattr(f,'to_dict'): f=Q2.constant(f)
        dd=f.to_dict(); assert all(v.q==1 for v in dd.values())
        d[c]=C2.from_dict({e:int(v.p) for e,v in dd.items()})
    R.append(d)
nr,nc=len(R),len(cols)
# degrees of each row
dH=[max([f.degrees()[0] for f in r.values()],default=0) for r in R]
dr=[max([f.degrees()[1] for f in r.values()],default=0) for r in R]
k=32
BH=sum(sorted(dH,reverse=True)[:k]); Br=sum(sorted(dr,reverse=True)[:k])
print('rows',nr,'columns',nc,'degree bound of the minors: in H',BH,'in r',Br,flush=True)
NH=int(sys.argv[1]) if len(sys.argv)>1 else BH+1; Nr=int(sys.argv[2]) if len(sys.argv)>2 else Br+1
mx=0; T0=time.time(); cnt=0
for H0 in range(NH):
    # partial substitution
    Rh=[]
    for r in R:
        d={}
        for c,f in r.items():
            u={}
            for (eH,er),cf in f.to_dict().items(): u[er]=u.get(er,0)+int(cf)*H0**eH
            d[c]=sorted(u.items())
        Rh.append(d)
    for r0 in range(Nr):
        M=fmpz_mat(nr,nc)
        for i,r in enumerate(Rh):
            for c,u in r.items():
                M[i,c]=sum(cf*r0**e for e,cf in u)
        rk=M.rank(); cnt+=1
        if rk>mx: mx=rk
        if rk>31: print('FAILED: rank > 31 at',H0,r0,rk,flush=True); sys.exit(1)
    if H0%16==0: print('H0',H0,'points',cnt,'largest rank so far',mx,'seconds',round(time.time()-T0),flush=True)
print('DONE: grid',NH,'x',Nr,'largest rank',mx,'<= 31 at all points',flush=True)
