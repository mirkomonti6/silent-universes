"""Matrix M (rows: x^a g_i truncated at order < 6 in B,G,m; columns: monomials of order 3..5), entries in Q[H,r] (b=1)."""
import flint, itertools, pickle
from flint import fmpq
import os; os.chdir(os.path.dirname(os.path.abspath(__file__))); src=open('n10.py').read().split("def ch(f)")[0]; exec(src)
idx=((0,1,2,4),(0,1,2,5),(0,1,3,4),(0,2,3,4),(0,1,3,5),(0,1,4,5),(0,2,3,5))
gens=F[:5]+[MM[I] for I in idx]
C2=flint.fmpq_mpoly_ctx.get(['H','r'],'degrevlex'); H2,r2=C2.gens()
def taylor(g):
    # dictionary (eB,eG,em) -> polynomial in H,r with b=1
    out={}
    for e,c in g.to_dict().items():
        eH,eb,er,eB,eG,em=e
        k=(eB,eG,em)
        if sum(k)>=6: continue
        out.setdefault(k,{}); key=(eH,er); out[k][key]=out[k].get(key,0)+c
    return {k:C2.from_dict(v) for k,v in out.items()}
T=[taylor(g) for g in gens]
cols=[k for d in (3,4,5) for k in itertools.product(range(6),repeat=3) if sum(k)==d]
cols=sorted(cols,key=lambda k:(sum(k),k)); ci={k:i for i,k in enumerate(cols)}
mul=[k for d in (0,1,2) for k in itertools.product(range(3),repeat=3) if sum(k)==d]
rows=[]
for t in T:
    for a in mul:
        row={}
        for k,v in t.items():
            s=tuple(x+y for x,y in zip(k,a))
            if sum(s)<6 and v!=0: row[ci[s]]=v
        rows.append(row)
print('rows',len(rows),'columns',len(cols),'largest degree',max(v.total_degree() for r in rows for v in r.values()))
pickle.dump((cols,[{c:str(v) for c,v in r.items()} for r in rows]),open('eSmat.pkl','wb'))
