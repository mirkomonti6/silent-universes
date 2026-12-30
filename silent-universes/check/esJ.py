src=open('n10.py').read().split("def ch(f)")[0]; exec(src)
idx=((0,1,2,4),(0,1,2,5),(0,1,3,4),(0,2,3,4),(0,1,3,5),(0,1,4,5),(0,2,3,5))
new=F[:5]+[MM[I] for I in idx]
print(CR.names() if hasattr(CR,'names') else CR)
open('JA_new_check.txt','w').write(',\n'.join(str(prim(g)) for g in new))
print([g.total_degree() for g in new])
