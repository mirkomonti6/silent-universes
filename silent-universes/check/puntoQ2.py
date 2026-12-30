"""The point b = q = c = 0 of the slice, hence H = m = 0, v = 1: values of the 12 polynamesals there."""
import os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
src=open('n10.py').read().split("def ch(f)")[0]; exec(src)
fo=[det(T[:4])]
for _ in range(4): fo.append(D(fo[-1]))
idx=((0,1,2,4),(0,1,2,5),(0,1,3,4),(0,2,3,4),(0,1,3,5),(0,1,4,5),(0,2,3,5))
old=fo+[det([T[i] for i in I]) for I in idx]
names=['f0','Df0','D2f0','D3f0','D4f0']+['minor'+str(I) for I in idx]
Z=flint.fmpq_mpoly_ctx.get(['H','b','x','y','z','m'],'degrevlex'); H_,b_,x,y,z,m_=Z.gens(); o=x**0; n0=0*x
for nm,g in zip(names,old):
    print(nm, g.compose(n0,n0,n0,n0,o,n0,ctx=Z))
