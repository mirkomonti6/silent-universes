"""The slice H=3b, q^2-2b^2+m=0: writes the 18 charts for Singular (char 0). Blow-ups are done in the full space, before slicing."""
import sys, os
os.chdir(os.path.dirname(os.path.abspath(__file__))); os.makedirs('charts',exist_ok=True)
src=open('n10.py').read().split("def ch(f)")[0]; exec(src)
p0=int(sys.argv[1]) if len(sys.argv)>1 else 0
fo=[det(T[:4])]
for _ in range(4): fo.append(D(fo[-1]))
idx=((0,1,2,4),(0,1,2,5),(0,1,3,4),(0,2,3,4),(0,1,3,5),(0,1,4,5),(0,2,3,5))
old=fo+[det([T[i] for i in I]) for I in idx]
new=F[:5]+[MM[I] for I in idx]
Z=flint.fmpq_mpoly_ctx.get(['H','b','x','y','z','m'],'degrevlex'); H_,b_,x,y,z,m_=Z.gens(); o=x**0; n0=0*x
def pr(g): return '0' if g==0 else str(prim(g))
def strip1(g,t):
    while g!=0:
        a,rem=divmod(g,t)
        if rem!=0: break
        g=a
    return g
def oldc(mp,ex=None):
    return [pr(strip1(g.compose(*mp,ctx=Z),ex) if ex is not None else g.compose(*mp,ctx=Z)) for g in old]
def newc(Hh_,bb_,rr_,BB_,GG_,mm_): return [pr(g.compose(Hh_,bb_,rr_,BB_,GG_,mm_,ctx=Z)) for g in new]
l1=lambda H,b: H-3*b
l2=lambda q,b,m: q**2-2*b**2+m          # old coordinates; in the new ones q^2=r
out={}
def add(n,L): out[n]=[s for s in L if s!='0']
# b=1
add('B2_q0',      oldc((H_,o,n0,x,y,m_))+[pr(l1(H_,o)),pr(l2(n0,o,m_)),'1-z*y'])
add('C2_q3',      oldc((H_,o,3*o,x,y,m_))+[pr(l1(H_,o)),pr(l2(3*o,o,m_)),'1-z*(3*x-y)'])
add('C2m_qm3',    oldc((H_,o,-3*o,x,y,m_))+[pr(l1(H_,o)),pr(l2(-3*o,o,m_)),'1-z*(3*x+y)'])
add('D2_T_qx',    oldc((H_,o,x,y,z*x,m_),x)+['x',pr(l1(H_,o)),pr(l2(x,o,m_))])
add('E2_T_vz',    oldc((H_,o,x*z,y,z,m_),z)+['z',pr(l1(H_,o)),pr(l2(x*z,o,m_))])
add('F2_Tp_x',    oldc((H_,o,3*o-x,y,3*y-z*x,m_),x)+['x',pr(l1(H_,o)),pr(l2(3*o-x,o,m_))])
add('G2_Tp_z',    oldc((H_,o,3*o-x*z,y,3*y-z,m_),z)+['z',pr(l1(H_,o)),pr(l2(3*o-x*z,o,m_))])
add('F2m_Tpp_x',  oldc((H_,o,-3*o+x,y,-3*y+z*x,m_),x)+['x',pr(l1(H_,o)),pr(l2(-3*o+x,o,m_))])
add('G2m_Tpp_z',  oldc((H_,o,-3*o+x*z,y,-3*y+z,m_),z)+['z',pr(l1(H_,o)),pr(l2(-3*o+x*z,o,m_))])
# b=0, q!=0 (q=1, new coordinates r=1)
add('H2_b0',      newc(H_,n0,o,y,z,m_)+[pr(l1(H_,n0)),pr(l2(o,n0,m_)),'x'])
# c=1, blow-ups of T, T', T'' with H,b free
add('L2_T_c1_qx', oldc((H_,b_,x,o,z*x,m_),x)+['x',pr(l1(H_,b_)),pr(l2(x,b_,m_)),'y'])
add('M2_T_c1_vz', oldc((H_,b_,x*z,o,z,m_),z)+['z',pr(l1(H_,b_)),pr(l2(x*z,b_,m_)),'y'])
add('N2_Tp_c1_x', oldc((H_,b_,3*b_-x,o,3*o-z*x,m_),x)+['x',pr(l1(H_,b_)),pr(l2(3*b_-x,b_,m_)),'y'])
add('O2_Tp_c1_z', oldc((H_,b_,3*b_-x*z,o,3*o-z,m_),z)+['z',pr(l1(H_,b_)),pr(l2(3*b_-x*z,b_,m_)),'y'])
add('N2m_Tpp_c1_x',oldc((H_,b_,-3*b_+x,o,-3*o+z*x,m_),x)+['x',pr(l1(H_,b_)),pr(l2(-3*b_+x,b_,m_)),'y'])
add('O2m_Tpp_c1_z',oldc((H_,b_,-3*b_+x*z,o,-3*o+z,m_),z)+['z',pr(l1(H_,b_)),pr(l2(-3*b_+x*z,b_,m_)),'y'])
# b=0, q=0 (so m=0, H=0), c=1: points
add('P2_b0_q0_c1', oldc((n0,n0,n0,o,y,n0))+['x','z','H','b','m'])
# b=0, q=0, c=0 (so H=m=0): only the point v=1 is left, to be excluded
add('Q2_b0_q0_c0_v1', oldc((n0,n0,n0,n0,o,n0))+['H','b','x','y','z','m'])
for n,L in out.items():
    t=f'ring R={p0},(H,b,x,y,z,m),dp;\nideal i='+',\n'.join(L)+';\nint T=rtimer;ideal g=std(i);"%s: dim",dim(g),"length",vdim(g);'%n
    if n.startswith('P2'): t+='ideal e=eliminate(g,H*b*x*z*m); "points (v): polynomial",e; "radical contains y*(y^2-9):",reduce((y*(y^2-9))^9,g)==0;'
    open(f'charts/t2_{n}_{p0}.sing','w').write(t+'"time",rtimer-T,"s";quit;')
print(' '.join(out))
