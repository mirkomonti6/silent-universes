"""Coordinates: H,b,r=q^2,m,B,G with c=B b+G(b^2-r/3), v=q(B-2bG).  weights 1,1,2,2,1,0"""
src=open('verifica.py').read().split("PMAX=")[0]; exec(src)
import pickle
C6=flint.fmpq_mpoly_ctx.get(['H','b','q','m','B','G'],'degrevlex'); h,bb,qq,mm,B,G=C6.gens()
im=[h,bb,qq,B*bb+G*(bb*bb-qq*qq*fmpq(1,3)),qq*(B-2*bb*G),mm]
CR=flint.fmpq_mpoly_ctx.get(['H','b','r','B','G','m'],'degrevlex'); XR=CR.gens(); W3=(1,1,2,1,0,2)
def prim(f):
    d=f.to_dict(); L=math.lcm(*[int(z.q) for z in d.values()]); g=math.gcd(*[int(z.p)*(L//int(z.q)) for z in d.values()]); return f*fmpq(L,g)
def strip(F,ts):
    for t in ts:
        while True:
            z,rem=divmod(F,t)
            if rem!=0: break
            F=z
    return F
def toR(F):
    p0={e[2]%2 for e in F.to_dict()}; assert p0=={0},p0
    return CR.from_dict({(e[0],e[1],e[2]//2,e[4],e[5],e[3]):z for e,z in F.to_dict().items()})
def red(f): return prim(toR(strip(f.compose(*im,ctx=C6),(qq,3*bb-qq,3*bb+qq))))
Hh,b1,r1,B1,G1c,m1=XR
# derivation D in the new coordinates: from H',b',q',c',v',m'
Hp=-Hh**2-2*b1**2-m1-fmpq(2,3)*r1
cc=B1*b1+G1c*(b1**2-r1*fmpq(1,3)); w=B1-2*b1*G1c            # v=q w
bp=-2*Hh*b1-b1**2-cc+r1*fmpq(1,3); lq=-2*Hh+2*b1-w           # q'=q*lq
rp=2*r1*lq; mp=-3*Hh*m1
cp=-3*Hh*cc+3*b1*cc-3*b1*m1-r1*w; vp=-3*Hh*w-3*b1*w-3*cc-3*m1   # v'=q*vp
wp=vp-w*lq
# c'=B'b+B b'+G'(b^2-r/3)+G(2b b'-r'/3) ; w'=B'-2b'G-2bG'
rhs1=cp-B1*bp-G1c*(2*b1*bp-rp*fmpq(1,3)); rhs2=wp+2*bp*G1c
# B' b + G'(b^2-r/3)=rhs1 ; B' -2b G'=rhs2  -> G'(3b^2-r/3)=rhs1-b rhs2
Gp,rem=divmod(rhs1-b1*rhs2,3*b1**2-r1*fmpq(1,3)); assert rem==0
Bp=rhs2+2*b1*Gp
DVR=[Hp,bp,rp,Bp,Gp,mp]
def DR(f): return sum((f.derivative(i)*DVR[i] for i in range(6)),0*Hh)
w3=lambda f:sum(a*b_ for a,b_ in zip(next(iter(f.to_dict())),W3))
if __name__=='__main__':
    print("B'=",Bp,"\nG'=",Gp)
    MM={}
    for I in itertools.combinations(range(6),4):
        if I[0]>0: continue
        f=red(det([T[i] for i in I])); MM[I]=f; print(I,w3(f),len(f.to_dict()),f.total_degree(),flush=True)
    pickle.dump({I:{e:(int(z.p),int(z.q)) for e,z in f.to_dict().items()} for I,f in MM.items()},open('n9.pkl','wb'))
    print(MM[(0,1,2,3)])
