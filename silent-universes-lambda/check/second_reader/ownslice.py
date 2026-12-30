import pickle,sys,subprocess,re
from collections import defaultdict
p,G0,c=map(int,sys.argv[2:5]); S=sys.argv[1]; which_g=sys.argv[5] if len(sys.argv)>5 else 'own'
gens=pickle.load(open(f'{which_g}_gens.pkl','rb'))
# poly dict over F_p in (H,b,r,B,m,L)
V=['H','b','r','B','m','L']
def spec(f):
    o=defaultdict(int)
    for (h,b,r,B,G,m,L),a in f.items(): o[(h,b,r,B,m,L)]=(o[(h,b,r,B,m,L)]+a*pow(G0,G,p))%p
    return {k:v for k,v in o.items() if v}
Ldeg=[max(k[6] for k in f) for f in gens]
fs=[spec(f) for f in gens]; assert all(max(k[5] for k in f)==d for f,d in zip(fs,Ldeg)),'L degree drop'
def st(f,names=V): return '+'.join(str(v)+''.join(f'*{n}^{e}' for n,e in zip(names,k) if e) for k,v in f.items()) or '0'
sl={'S1':f'H-{c}*b','S2':f'H-{c}*B','S3':f'H^2-{c}*(r+B^2)','S4':f'H^2-{c}*m'}[S]
def sing(code,t=170):
    r=subprocess.run(['Singular','-q'],input=code+'\nquit;\n',capture_output=True,text=True,timeout=t); o='\n'.join(l for l in r.stdout.splitlines() if 'redefin' not in l)
    assert '? ' not in o and not r.stderr.strip(),(o[:500],r.stderr[:300]); return o
I=',\n'.join(st(f) for f in fs)
fam=[f'H+2b,B+{G0}*b,3L-{G0**2}*r,3*(m-L)-{2*G0}*r',f'r-(H-b)^2,2B-{G0}*H,12L-{G0**2}*(4b-H)^2,6*(m-L)-{G0}*(4b-H)^2',f'H+2b,r-9b2,3L-(B-{2*G0}*b)^2,m-L+2b*(B-{2*G0}*b)']
code=f'''LIB "elim.lib"; option(redSB); ring R={p},(H,b,r,B,m,L),dp; 
ideal i={I},{sl}; i=slimgb(i);
ideal c1=r,m,B+{G0}*b; ideal c2=r-9b2,m,B-{2*G0}*b;
ideal i0=std(i+ideal(L)); i0=sat(sat(i0,c1),c2); i0=sat(i0,maxideal(1)); print("L0 dim "+string(dim(std(i0))));
ideal j=std(i+ideal(L-1)); print("aff dim "+string(dim(j))); ideal u=sat(j,c1); u=std(sat(u,c2)); print("isolated dim "+string(dim(u))+" vdim "+string(vdim(u)));
'''
for n,f in enumerate(fam,1): code+=f'ideal f{n}=std(ideal({f},{sl},L-1)); print("fam{n} vdim "+string(vdim(f{n}))+" simple "+string(vdim(std(radical_(f{n})))));\n' if False else f'ideal f{n}=std(ideal({f},{sl},L-1)); matrix J{n}=jacob(ideal({f},{sl},L-1)); print("fam{n} vdim "+string(vdim(f{n}))+" singular pts dim "+string(dim(std(f{n}+ideal(det(J{n}))))));\n'
code+='''ideal a=intersect(f1,f2,f3); int k; int g=1; for(k=1;k<=ncols(a);k++){ if(reduce(a[k]^12,u)<>0){g=0;} } print("all isolated points in families: "+string(g));
print("local lengths: F1 "+string(vdim(std(sat(sat(u,f2),f3))))+" F23 "+string(vdim(std(sat(sat(u,f1),f3))))+" F4 "+string(vdim(std(sat(sat(u,f1),f2)))));
print("pairwise disjoint "+string(dim(std(f1+f2)))+string(dim(std(f1+f3)))+string(dim(std(f2+f3))));'''
print(S,p,G0,c,which_g); print(sing(code))
# local forms: polynomials in names (H,L or lam, x,y,z,..., eps) computed by explicit substitution, using Singular's own arithmetic (independent of authors' shifts)
def local(tag,subst,ring,inf,bounds,small,slv):
    # homogeneous substitution by map into ring with eps; lam=1/L: multiply by lam^deg by homogenising by hand
    if inf:
        ff=[{k[:5]+(d-k[5],):v for k,v in f.items()} for f,d in zip(fs,Ldeg)]
    else: ff=fs
    F=',\n'.join(st(f) for f in ff)
    code=f'''ring A={p},(H,b,r,B,m,L),dp; ideal i={F}; ideal s={sl};
ring T={p},({ring},e),dp; map ph=A,{subst}; ideal i=ph(i); ideal s=subst(ph(s),e,0); ideal o=s; int k,n; int mn=99;
for(k=1;k<=ncols(i);k++){{ n=0; if(i[k]<>0){{ while(subst(i[k],e,0)==0){{ i[k]=i[k]/e; n++; }} if(n<mn){{mn=n;}} if(n=={bounds}){{o=o+ideal(subst(i[k],e,0));}} }} }}
if({1 if (inf and tag!="E") else 0}){{ o=o+ideal(L); }}
o=std(o); ideal z={small}; int g=1; for(k=1;k<=ncols(z);k++){{ if(reduce(z[k]^10,o)<>0){{g=0;}} }}
print("{tag} inf={inf} min order "+string(mn)+" only zero: "+string(g)+" dim "+string(dim(o)));'''
    print(sing(code))
g=pow(G0,-1,p)
for inf in (0,1):
    # b=1 ; r=e x, m=e y, B=-G0+e z
    local('C1',f'H,1,e*x,-{G0}+e*z,e*y,L','H,L,x,y,z',inf,2,'x,y,z',None)
    # r = 9+ (e^2 x+12 e z+6 e y)/G, B=2G0+e z
    local('C2',f'H,1,9+{g}*(e^2*x+12*e*z+6*e*y),{2*G0}+e*z,e*y,L','H,L,x,y,z',inf,2,'x,y,z',None)
local('E',f'H,e*x,{g}*(6+e*y),e*z,1,e*L','H,L,x,y,z',1,1,'x,y,z,L',None)
# top forms at P
tf=[{k[:5]+(0,):v for k,v in f.items() if k[5]==d} for f,d in zip(fs,Ldeg)]
print(sing(f'''LIB "elim.lib"; ring R={p},(H,b,r,B,m),dp; ideal i={",".join(st(f) for f in tf)},{sl}; i=slimgb(i);
i=sat(i,ideal(r,m,B+{G0}*b)); i=sat(i,ideal(r-9b2,m,B-{2*G0}*b)); i=sat(i,ideal(b,B,{G0}*r-6m)); i=sat(i,maxideal(1)); print("P directions outside C1,C2,E: dim "+string(dim(std(i))));'''))
