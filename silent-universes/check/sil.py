import sympy as sp
k=sp.symbols('k1:4'); s=sp.symbols('s1:4'); L=sp.Symbol('L')
X,Y,c2,c3,t=sp.symbols('X Y c2 c3 t'); V=[X,Y,c2,c3]
th=sum(k); mu=2*sum(s); Em=[si-mu/6 for si in s]; sg=[ki-th/3 for ki in k]
sE=sum(a*b for a,b in zip(sg,Em))
kd=[sp.expand(-k[i]**2-s[i]+L/3) for i in range(3)]
sd=[sp.expand(-th*Em[i]+3*sg[i]*Em[i]-sE-mu*sg[i]/2-th*mu/6) for i in range(3)]
e1={k[0]:X,k[1]:(k[0]-k[1])*c2,k[2]:(k[0]-k[2])*c3,s[0]:Y,s[1]:(s[0]-s[1])*c2,s[2]:(s[0]-s[2])*c3}
def E1(f): return sp.expand(sum(sp.diff(f,v)*w for v,w in e1.items()))
Vd={X:sp.expand(E1(kd[0])-k[0]*X),Y:sp.expand(E1(sd[0])-k[0]*Y),c2:-k[1]*c2,c3:-k[2]*c3}
dt={**dict(zip(k,kd)),**dict(zip(s,sd)),**Vd}
def D(f): return sp.expand(sum(sp.diff(f,v)*w for v,w in dt.items()))
if __name__=='__main__':
    # check: the Gauss constraint of Bianchi I is preserved; e_1(k_b) is consistent
    for a,b in((0,1),(0,2),(1,2)):
        g=s[a]+s[b]+L/3-k[a]*k[b]; print('gauss',sp.factor(D(g)+(k[a]+k[b])*g))
    print('k consistent',[sp.expand(D(e1[k[b]])-(E1(kd[b])-k[0]*e1[k[b]])) for b in(1,2)])
def rows(N):
    r=[sp.expand(D(e1[s[b]])-(E1(sd[b])-k[0]*e1[s[b]])) for b in(1,2)]
    out=[r]
    for n in range(N): out.append([D(x) for x in out[-1]])
    return out
if __name__=='__main__':
    R=rows(6)
    import pickle; pickle.dump(R,open('R.pkl','wb'))
    for r in R[0]: print([sp.factor(r.coeff(v)) for v in V])
    for l in R: print([len(sp.Add.make_args(x)) for x in l])
    print([sp.factor(x) for x in kd+sd])
