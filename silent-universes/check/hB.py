import pickle,sympy as sp
P=[sp.sympify(x) for x in pickle.load(open('scalP.pkl','rb'))]
X=H,b,q,c,v,m=sp.symbols('H b q c v m')
Dd={H:-H**2-2*b**2-m-sp.Rational(2,3)*q**2,b:-2*H*b-b**2-c+q**2/3,q:-2*H*q+2*b*q-v,c:-3*H*c+3*b*c-3*b*m-q*v,v:-3*H*v-3*b*v-3*c*q-3*m*q,m:-3*H*m}
DD=lambda f: sp.expand(sum(sp.diff(f,x)*w for x,w in Dd.items()))
pr=lambda f: sp.Poly(f,*X).clear_denoms()[1].primitive()[1].as_expr()
A=[pr(sp.expand(P[0])),pr(sp.expand(P[1]+P[2])),pr(sp.expand(P[1]-P[2]))]
W=dict(zip(X,(1,1,1,2,2,2)))
wt=lambda f:sum(a*w for a,w in zip(sp.Poly(f,*X).monoms()[0],(1,1,1,2,2,2)))
print([(wt(a),len(a.args)) for a in A])
f0=sp.sympify(open('f0.txt').read()); print(wt(f0))
G=[]
for a in A:
    o=[a]
    for _ in range(4): o.append(pr(DD(o[-1])))
    G+=o
G+=[f0,pr(DD(f0))]
pickle.dump([str(g) for g in G],open('GB.pkl','wb'))
st=lambda f:str(f).replace('**','^')
open('hB.sing','w').write('ring r=1073741789,(H,b,q,c,v,m),wp(1,1,1,2,2,2);\nideal i='+',\n'.join(map(st,G))+''';
int T=rtimer;poly d=9*c^2-v^2; option(redSB);
for(int D=14;D<=30;D=D+2){ degBound=0; ideal g=slimgb(i); break;}
"size",size(g),rtimer-T;
int a;int e;int k;
for(a=0;a<=8;a++){for(e=0;e<=8;e++){for(k=0;k<=6;k++){ if(reduce(m^a*v^e*d^k,g)==0){"in",a,e,k,2*a+2*e+4*k;break;}}}}
quit;
''')
