"""The formulas of Mm/Smooth.lean are the curvature of -dt^2 + sum A_a^2 dx_a^2 (sympy, exact, generic A_a)."""
from sympy import *
t,x1,x2,x3=X=symbols('t x1 x2 x3'); A=[Function(f'A{i}')(*X) for i in (1,2,3)]
g=diag(-1,*[a**2 for a in A]); gi=g.inv(); r=range(4)
G=[[[sum(gi[i,l]*(diff(g[l,j],X[k])+diff(g[l,k],X[j])-diff(g[j,k],X[l])) for l in r)/2 for k in r] for j in r] for i in r]
def Rup(i,j,k,l): return diff(G[i][j][l],X[k])-diff(G[i][j][k],X[l])+sum(G[i][k][m]*G[m][j][l]-G[i][l][m]*G[m][j][k] for m in r)
N=[1]+A
def R(i,j,k,l): return g[i,i]*Rup(i,j,k,l)/(N[i]*N[j]*N[k]*N[l])      # orthonormal components R_{ijkl}
z=lambda e: simplify(expand(e))==0
k=lambda a: diff(A[a],t)/A[a]; ac=lambda a: diff(A[a],t,2)/A[a]
c=lambda a,b: diff(A[b],X[a+1])/(A[a]*A[b])
K=lambda a,b,d: -(diff(c(b,d),X[b+1])/A[b]+c(b,d)**2+diff(c(d,b),X[d+1])/A[d]+c(d,b)**2+c(a,b)*c(a,d))+k(b)*k(d)
ok=True
def say(s,v):
    global ok; ok&=bool(v); print('PASS' if v else 'FAIL',s)
say('R_0a0a = -A_a\'\'/A_a',all(z(R(0,a+1,0,a+1)+ac(a)) for a in range(3)))
say('R_bcbc = K(a,b,c)',all(z(R(b+1,d+1,b+1,d+1)-K(a,b,d)) for a,b,d in((0,1,2),(1,2,0),(2,0,1))))
say('R_0bab = 0 is the field "silent"',all(z(R(0,b+1,a+1,b+1)*A[a]*A[b]+(diff(A[b],t,X[a+1])-k(a)*diff(A[b],X[a+1]))) or
    z(R(0,b+1,a+1,b+1)*A[a]*A[b]-(diff(A[b],t,X[a+1])-k(a)*diff(A[b],X[a+1]))) for a in range(3) for b in range(3) if a!=b))
say('R_0abc = 0 for distinct a,b,c, identically',all(z(R(0,a,b,d)) for a in(1,2,3) for b in(1,2,3) for d in(1,2,3) if len({a,b,d})==3))
ric=lambda i:sum((-1 if m==0 else 1)*R(m,i,m,i) for m in r)
say('Ricci_00 = -sum A_a\'\'/A_a',z(ric(0)+sum(ac(a) for a in range(3))))
say('Ricci_aa = A_a\'\'/A_a + K + K',all(z(ric(a+1)-ac(a)-K((a+1)%3,(a+2)%3,a)-K((a+2)%3,a,(a+1)%3)) for a in range(3)))
# the hypotheses are not empty: metrics (b) and (c) of the paper satisfy them, with type I and one zero eigenvalue
l=symbols('lambda',positive=True); f,h=Function('f')(x2),Function('h')(x2); g=Function('g')(x3)
for name,B in (('b',[Integer(1),exp(-l*t)+f*cos(l*x1),exp(l*t)+g*sin(l*x1)]),('c',[Integer(1),exp(-l*t)+f*cos(l*x1)+h*sin(l*x1),exp(l*t)])):
    A[:]=B; mu=2*(l**2-sum(ac(a) for a in range(3)))
    say(f'metric ({name}): silent',all(z(diff(A[b],t,X[a+1])-k(a)*diff(A[b],X[a+1])) for a in range(3) for b in range(3) if a!=b))
    say(f'metric ({name}): Einstein equations with dust',all(z(ac(a)+K((a+1)%3,(a+2)%3,a)+K((a+2)%3,a,(a+1)%3)-mu/2-l**2) for a in range(3)))
    say(f'metric ({name}): type I, k_1 = 0, gradient',k(0)==0 and all(not z(ac(a)-ac(b)) for a,b in((0,1),(0,2),(1,2))) and not z(diff(A[1],x1)))
raise SystemExit(0 if ok else 1)
