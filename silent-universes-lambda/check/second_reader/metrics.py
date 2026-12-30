# own check of final metrics: Einstein eq + magnetic Weyl
import sympy as sp
t,x,y,z,l=sp.symbols('t x y z lambda',positive=True)
X=[t,x,y,z]
f,h=sp.Function('f')(y),sp.Function('h')(y); g=sp.Function('g')(z)
def run(A2,A3,name):
    gm=sp.diag(-1,1,A2**2,A3**2); gi=gm.inv()
    Ga=[[[sum(gi[a,d]*(gm[d,b].diff(X[c])+gm[d,c].diff(X[b])-gm[b,c].diff(X[d])) for d in range(4))/2 for c in range(4)] for b in range(4)] for a in range(4)]
    def Rm(a,b,c,d): return Ga[a][b][d].diff(X[c])-Ga[a][b][c].diff(X[d])+sum(Ga[a][c][e]*Ga[e][b][d]-Ga[a][d][e]*Ga[e][b][c] for e in range(4))
    R=[[[[sp.simplify(gm[a,a]*Rm(a,b,c,d)) for d in range(4)] for c in range(4)] for b in range(4)] for a in range(4)]
    Ric=sp.Matrix(4,4,lambda b,d: sp.simplify(sum(gi[a,a]*R[a][b][a][d] for a in range(4))))
    Rs=sp.simplify(sum(gi[a,a]*Ric[a,a] for a in range(4)))
    G=(Ric-gm*Rs/2+l**2*gm).applyfunc(sp.simplify)
    print(name,'G+Lg offdiag/spatial zero:',all(G[i,j]==0 for i in range(4) for j in range(4) if (i,j)!=(0,0)),'mu=',sp.factor(G[0,0]))
    # H_ab ~ R_{0 a b c}: vanishes iff all R_{0abc}=0 up to Ricci (R_0a=0 here)
    print(name,'R_0abc all zero:',all(R[0][a][b][c]==0 for a in range(1,4) for b in range(1,4) for c in range(1,4)))
run(sp.exp(-l*t)+f*sp.cos(l*x), sp.exp(l*t)+g*sp.sin(l*x),'b')
run(sp.exp(-l*t)+f*sp.cos(l*x)+h*sp.sin(l*x), sp.exp(l*t),'c')
