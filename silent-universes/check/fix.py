from sil import *
for lam in (0,1):
    sub={s[i]:lam*k[i]-k[i]**2 for i in range(3)}
    eq=[sp.expand((sd[i]+2*lam*s[i]).subs(L,0).subs(sub)) for i in range(3)]
    z=sp.Symbol('z'); sat=sp.expand(1-z*sp.prod([(s[a]-s[b]).subs(sub) for a,b in((0,1),(0,2),(1,2))]))
    G=sp.groebner(eq+[sat],z,*k,order='lex',domain='QQ'); print('lambda',lam); 
    for g in G.exprs: print('  ',sp.factor(g))
