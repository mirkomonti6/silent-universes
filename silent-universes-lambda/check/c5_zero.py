"""Step 2 of the paper. One expansion eigenvalue zero: the state is the known family. Exact."""
from base import Fr, ok
import flint
C = flint.fmpq_mpoly_ctx.get(['k2','k3','w','L'], flint.Ordering.degrevlex); k2, k3, w, L = C.gens(); Z = 0*L
# k1=0 : k1'=-s1+L=0 gives s1=L ; s1'=0 gives k2(s3-L)+k3(s2-L)=0, i.e. s2=L+k2 w, s3=L-k3 w (k2,k3 != 0)
k = [Z, k2, k3]; s = [L, L+k2*w, L-k3*w]; S = s[0]+s[1]+s[2]
kd = [-k[i]**2-s[i]+L for i in range(3)]
sd = [-k[a]*S-(k[b]+k[c])*s[a]+k[b]*s[c]+k[c]*s[b] for a, b, c in ((0,1,2),(1,2,0),(2,0,1))]
ok("k1'=0 and s1'=0", kd[0] == 0 and sd[0] == 0)
R = kd[1]*(s[2]-L)+k2*sd[2]+kd[2]*(s[1]-L)+k3*sd[1]
print('    derivative of k2(s3-L)+k3(s2-L):', R.factor())
q, r = divmod(R, k2*k3*(w*w-3*L)); ok('it vanishes only if w^2 = 3L = Lambda', r == 0 and q.total_degree() == 0 and q != 0)
wd2, r2 = divmod(sd[1]-kd[1]*w, k2)          # s2=L+k2 w  =>  k2 w' = s2'-k2' w
ok("then w'=0 when w^2=3L", r2 == 0 and divmod(wd2, w*w-3*L)[1] == 0)
ok('mu = 2 S = 2(w^2 + w(k2-k3)) when w^2=3L', 2*S-2*(w*w+w*(k2-k3)) == 2*(3*L-w*w))
ok("k2'+k2^2 = -w k2, k3'+k3^2 = w k3  (so A2''=-w A2', A3''=w A3')", kd[1]+k2*k2 == -w*k2 and kd[2]+k3*k3 == w*k3)
