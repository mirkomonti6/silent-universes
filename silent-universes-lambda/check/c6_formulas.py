"""The formulas printed in Steps 1, 4, 5 and 6 of the paper, checked one by one, independently of Lean.
Needs sympy, python-flint and Singular.  About ten seconds."""
import sympy as sp
from base import *
S_ = sp.Symbol
zero = lambda e: sp.expand(sp.numer(sp.together(e))) == 0

# ---------------------------------------------------------------- Step 1
s1, s2, s3, al, be, L_ = sp.symbols('s1 s2 s3 alpha beta L')
s = [s1, s2, s3]; k = [al*x + be for x in s]; Sg = sum(s)
dk = [-k[i]**2 - s[i] + L_ for i in range(3)]
oth = [(1, 2), (2, 0), (0, 1)]
ds = lambda k: [-k[i]*Sg - (k[j]+k[l])*s[i] + k[j]*s[l] + k[l]*s[j] for i, (j, l) in enumerate(oth)]
one = [1]*3; dt3 = lambda a, b_: sp.Matrix([a, b_, one]).det()
d = sp.factor(dt3(dk, s) + dt3(k, ds(k)))
ok('Step 1: derivative of det(k,s,1) where k = alpha s + beta, any Lambda: -4 alpha^2 (s1-s2)(s1-s3)(s2-s3), up to orientation',
   zero(d**2 - (4*al**2*(s1-s2)*(s1-s3)*(s2-s3))**2) and L_ not in d.free_symbols)

# ---------------------------------------------------------------- Step 4
a, p, q, k2_, k3_, n = sp.symbols('a p q k2 k3 n')          # a = k1, n = k1', q = pbar
K = [a, k2_, k3_]; dK = [n, p*(a-k2_), q*(a-k3_)]            # k_b' = p_b (k1-k_b) = p_b'
fl = lambda f: sp.diff(f, a)*n + (sp.diff(f, k2_)+sp.diff(f, p))*dK[1] + (sp.diff(f, k3_)+sp.diff(f, q))*dK[2]
s = [L_ - K[i]**2 - dK[i] for i in range(3)]; Sg = sum(s); R_ = ds(K)
e2, e3 = [sp.expand(fl(s[i]) - R_[i]) for i in (1, 2)]
Dl = k2_**2 - k3_**2 - k2_*q + k3_*p
dt_ = sp.factor(sp.Matrix([[sp.diff(e, v_) for v_ in (n, L_)] for e in (e2, e3)]).det()/Dl)
ok(f"Step 4: the two equations are linear in (k1', L), with determinant {dt_}*Delta", dt_.is_number and dt_ != 0)
so = sp.solve([e2, e3], [n, L_], dict=True)[0]
dL = sp.diff(so[L_], a)*so[n] + (sp.diff(so[L_], k2_)+sp.diff(so[L_], p))*dK[1] + (sp.diff(so[L_], k3_)+sp.diff(so[L_], q))*dK[2]
Q_ = (a**2*(k2_*(4*p-3*q) + k3_*(3*p-4*q))
      - a*(k2_*k3_*(k2_-k3_+4*p-4*q) + q*k2_**2 - p*k3_**2 + 2*(p-q)*(k2_*q+k3_*p))
      - k2_*k3_*(k2_+k3_-p-q)*(k2_-k3_+2*p-2*q))
s23 = sp.expand(s[1]-s[2])
ratio = sp.factor(dL*Dl**2/((p+q)*s23*Q_))
ok(f"Step 4: L' = {ratio} (p+q)(s2-s3) Q / Delta^2, with the Q printed in the paper", ratio.is_number and ratio != 0)
dD = lambda f: sp.expand((sp.diff(f, k2_)+sp.diff(f, p))*dK[1] + (sp.diff(f, k3_)+sp.diff(f, q))*dK[2])
ok("Step 4: Delta' = p'(2k2+k3-q) - q'(2k3+k2-p)", zero(dD(Dl) - dK[1]*(2*k2_+k3_-q) + dK[2]*(2*k3_+k2_-p)))
ok("Step 4: p+q=0 gives p(k2-k3)=0", zero(dD(p+q).subs(q, -p) + p*(k2_-k3_)))
D2 = {k3_: p + q - k2_}                                      # d+e = 0
ok("Step 4: if d+e=0 then Delta = (p+q)(k2-q)", zero(Dl.subs(D2) - (p+q)*(k2_-q)))

# last case
C_ = 3*L_ - k2_**2 - k3_**2 + k2_*k3_
s1_ = (k2_+k3_)*a + (k2_**2+k2_*k3_+k3_**2-L_)/2
z = {p: 0, q: 0}
ok("Step 4, p=q=0: e2-e3 gives 2 s1", zero((e2-e3).subs(z).subs(n, L_-a**2-s1_)))
S3 = [s1_, L_-k2_**2, L_-k3_**2]
ev = -a*sum(S3) - (k2_+k3_)*S3[0] + k2_*S3[2] + k3_*S3[1]
ok("Step 4, p=q=0: s1' gives k1 C + 2 k2 k3 (k2+k3) = 0", zero(2*((k2_+k3_)*(L_-a**2-s1_) - ev) - (a*C_ + 2*k2_*k3_*(k2_+k3_))))

# ---------------------------------------------------------------- Step 5   (R = q^2/3 = r/3)
Hh, bb, R3, Bb, Gg, mm, LL, y = sp.symbols('H b R B G m L y')
W7 = [Hh, bb, R3, Bb, Gg, mm, LL]
F7 = [-Hh**2-2*bb**2-2*R3-mm+LL, -2*Hh*bb-bb**2+R3-Bb*bb+Gg*(R3-bb**2), R3*(-2*Bb+4*Gg*bb-4*Hh+4*bb),
      Bb**2-Bb*Hh+(2*Gg**2+5*Gg)*(bb**2+R3)-3*mm, 3*Bb*Gg+4*Bb+Gg*Hh, -3*Hh*mm, 0]
to = lambda f: sp.sympify(str(f).replace('^', '**'), locals=dict(H=Hh, b=bb, r=3*R3, B=Bb, G=Gg, m=mm, L=LL))
ok('flow in the coordinates (H,b,R,B,G,m,L)', all(zero(to(f) - (3*g if i == 2 else g)) for i, (f, g) in enumerate(zip(FLOW, F7))))
D7 = lambda f: sum(sp.diff(f, v)*w for v, w in zip(W7, F7))
sg = [2*bb, -bb+y, -bb-y]; qq = {y**2: 3*R3}                 # y = q here
KK = [Hh+x for x in sg]; SS = [mm + Bb*x + Gg*(x*x - (sum(v*v for v in sg))/3) for x in sg]
f1 = {Gg: -1, Bb: Hh, LL: Hh**2-bb**2-R3-2*mm}
ok("Step 5, G=-1: G'=B-H; B=H and B'=H' give L = H^2-b^2-R-2m",
   zero(F7[4].subs(Gg, -1)-(Bb-Hh)) and zero((F7[3]-F7[0]).subs(f1)))
ok("Step 5, G=-1: then kappa_a = s_b+s_c+L-k_b k_c = 0 for a=1,2,3",
   all(zero(sp.expand((SS[j]+SS[l]+LL-KK[j]*KK[l]).subs(f1)).subs(y, sp.sqrt(3*R3))) for j, l in oth))
k1, X, Y_, c2, c3, s1v = sp.symbols('k1 X Y c2 c3 s1')
s2v, s3v, Lv = s1v - k3_*(k1-k2_), s1v - k2_*(k1-k3_), k1*(k2_+k3_) - k2_*k3_ - 2*s1v
T = {k1: -k1**2-s1v+Lv, k2_: -k2_**2-s2v+Lv, k3_: -k3_**2-s3v+Lv, X: -3*k1*X-Y_, c2: -k2_*c2, c3: -k3_*c3,
     Y_: -(s1v+s2v+s3v)*X-(2*k1+k2_+k3_)*Y_-((k1-k3_)*(s1v-s2v)+(k1-k2_)*(s1v-s3v))*(c2+c3)}
DT = lambda f: sum(sp.diff(f, v)*w for v, w in T.items())
el = sp.solve([Y_-k3_*X-(k1-k2_)*(k1-k3_)*c3, Y_-k2_*X-(k1-k2_)*(k1-k3_)*c2], [c2, c3], dict=True)[0]
r1 = sp.factor(DT(Y_-k3_*X-(k1-k2_)*(k1-k3_)*c3).subs(el)); t = Y_-(k2_+k3_-k1)*X
ok('Step 5, G=-1: (k2-k3)(Y-(k2+k3-k1)X) = 0', sp.cancel(r1/((k2_-k3_)*t)) in (1, -1))
r2 = sp.factor(DT(t).subs(el).subs(Y_, (k2_+k3_-k1)*X))
ok('Step 5, G=-1: (k1-k2)(k1-k3)X = 0', sp.cancel(r2/((k1-k2_)*(k1-k3_)*X)).is_number)
u = {Bb: 0, Hh: 0}
ok("Step 5, B=0: 3m=(2G^2+5G)(b^2+R), L=2(b^2+R)+m", zero(F7[3].subs(u)-(2*Gg**2+5*Gg)*(bb**2+R3)+3*mm) and zero(F7[0].subs(u)-LL+2*(bb**2+R3)+mm))
g = {Gg: sp.Rational(-4, 3), Hh: 0}
h1 = 3*Bb*(bb**2+R3)+bb*(3*R3-bb**2)
ok("Step 5, 3G+4=0: 3B(b^2+R)+b(3R-b^2)=0", sp.cancel(D7(2*(bb**2+R3)+mm).subs(g)/h1).is_number)
ok("Step 5, 3G+4=0: 27m=36B^2-31(b^2+R)", zero(sp.rem(sp.expand(D7(h1).subs(g))*(-3) - (bb**2+R3)*(27*mm-36*Bb**2+31*(bb**2+R3)), h1, Bb)))
Qg = 6*Gg**2+23*Gg+18; f = {Bb: Gg*y, Hh: -(3*Gg+4)*y}; dy = F7[3].subs(f)/Gg
L1 = (10*Gg+12)*mm/Gg - Qg*(bb**2+R3) - Gg*(3*Gg+4)*y**2
ok("Step 5, generic G: L", zero((F7[0].subs(f)+(3*Gg+4)*dy).subs(LL, L1)))
Dy = lambda e: sum(sp.diff(e, v)*w.subs(f) for v, w in zip((bb, R3, mm), (F7[1], F7[2], F7[5]))) + sp.diff(e, y)*dy
m1 = 18*(3*Gg+4)*mm*y - Gg*Qg*bb*(3*R3-bb**2) - 6*Gg*(2*Gg+3)*(3*Gg+8)*y*(bb**2+R3) - 4*Gg**2*(3*Gg+4)*y**3
ok("Step 5, generic G: m (after division by G+1)", sp.factor(sp.cancel(Dy(L1)*Gg/((Gg+1)*m1))).is_number)
m2 = sp.solve(m1, mm)[0]; be_, rh = sp.symbols('beta rho')
m3 = sp.numer(sp.together(Dy(m1).subs(mm, m2).subs({bb: be_*y, R3: rh*y**2})))
big = [x for x, _ in sp.factor_list(m3)[1] if x.has(rh)]; A = sp.Poly(big[0], rh); ok('Step 5, generic G: one relation, quadratic in rho', len(big) == 1 and A.degree() == 2)
A2, A1, A0 = A.all_coeffs()
ok("Step 5: A2 = -9Q(Q beta^2+4(G+2)beta+6G^2+14G+8)", sp.cancel(A2/(Qg*(Qg*be_**2+4*(Gg+2)*be_+6*Gg**2+14*Gg+8))).is_number)
ok("Step 5: where Q=0, A1 = const ((90G+108)beta+37G-18)", sp.cancel(sp.rem(sp.expand(A1), Qg, Gg)/((90*Gg+108)*be_+37*Gg-18)).is_number)

# ---------------------------------------------------------------- Step 6
p0 = 32003
gen = [strip(det3(*tower(2)[:3]), [P])]
for _ in range(4): gen.append(prim(D(gen[-1])))
ok(f'Step 6: F0..F4 have {[len(x) for x in gen]} terms and degree {[x.degrees()[6] for x in gen]} in L', len(gen[0]) == 231)
def rev(f):
    dg = f.degrees()[6]; return C.from_dict({m_[:6]+(dg-m_[6],): c for m_, c in f.terms()})
Rv = [rev(f) for f in gen]                                  # L -> 1/L
C2 = flint.fmpq_mpoly_ctx.get(['eps','u','v','w','z','c','G','L'], flint.Ordering.degrevlex)
ep, u, v, w, z, c, GG, LL = C2.gens(); o = 0*ep+1; O = 0*ep
def lead(f, x):
    f = f.compose(*[y_*o for y_ in x], ctx=C2); by = {}
    for mon, cf in f.terms(): by.setdefault(mon[0], {})[mon] = cf
    j = min(by); return j, C2.from_dict({(0,)+tuple(mo[1:]): cf for mo, cf in by[j].items()})
def dim_modp(vs, eqs): return saturated_dim(vs, eqs, [], ring=str(p0))
# residue points, G=7, H=0 (r stands for 3R)
at = lambda f, l=None: f.compose(0*H, b, 3*r, B, 0*G+7, m, L if l is None else l*ONE, ctx=C)
V = ['b','r','B','m','L']
FAM = {'C1': [r, m, B+7*b], 'C2': [m, r-3*b*b, B-14*b], 'F1': [b, B, L-49*r, m-63*r],
       'F23': [B, 3*r-b*b, 12*L-784*b*b, 6*m-6*L-112*b*b], 'F4': [b, r, m-L, B*B-3*L], '0': [b, r, B, m]}
FAMi = {'C1': [r, m, B+7*b], 'C2': [m, r-3*b*b, B-14*b], 'E': [b, B, 2*m-7*r], '0': [b, r, B, m]}
def same(I, F, vs):
    """the zero set of I modulo p is the union of the families"""
    ids = ''.join(f'ideal f{i}={",".join(show(x, p0) for x in f)};' for i, f in enumerate(F.values()))
    code = f'LIB "primdec.lib"; ring R={p0},({",".join(vs)}),dp; option(redSB);'
    code += f'ideal i={",".join(show(x, p0) for x in I)}; i=slimgb(i);' + ids
    code += 'ideal j=f0;' + ''.join(f'j=intersect(j,f{i});' for i in range(1, len(F)))
    code += 'j=std(j); ideal ra=std(radical(i)); print("A "+string(size(reduce(ra,j)))+" "+string(size(reduce(j,ra))));'
    return 'A 0 0' in singular(code, 300)
ok('Step 6: residue points, L finite: C1, C2, F1, F23, F4 and nothing else', same([at(f) for f in gen], FAM, V))
ok('Step 6: residue points, 1/L small: C1, C2, E and nothing else', same([at(f, 0) for f in Rv], FAMi, V[:4]))
# near the families; c is the free parameter of the family, at the residue H=0
near = {
 'C1':  ((O, c, 3*ep*u, -GG*c+ep*v, GG, ep*w, LL), gen, 'uvw', 2),
 'C2':  ((O, c, 3*(3*c*c+2*ep*v), 2*GG*c+ep*w, GG, GG*ep*v-2*c*ep*w-ep*ep*u*u, LL), gen, 'uvw', 2),
 'F1':  ((ep*z, O, 3*c, ep*v, GG, GG*GG*c+2*GG*c+ep*(u+w), GG*GG*c+ep*u), gen, 'uvwz', 2),
 'F23': ((O, 3*c, 3*(3*c*c+ep*u), ep*v, GG, 12*GG*GG*c*c+24*GG*c*c+ep*w, 12*GG*GG*c*c+ep*z), gen, 'uvwz', 1),
 'F4':  ((ep*z, O, 3*ep*u, 3*c, GG, 3*c*c+ep*v, 3*c*c+ep*w), gen, 'uvwz', 1),
 'C1, 1/L small': ((O, c, 3*ep*u, -GG*c+ep*v, GG, ep*w, O), Rv, 'uvw', 2),
 'C2, 1/L small': ((O, c, 3*(3*c*c+2*ep*v), 2*GG*c+ep*w, GG, GG*ep*v-2*c*ep*w-ep*ep*u*u, O), Rv, 'uvw', 2),
 'E':   ((O, ep*u, 6*c, ep*v, GG, GG*c+ep*w, ep*z), Rv, 'uvwz', 1)}
nm = ['eps','u','v','w','z','c','G','L']; G_ = sp.Symbol('G')
DET = {'F4': (5*G_**2+14*G_+12)**3, 'F23': G_**25*(1200*G_**3+4650*G_**2+5518*G_+2095), 'E': G_**15*(G_+1)*(2*G_+3)**4}
for name, (x, F, vs, order) in near.items():
    fs = [lead(f, x) for f in F[:4]]; assert all(j == order for j, _ in fs), name
    if order == 1:
        M = sp.Matrix([[sp.sympify(str(f.derivative(nm.index(t)).compose(o, o, o, o, o, o, GG, LL, ctx=C2)).replace('^', '**')) for t in vs] for _, f in fs])
        dt = sp.factor(M.det()); co = sp.cancel(dt/DET[name])
        ok(f'Step 6, near {name}: linear forms, determinant const*{DET[name]}, not 0 modulo p at G=7', co.is_number and int(dt.subs(G_, 7)) % p0 != 0)
    else:
        q_ = [f.compose(0*o, u, v, w, z, o, 7*o, LL, ctx=C2) for _, f in fs]
        code = f'ring R={p0},({",".join(vs)},L),dp; ideal i={",".join(show(f, p0) for f in q_)}; i=std(i); int j; int s=0;'
        code += ''.join(f'if (reduce({t}^12,i)!=0) {{s=s+1;}} ' for t in vs) + 'print("A "+string(s));'
        ok(f'Step 6, near {name}: quadratic forms, only the zero solution modulo p at G=7, for every L', 'A 0' in singular(code))
