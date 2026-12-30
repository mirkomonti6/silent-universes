"""Step 6 of the paper. G not constant and dimension >= 2 is impossible unless k1 k2 k3 = 0.
usage: c4_fibre.py exact | const | <slice S1|S2|S3|S4> [prime G0 c]
exact : statements over Q (G symbolic); const : all ratios constant; slice : finite computation mod a prime at G=G0."""
import sys
from base import *
mode = sys.argv[1]
GEN = generators()
def orders(f, w):                       # weighted order -> part
    o = {}
    for mon, c in f.terms():
        k = sum(w.get(n, 0)*e for n, e in zip(N, mon)); o.setdefault(k, {})[tuple(mon)] = c
    return {k: C.from_dict(v) for k, v in o.items()}
def topL(f):                            # multiply by lam^deg, lam=1/L: exponent of L becomes exponent of lam
    s = f.degrees()[6]; o = {}
    for mon, c in f.terms():
        mm = list(mon); mm[6] = s-mm[6]; o[tuple(mm)] = c
    return C.from_dict(o)
def shifts(f, which, Gv=None):
    """local coordinates; the new small variables sit in the slots r,m,B (C1,C2) or b,B,r,L (E3).  Multiplied by powers of G when G is symbolic"""
    if which == 'C1': return subs(f, B=B-G*b)                                  # B -> B+Gb small
    dg = f.degrees()[2]                                                        # degree in r
    def hom(num):                                                              # r = num/G, multiplied by G^dg
        o = Z; pw = [ONE]
        for _ in range(dg): pw.append(pw[-1]*num)
        for mon, c in f.terms():
            e = mon[2]; mm = list(mon); mm[2] = 0; o += C.from_dict({tuple(mm): c})*pw[e]*G**(dg-e)
        return o
    if which == 'C2': f_ = hom(9*G*b*b + r + 12*b*(B-2*G*b) + 6*m); return subs(f_, B=B+2*G*b) # r=9b^2+(u+12 b beta+6m)/G
    if which == 'E3': return hom(6*m + r)                                      # r = (6m+rho)/G
WT = {'C1': dict(r=1, m=1, B=1), 'C2': dict(r=2, m=1, B=1), 'E3': dict(b=1, B=1, r=1, L=1)}
LOW = {'C1': 2, 'C2': 2, 'E3': 1}
if mode == 'exact':
    for w in ('C1', 'C2'):
        lo = [min(orders(shifts(f, w), WT[w])) for f in GEN]; ok(f'{w}: every generator has order >= 2 (identically in H,b,G,L): {lo}', min(lo) >= 2)
    lo = [min(orders(subs(topL(shifts(f, 'E3')), m=1), WT['E3'])) for f in GEN]; ok(f'E3: order >= 1: {lo}', min(lo) >= 1)
    # known families: k_i=0, s_i=L, s_j=L+k_j w, s_l=L-k_l w, w^2=3L; in these coordinates they are graphs
    fams = {'1': dict(H=-2*b, B=-G*b, L=third*G*G*r, m=third*G*G*r + 2*third*G*r),
            '2/3': dict(r=(H-b)**2, B=Fr(1,2)*G*H, L=Fr(1,12)*G*G*(4*b-H)**2, m=(Fr(1,12)*G*G+Fr(1,6)*G)*(4*b-H)**2),
            '4': dict(H=-2*b, r=9*b*b, L=third*gb*gb, m=third*gb*gb-2*b*gb)}   # k1=k3=0, inside the excluded set P=0
    c2 = flint.fmpq_mpoly_ctx.get(['H','b','q','G'], flint.Ordering.degrevlex); H_, b_, q_, G_ = c2.gens(); z0 = 0*H_
    up = lambda f, r_=None: f.compose(H_, b_, z0+(q_*q_ if r_ is None else r_), z0, G_, z0, z0, ctx=c2)
    for nme, i, j, l, w_, qv in (('1', 0, 1, 2, G_*q_, q_), ('2/3', 2, 0, 1, None, H_-b_)):
        F = fams[nme]; h = lambda f: up(subs(f, **F)).compose(H_, b_, qv, G_, ctx=c2)
        Hv, bv, Bv, mv, Lv = (h(x) for x in (H, b, B, m, L)); sg = [2*bv, -bv+qv, -bv-qv]; tr = sum((x*x for x in sg), z0)
        k = [Hv+x for x in sg]; s = [Bv*x+G_*(x*x-tr*third)+mv for x in sg]
        w_ = G_*(k[j]-k[l])*Fr(1,2)
        ok(f'family {nme}: k_i=0, s_i=L, s_j=L+k_j w, s_l=L-k_l w, w^2=3L', k[i] == 0 and s[i] == Lv and s[j] == Lv+k[j]*w_ and s[l] == Lv-k[l]*w_ and w_*w_ == 3*Lv)
    for nme, F in fams.items():
        ok(f'family {nme}: all generators vanish on it', all(subs(f, **F) == 0 for f in GEN))
    ok('family 1: all first derivatives of the generators vanish on it, so J is in I(F1)^2', all(subs(f.derivative(v), **fams['1']) == 0 for f in GEN for v in range(7)))
    sys.exit()
if mode == 'const':
    # all ratios constant on Z_eta, L free: every coefficient of L vanishes
    GC = []
    for f in GEN:
        d_ = {}
        for mon, c in f.terms(): mm = list(mon); e = mm[6]; mm[6] = 0; d_.setdefault(e, {})[tuple(mm)] = c
        GC += [prim(C.from_dict(v)) for v in d_.values()]
    GC = sorted(GC, key=lambda f: (f.total_degree(), len(f)))[:14]
    a, _ = saturated_dim(['H','r','B','m'], [subs(f, b=1) for f in GC], [subs(z, b=1) for z in (r, m, P)], ring='(0,G)', timeout=55); ok('b=1, over Q(G): empty', a == -1)
    a, I = saturated_dim(['H','r','B','m','G'], [subs(f, b=0) for f in GC], [r, m, G, B], timeout=55); ok('b=0: B=0 (then s2=s3), excluded', a == -1)
    sys.exit()
p, G0, cc = (list(map(int, sys.argv[2:5])) if len(sys.argv) > 2 else (32003, 7, 5))
sl = {'S1': H-cc*b, 'S2': H-cc*B, 'S3': H*H-cc*(r+B*B), 'S4': H*H-cc*m}[mode]
def sp(f): return show(subs(f, G=G0), p)
fs = [sp(f) for f in GEN]; assert '0' not in fs
R6 = f'LIB "primdec.lib"; ring R={p},(H,b,r,B,m,L),dp;\n'
c1 = f'ideal c1=r,m,B+{G0}*b,{sp(sl)}; '; c2_ = f'ideal c2=r-9*b^2,m,B-{2*G0}*b,{sp(sl)}; '
pinf = 'ideal pinf=H,b,r,B,m; '
# 4a: all points of the special fibre on the slice, in weighted projective space (cones in 6 variables)
famI = {1: ['H+2*b', f'B+{G0}*b', f'3*L-{G0**2}*r', f'3*(m-L)-{2*G0}*r'],
        2: ['r-(H-b)^2', f'2*B-{G0}*H', f'12*L-{G0**2}*(4*b-H)^2', f'6*(m-L)-{G0}*(4*b-H)^2'],
        3: ['H+2*b', 'r-9*b^2', f'3*L-(B-{2*G0}*b)^2', f'm-L+2*b*(B-{2*G0}*b)']}
defs = ''
code = R6 + defs + c1 + c2_ + pinf + 'ideal i=' + ',\n'.join(fs) + ',' + sp(sl) + ''';
i=std(slimgb(i)); print("DIM "+string(dim(i)));
list l=minAssGTZ(i); int j; ideal q;
ideal f1=''' + ','.join(famI[1]) + '; ideal f2=' + ','.join(famI[2]) + '; ideal f3=' + ','.join(famI[3]) + f''';
ideal lc,h,fl; int dg,ml,mf,w,ex;
for(j=1;j<=size(l);j++){{ q=std(l[j]);
 if(size(reduce(c1,q))==0 or size(reduce(c2,q))==0){{ print("CURVE "+string(dim(q))); }}
 else {{ if(size(reduce(pinf,q))==0){{ print("PINF "+string(dim(q))); }}
 else {{ w=0; if(size(reduce(f1,q))==0){{w=1;}} if(size(reduce(f2,q))==0){{w=10*w+2;}} if(size(reduce(f3,q))==0){{w=10*w+3;}}
  print("POINT dim "+string(dim(q))+" fam "+string(w)+" L=0:"+string(int(reduce(L,q)==0)));
  q=std(q+ideal(L-1)); dg=vdim(q); h=i+ideal(L-1); ex=4; ml=-1; mf=-2; 
  while(ml<>mf){{ ml=vdim(std(h+q^ex)); ex=ex+1; mf=vdim(std(h+q^ex)); }}
  if(w==1){{fl=f1;}} if(w==2){{fl=f2;}} if(w==3){{fl=f3;}} fl=fl+ideal({sp(sl)},L-1);

  print("  degree "+string(dg)+" length "+string(ml)+" family length "+string(vdim(std(fl+q^2)))+" "+string(vdim(std(fl+q^3))));
 }} }} }}'''
out = singular(code, 170)
curves = re.findall(r'CURVE (\d)', out); pts = re.findall(r'POINT dim (\d) fam (\d+) L=0:(\d)\s+degree (\d+) length (\d+) family length (\d+) (\d+)', out)
print(f'    slice {mode}, p={p}, G={G0}, c={cc}: {len(curves)} curve components, {len(re.findall("PINF",out))} point at infinity component(s), {len(pts)} isolated point classes')
assert out.count('POINT') == len(pts), out
for dm, fam_, l0, dg, ln, f2_, f3_ in pts:
    dm, fam_, l0, dg, ln, f2_, f3_ = map(int, (dm, fam_, l0, dg, ln, f2_, f3_))
    good_ = dm == 1 and l0 == 0 and fam_ in (1, 2, 3) and f2_ == f3_ == dg and ln == (5 if fam_ == 1 else 1)*dg
    ok(f'isolated point of degree {dg}: simple point of family { {1: "1", 2: "2/3", 3: "4"}[fam_] if fam_ in (1,2,3) else "?"}, multiplicity {ln//dg}', good_)
# needed for L=infinity: the coefficient of the top power of L does not vanish identically at G0 mod p
def degL(f, spec):
    e = [mon[6] for mon, c in (subs(f, G=G0) if spec else f).terms() if not spec or int(Fr(c).p) % p]
    return max(e)
ok('degree in L does not drop at G=G0 mod p', all(degL(f, True) == degL(f, False) for f in GEN))
# 4b: leading forms at the curves, at infinity
ring5 = f'LIB "primdec.lib"; ring R={p},(H,b,r,B,m,L),dp;\n'
def lead(which, inf):
    o = []
    for f in GEN:
        g = subs(shifts(f, which), G=G0)
        if which == 'E3': g = subs(topL(g), m=1)
        else:
            g = subs(g, b=1)
            if inf: g = subs(topL(g), L=0)
        g = C.from_dict({mm: c for mm, c in ((tuple(mm), c) for mm, c in g.terms()) if int(Fr(c).p) % p})
        od = orders(g, WT[which]); assert min(od) >= LOW[which]
        if LOW[which] in od: o.append(od[LOW[which]])
    return o
def slice_at(which):
    x = {'C1': dict(b=1, r=0, B=-G0, m=0), 'C2': dict(b=1, r=9, B=2*G0, m=0), 'E3': dict(b=0, B=0, r=Fr(6, G0), m=1)}[which]
    return subs(sl, **x)
def only_zero(which, inf, small):
    e = [show(f, p) for f in lead(which, inf)] + [show(slice_at(which), p)]
    used = 'H,L,' if which != 'E3' and not inf else 'H,'
    sm = ','.join(small)
    c_ = f'ring R={p},({used}{sm}),dp; ideal i=' + ',\n'.join(e) + f'; i=std(slimgb(i)); ideal z={sm}; int j; int good=1; for(j=1;j<=ncols(z);j++){{ if(reduce(z[j]^8,i)<>0){{good=0;}} }} print("GOOD "+string(good)+" "+string(dim(i)));'
    o_ = singular(c_, 60); return 'GOOD 1' in o_, o_.strip()
for which, inf in (('C1', 0), ('C2', 0), ('C1', 1), ('C2', 1), ('E3', 1)):
    small = ['b', 'B', 'r', 'L'] if which == 'E3' else ['r', 'B', 'm']
    g_, o_ = only_zero(which, inf, small); ok(f'{which}{" with L->infinity" if inf else ""}: leading forms have only the zero solution   [{o_}]', g_)
# 4c: directions at the point at infinity (H=b=r=B=m=0, L=1): leading = top-L forms (natural weights)
tl = []
for f in GEN:
    g = subs(topL(subs(f, G=G0)), L=0); tl.append(show(g, p))
code = f'LIB "primdec.lib"; ring R={p},(H,b,r,B,m),dp; {c1}{c2_} ideal e3=b,B,{G0}*r-6*m,{sp(sl)}; ideal i=' + ',\n'.join(tl) + ',' + sp(sl) + ''';
i=std(slimgb(i)); list l=minAssGTZ(i); int j; ideal q; for(j=1;j<=size(l);j++){ q=std(l[j]);
if(size(reduce(c1,q))==0 or size(reduce(c2,q))==0 or size(reduce(e3,q))==0 or size(reduce(ideal(H,b,r,B,m),q))==0){print("IN");}else{print("OUT");q;} }'''
o_ = singular(code, 60); ok(f'directions at infinity: only C1, C2, E3 ({o_.count("IN")} components)', 'OUT' not in o_ and 'IN' in o_)
