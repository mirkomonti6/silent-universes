src=open('n9.py').read().split("if __name__")[0]; exec(src)
MM={I:CR.from_dict({e:fmpq(*z) for e,z in f.items()}) for I,f in pickle.load(open('n9.pkl','rb')).items()}
f0=MM[(0,1,2,3)]; F=[f0]
for _ in range(5): F.append(prim(DR(F[-1])))
gens=F+[MM[I] for I in MM if I not in((0,1,2,3),)]
def ch(f): return prim(f.compose(Hh,b1,r1,B1,G1c,1+0*Hh,ctx=CR))
def ms(n,g,vs='H,b,r,B,G',pr=1073741789): open(n,'w').write(vs+f'\n{pr}\n'+',\n'.join(str(ch(y)) for y in g)+'\n')
print([(w3(f),len(f.to_dict()),f.total_degree()) for f in gens])
ms('na.ms',gens); ms('nb.ms',gens,'G,B,r,b,H'); ms('nc.ms',F+[MM[(0,1,2,4)],MM[(0,1,3,4)],MM[(0,2,3,4)]],'r,G,B,H,b')
