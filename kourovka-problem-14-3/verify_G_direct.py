# Independent audit: construct u,w in Z[G] directly from formulas and verify
# centrality (generators), u*w=1, u*=z u, integrality.
from collections import defaultdict
import itertools, time
t0=time.time()
POW3=[pow(3,j,16) for j in range(16)]
def pmul(a,b):
 i1,j1=a;i2,j2=b;j=j1+j2
 return ((i1+i2*POW3[j1]+(8 if j>=16 else 0))%16,j%16)
def pinv(g):
 for x in [(i,j) for i in range(16) for j in range(16)]:
  if pmul(g,x)==(0,0): return x
PINV={(i,j):pinv((i,j)) for i in range(16) for j in range(16)}
def zr_mul(a,b):
 r=defaultdict(int)
 for k1,v1 in a.items():
  for k2,v2 in b.items(): r[pmul(k1,k2)]+=v1*v2
 return {k:v for k,v in r.items() if v}
def zr_pow(a,n):
 r={(0,0):1};base=a
 while n:
  if n&1: r=zr_mul(r,base)
  base=zr_mul(base,base);n>>=1
 return r
def zr_conj(g,a):
 gi=PINV[g];return {pmul(pmul(g,k),gi):v for k,v in a.items()}
uplus_list=[-4,-3,1,3,6,3,1,-3,-4,-3,-1,3,3,3,-1,-3]
uplus_inv_list=[-4,3,1,-3,3,-3,1,3,-4,3,-1,-3,6,-3,-1,3]
u_plus={(i,0):c for i,c in enumerate(uplus_list) if c}
u_plus_inv={(i,0):c for i,c in enumerate(uplus_inv_list) if c}
def build_uP(inv=False):
 d=defaultdict(int);d[(0,0)]+=-4;d[(8,0)]+=-4
 d[(2,0)]+=1;d[(6,0)]+=1;d[(10,0)]+=-1;d[(14,0)]+=-1
 if not inv: d[(0,8)]+=6;d[(8,8)]+=3
 else: d[(8,8)]+=6;d[(0,8)]+=3
 sgn=-1 if inv else 1
 for hi in (4,12):
  for aj,c in ((2,-1),(6,1),(10,1),(14,-1)): d[(hi,aj)]+=sgn*3*c
 return {k:v for k,v in d.items() if v}
v_plus=zr_pow(u_plus,27); v_plus_inv=zr_pow(u_plus_inv,27)
U_P=zr_pow(build_uP(),27); U_P_inv=zr_pow(build_uP(True),27)
print('supports v+,UP',len(v_plus),len(U_P), 'maxcoef',max(abs(x) for x in v_plus.values()),max(abs(x) for x in U_P.values()))
# F81
def fadd(x,y): return tuple((x[i]+y[i])%3 for i in range(4))
def fneg(x): return tuple((-x[i])%3 for i in range(4))
def fmul(x,y):
 c=[0]*7
 for i in range(4):
  for j in range(4): c[i+j]=(c[i+j]+x[i]*y[j])%3
 for deg in (6,5,4):
  val=c[deg]
  if val: c[deg-3]=(c[deg-3]+val)%3;c[deg-4]=(c[deg-4]+val)%3;c[deg]=0
 return tuple(c[:4])
def fpow(x,n):
 r=(1,0,0,0)
 while n:
  if n&1: r=fmul(r,x)
  x=fmul(x,x);n>>=1
 return r
V=list(itertools.product(range(3),repeat=4)); V0=(0,0,0,0); V1=(1,0,0,0)
gamma=next(x for x in V if x!=V0 and fpow(x,80)==V1 and fpow(x,40)!=V1 and fpow(x,16)!=V1)
omega=fpow(gamma,5); omega_inv=fpow(omega,15)
assert fpow(omega,16)==V1 and fpow(omega,8)==(2,0,0,0)
basis=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
M=[fmul(omega_inv,b) for b in basis]
def act_dual(y): return tuple(sum(y[i]*M[j][i] for i in range(4))%3 for j in range(4))
seen={V0};orbits=[]
for y in V:
 if y in seen: continue
 orb=[];cur=y
 for _ in range(16): orb.append(cur);seen.add(cur);cur=act_dual(cur)
 orbits.append(orb)
S=[set() for _ in range(4)]
for orb in orbits:
 for j in range(4):
  for k in range(4): S[j].add(orb[j+4*k])
E81=[]
for j in range(4):
 ej={}
 for v in V:
  c0=sum(1 for y in S[j] if sum(y[i]*v[i] for i in range(4))%3==0)
  c1=sum(1 for y in S[j] if sum(y[i]*v[i] for i in range(4))%3==1)
  ej[v]=c0-c1
 E81.append(ej)
E81V={v:1 for v in V}
# G element (v,p); u = v_plus + sum_j e_j(a^j(v+)-v+) + e_V(U_P-v+)
def build(A_list, UP):
 # A_list[j]=a^j(v+) or inverse; base=A_list[0]
 u=defaultdict(int)
 for p,c in A_list[0].items(): u[(V0,p)]+=c
 for j in range(1,4):
  diff=defaultdict(int)
  for p,c in A_list[j].items(): diff[p]+=c
  for p,c in A_list[0].items(): diff[p]-=c
  for p,c in diff.items():
   assert c%81==0, (j,p,c)
   if c==0: continue
   for v,ec in E81[j].items():
    if ec: u[(v,p)]+=ec*(c//81)
 diff=defaultdict(int)
 for p,c in UP.items(): diff[p]+=c
 for p,c in A_list[0].items(): diff[p]-=c
 for p,c in diff.items():
  assert c%81==0
  if c==0: continue
  for v in V: u[(v,p)]+=c//81
 return {k:v for k,v in u.items() if v}
A=[zr_conj((0,j),v_plus) for j in range(4)]
B=[zr_conj((0,j),v_plus_inv) for j in range(4)]
u=build(A,U_P); w=build(B,U_P_inv)
print('support u,w',len(u),len(w),'maxcoef',max(abs(x) for x in u.values()))
omega_pow=[fpow(omega,j) for j in range(16)]
def gmul(g1,g2):
 v1,p1=g1;v2,p2=g2
 return (fadd(v1,fmul(omega_pow[p1[1]],v2)),pmul(p1,p2))
def ginv(g):
 v,p=g;pi=PINV[p]
 # (v,p)(x,pi)=0 => x = -rho(p)^-1 v = -omega^-j v
 return (fneg(fmul(fpow(omega_inv,p[1]),v)),pi)
# star: u* = z u, z=(0,(8,0))
star=defaultdict(int)
for g,c in u.items(): star[ginv(g)]+=c
zu={(v,pmul((8,0),p)):c for (v,p),c in u.items()}
print('u* == z u:', dict(star)==zu)
# centrality: conjugation by generators h,a and V basis
def conj(gen,x):
 gi=ginv(gen);return {gmul(gmul(gen,g),gi):c for g,c in x.items()}
gens=[(V0,(1,0)),(V0,(0,1))]+[(b,(0,0)) for b in basis]
for gen in gens:
 print('central wrt',gen,conj(gen,u)==u,conj(gen,w)==w)
# u*w
prod=defaultdict(int)
for g1,c1 in u.items():
 for g2,c2 in w.items():
  prod[gmul(g1,g2)]+=c1*c2
prod={k:v for k,v in prod.items() if v}
print('u*w == 1:',prod=={(V0,(0,0)):1},'support prod',len(prod))
# Z(G) direct
ZG=[]
for v in V:
 for i in range(16):
  for j in range(16):
   g=(v,(i,j))
   if all(gmul(g,gen)==gmul(gen,g) for gen in gens): ZG.append(g)
print('Z(G)=',ZG)
print('elapsed',round(time.time()-t0,1))
