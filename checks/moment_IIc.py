# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Magnetic moment of diagram IIc from Karplus-Kroll (42) with the corrected sign in (31).

Numerical, in units of (alpha/pi)^2, kappa = 1.  The terms A1..J are those of Petermann, Nucl. Phys. 5, 677
(1958), Eq. (2.2).  They are reduced here from the Dirac algebra; his parameter integrals (2.3)-(2.4) are not
used, and no literature value enters.  H is the only infrared term: -5/4 - (1/2) ln(lambda^2/kappa^2), by hand.
With the printed sign of (31) the term B changes sign.  Needs numpy.  Run time about a minute.
"""
import numpy as np, itertools
I2=np.eye(2); Z=np.zeros((2,2)); s=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]).astype(complex)]
G=[np.block([[Z,-1j*x],[1j*x,Z]]) for x in s]+[np.diag([1,1,-1,-1]).astype(complex)]
Id=np.eye(4); sl=lambda a: sum(a[i]*G[i] for i in range(4)); R4=range(4)
sig=lambda m,n:(G[m]@G[n]-G[n]@G[m])*(-.5j)
on=lambda v: np.array([*v,1j*np.sqrt(1+np.dot(v,v))]); e=1e-4
p1=on(np.array([.3,e,0])); p2=on(np.array([.3,0,e])); q=p1-p2
P1=1j*sl(p1)-Id; P2=1j*sl(p2)-Id
f=lambda M: np.concatenate([(P1@M(m)@P2).ravel() for m in R4])
Bas=np.stack([f(lambda m:G[m]),f(lambda m:sum(sig(m,n)*q[n] for n in R4)/e),f(lambda m:q[m]*Id/e)],1); Pin=np.linalg.pinv(Bas)
def mag(M): 
  y=f(M); c=Pin@y; assert np.abs(Bas@c-y).max()<1e-8, np.abs(Bas@c-y).max(); return c[1]/e
S=lambda k,p: 1j*sl(p-k)-Id     # propagator numerators; linear in k
# X_nu(k): what stands to the right of gamma_mu (S2 included or cancelled); all with kappa=1
terms={ # name: (N(m,k), denominators)
 'A1':lambda k,m:sum(G[n]@S(k,p1)@G[m]@G[n] for n in R4),
 'A2':lambda k,m:1j*sum((2*p2[n]-k[n])*G[n]@S(k,p1)@G[m] for n in R4),
 'A3':lambda k,m:1j*sum(k[n]*G[n]@S(k,p1)@G[m] for n in R4),
 'G1':lambda k,m:sum(G[n]@S(k,p1)@G[m]@S(k,p2)@G[n] for n in R4),
 'C': lambda k,m:1j*sum(k[n]*G[n]@S(k,p1)@G[m]@S(k,p2) for n in R4),
 'E': lambda k,m:-sum(G[n]@S(k,p1)@G[m]@S(k,p2)@(G[n]@sl(k)-sl(k)@G[n])*(-.5j) for n in R4)}
mon=[(i,j) for i in range(4) for j in range(4-i)]
pts=[(i/3,j/3) for i in range(4) for j in range(4-i)]; V=np.linalg.inv(np.array([[a**i*b**j for i,j in mon] for a,b in pts]))
E4=np.eye(4)
def polys(N):
  n0=V@np.array([mag(lambda m:N(a*p1+b*p2,m)) for a,b in pts])
  # contraction k_al k_be -> delta/4 k^2 : second difference (cubic in k, so symmetric difference is exact)
  def quad(Q): return lambda m: sum((N(Q+d,m)+N(Q-d,m)-2*N(Q,m))/2 for d in E4)/4
  n2=V@np.array([mag(quad(a*p1+b*p2)) for a,b in pts]); return n0,n2
pol={k:polys(N) for k,N in terms.items()}
for k in pol:
  for c,nm in zip(pol[k],('k0','k2')): print(k,nm,{mn:complex(np.round(z,4)) for mn,z in zip(mon,c) if abs(z)>1e-5})
ev=lambda c,a,b: sum((z.real)*a**i*b**j for (i,j),z in zip(mon,c) if abs(z)>1e-5)
for k in pol: assert max(abs(z.imag) for c in pol[k] for z in c)<1e-5,k
def I3(name,a,b,D):  # 2*int_simplex * N0 /(2D);  common factor pi^2
  return ev(pol[name][0],a,b)/D
def I4(name,a,b,D):  # 6*int_simplex*(N0/(6D^2)+N2/(3D))
  return ev(pol[name][0],a,b)/D**2+2*ev(pol[name][1],a,b)/D
def integrand(u,v,y1,y2,y3):
  W=u/(u*v*(1-u*v)); r=(1-u)/(1-u*v); M=u/(v*(1-u*v)); c=1-u-u*u/2; o={}
  # simplex maps. n=3 with photon: weights x1 (D1), y (c); rest photon
  def tri(M):  # with k^2, D1, c
    S_=y1; x1=S_*(1-y2); y=S_*y2; a,b=x1,y*r; return a,b,(a+b)**2+y*M,S_
  def tri2(M): # D1, D2, c  (sum=1)
    S_=y1; y=1-S_; x1=S_*y2; x2=S_*(1-y2); a,b=x1,x2+y*r; return a,b,(a+b)**2+y*M,S_
  def tet(M):  # k^2, D1, D2, c
    S_=y1; T_=y2; y=S_*(1-T_); x1=S_*T_*y3; x2=S_*T_*(1-y3); a,b=x1,x2+y*r; return a,b,(a+b)**2+y*M,S_**2*T_
  a,b,D,J=tri(M)
  o['A1']=W*(1-u*u)*J*I3('A1',a,b,D); o['A2']=W*(1-u)*(1-u*v)*J*I3('A2',a,b,D); o['A3']=W*(1-u+2*u*v)*(1-u*v)*J*I3('A3',a,b,D)
  # B: -(1-u)(1-uv) gamma_nu D2 -> S2 numerator kept, D2 cancelled
  o['B']=-W*(1-u)*(1-u*v)*J*I3('G1',a,b,D)
  a,b,D,J=tri2(M); o['D']=W*(1-u+u*u*v*(1-v))*J*I3('G1',a,b,D)
  a,b,D,J=tet(M)
  o['C']=W*u*(1+u)*(1-2*v)*J*I4('C',a,b,D); o['E']=W*u*(1-u)*J*I4('E',a,b,D); o['J']=W*2*c*J*I4('G1',a,b,D)
  z=y3; Wz=W/z; a,b,D,J=tri2(M/z); F=Wz*u*u*v*(1-v)*J*I3('G1',a,b,D); a,b,D,J=tri(M/z); o['F']=F+Wz*u*(1-u)*v*J*I3('G1',a,b,D)
  return {k:-.5*x for k,x in o.items()}
d=5; phi=2.0
for _ in range(60): phi=(1+phi)**(1/(d+1))
al=np.array([phi**-(j+1) for j in range(d)])
def run(N,sh):
  acc={}
  for st in range(0,N,2**20):
    n=np.arange(st,min(N,st+2**20))[:,None]; y=np.clip((sh+n*al)%1.0,1e-4,1-1e-4)
    X=y**4*(35-84*y+70*y*y-20*y**3); Wt=(140*y**3*(1-y)**3).prod(1)
    for k,g in integrand(*X.T).items(): acc[k]=acc.get(k,0)+(g*Wt).sum()
  return {k:a/N for k,a in acc.items()}
r=np.random.default_rng(1); R=[run(2**23,r.random(5)) for _ in range(8)]
for k in R[0]:
  a=np.array([z[k] for z in R]); print(k,round(a.mean(),5),'+-',round(a.std()/8**.5,5))
a=np.array([sum(z.values())-1.25 for z in R]); print('TOTAL (H=-5/4-ln(lambda^2)/2, log dropped):',a.mean(),'+-',a.std()/8**.5)
print('Petermann 1957:',-67/24+np.pi**2/18+np.pi**2/3*np.log(2)-.5*1.2020569031595942)
b=np.mean([z['B'] for z in R]); print('with (31) as printed:',a.mean()-2*b)
