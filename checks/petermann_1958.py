# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Petermann, Nucl. Phys. 5, 677 (1958): numerical values of his parameter integrals (2.3)-(2.4).

mu(E) is split into its three terms.  mu(J) is printed with the wrong overall sign: compare moment_IIc.py and
his own bound mu(J + second term of E) >= -1.26 in (3.13).  Needs numpy.  Run time about a minute.
"""
import numpy as np
def terms(u,v,t,w,x):
  z=x; s=1-u+u*v; b=(1-u+u*v*(1-t)); ba=b/s; b2=(1-u+u*v*(1-w*t))
  T=s/(u*t*s+w*(1-v)*b**2); Tp=w*s/(u*t*w*s+(1-v)*b2**2)
  Tz=s/(u*t*s+z*w*(1-v)*b**2); Tpz=w*s/(u*t*w*s+z*(1-v)*b2**2)
  Tj=w*(1-v)*s**3/(u*t*w*s+x*(1-v)*b2**2)**2; Tpj=w*x*s/(u*t*w*s+x*(1-v)*b2**2)
  g=1-w*(1-ba)
  return dict(A1=(1-u*u)*(1-w*ba)*T, A2=-(1-u)*(1-t)*w*s*T, B=(1-u)*s*w*ba*(1-w*ba)*T,
   D=-(1-u+u*u*v*(1-v))*w*(1-ba)*g*Tp, E1=-u*(1-u)*(1-w*ba)*T, E2=2*u*(1-u)*x*g*(1-x*g)*Tj, E3=-u*(1-u)*Tpj,
   F=-u*u*v*(1-v)*w*(1-ba)*g*Tpz-u*(1-u)*(1-v)*w*ba*(1-w*ba)*Tz, J=2*(1-u-u*u/2)*x*g*(1-x*g)*Tj)

# rank-1 lattice from generalized golden ratio (R_d sequence), random shifts
d=5; phi=2.0
for _ in range(60): phi=(1+phi)**(1/(d+1))
al=np.array([phi**-(j+1) for j in range(d)])
def run(N,sh):
  acc={}; 
  for st in range(0,N,2**21):
    n=np.arange(st,min(N,st+2**21))[:,None]; y=(sh+n*al)%1.0
    y=np.clip(y,1e-12,1-1e-12)
    X=y**4*(35-84*y+70*y*y-20*y**3); W=(140*y**3*(1-y)**3).prod(1)
    X=np.clip(X,1e-300,1-1e-16)
    for k,f in terms(*X.T).items(): acc[k]=acc.get(k,0)+(f*W).sum()
  return {k:a/N for k,a in acc.items()}
r=np.random.default_rng(1); R=[run(2**24,r.random(5)) for _ in range(8)]
tot=[]
for k in R[0]:
  a=np.array([q[k] for q in R]); print(k,round(a.mean(),6),'+-',round(a.std()/8**.5,6))
a=np.array([sum(q.values())-1.25 for q in R]); print('sum incl. H=-5/4:',a.mean(),'+-',a.std()/8**.5)
a=np.array([sum(q.values())-2*q['J']-1.25 for q in R]); print('same with mu(J) negated:',a.mean(),'+-',a.std()/8**.5)
print('Petermann 1957 closed form',-67/24+np.pi**2/18+np.pi**2/3*np.log(2)-.5*1.2020569031595942)
