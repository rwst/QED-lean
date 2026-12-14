# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Exact algebra of the 4x4 Dirac matrices in the conventions of Karplus and Kroll, with kappa = 1.

Matrices have polynomial entries.  The momentum transfer q = p1 - p2 is kept to first order.  dec(X) splits a matrix
element between on-shell spinors into gamma_mu, sigma_{mu nu} q_nu and q_mu.  Used by iic_to_petermann.py and iid.py.
"""
import sympy as sp
from sympy import QQ_I
from sympy.polys.rings import ring
K,e,a,b,l,k1,k2,k3,k4,u,v=ring('e a b l k1 k2 k3 k4 u v',QQ_I)     # q is of order e, and e^2 = 0
I=K(QQ_I(0,1)); one=K(1); zero=K(0); half=K(QQ_I(1,0)/2); R4=range(4)
def tr(x): return K.from_dict({m:c for m,c in x.items() if m[0]<2})
class M:
    """4x4 matrices with polynomial entries, stored as sparse rows, modulo e^2."""
    def __init__(s,r): s.r=[{j:x for j,x in p.items() if x} for p in r]
    def __add__(s,o): return M([{j:p.get(j,zero)+q.get(j,zero) for j in {*p,*q}} for p,q in zip(s.r,o.r)])
    def __sub__(s,o): return s+o*K(-1)
    def __mul__(s,o):
        if not isinstance(o,M): return M([{j:tr(x*o) for j,x in p.items()} for p in s.r])
        rows=[]
        for p in s.r:
            d={}
            for j,x in p.items():
                for c,y in o.r[j].items(): d[c]=d.get(c,zero)+x*y
            rows.append({c:tr(x) for c,x in d.items()})
        return M(rows)
    def zero(s): return not any(s.r)
    def get(s,i,j): return s.r[i].get(j,zero)
def msum(it):
    r=M([{}]*4)
    for x in it: r=r+x
    return r
Id=M([{i:one} for i in R4])
pauli=[[[zero,one],[one,zero]],[[zero,-I],[I,zero]],[[one,zero],[zero,-one]]]
G=[M([{2+j:-I*s[i][j] for j in (0,1)} for i in (0,1)]+[{j:I*s[i][j] for j in (0,1)} for i in (0,1)])
   for s in pauli]+[M([{i:one if i<2 else -one} for i in R4])]
for m in R4:
    for n in R4: assert (G[m]*G[n]+G[n]*G[m]-Id*K(2*(m==n))).zero()
sl=lambda p: msum(G[i]*p[i] for i in R4)
dot=lambda p,q: tr(sum((x*y for x,y in zip(p,q)),zero))
sg=lambda m,n:(G[m]*G[n]-G[n]*G[m])*(-I*half)
p1=[e*half,zero,zero,I]; p2=[-e*half,zero,zero,I]; q=[e,zero,zero,zero]
assert dot(p1,p1)==K(-1) and dot(p2,p2)==K(-1)
L=sl(p1)*I-Id; R=sl(p2)*I-Id
assert (L*(sl(p1)*I+Id)).zero() and ((sl(p2)*I+Id)*R).zero()
def split(X):
    r=[]
    for m in R4:
        Y=L*X[m]*R
        for i in R4:
            for j in R4:
                y=Y.get(i,j)
                r.append((K.from_dict({k:c for k,c in y.items() if k[0]==0}),
                          K.from_dict({(0,)+k[1:]:c for k,c in y.items() if k[0]==1})))
    return r
B1=split(G); B2=split([msum(sg(m,n)*q[n] for n in R4) for m in R4]); B3=split([Id*q[m] for m in R4])
assert not any(x[0] for x in B2+B3)
i1=next(i for i in range(64) if B1[i][0]); B23=[(x[1],y[1]) for x,y in zip(B2,B3)]
i2,i3=next((i,j) for i in range(64) for j in range(64) if B23[i][0]*B23[j][1]-B23[i][1]*B23[j][0])
inv=lambda x: K(QQ_I(1,0)/x.coeff(1))
def dec(X):
    """X_mu = F gamma_mu + S sigma_{mu nu} q_nu + H q_mu between spinors, to first order in q.  Checks all 64 entries."""
    y=split(X); F=y[i1][0]*inv(B1[i1][0]); r=[v[1]-F*w[1] for v,w in zip(y,B1)]
    d=inv(B23[i2][0]*B23[i3][1]-B23[i2][1]*B23[i3][0])
    s=(r[i2]*B23[i3][1]-B23[i2][1]*r[i3])*d; h=(B23[i2][0]*r[i3]-r[i2]*B23[i3][0])*d
    for i in range(64): assert y[i][0]==F*B1[i][0] and r[i]==s*B23[i][0]+h*B23[i][1]
    return F,s,h
# S_j = i gamma.(p - k) - 1, the numerator of an electron propagator with the denominator (p - k)^2 + 1
S=lambda p,k: sl([x-y for x,y in zip(p,k)])*I-Id
il=K.gens.index(l)
def l2(X):
    """Coefficient of l^2 in the entries of X."""
    return M([{j:K.from_dict({m[:il]+(0,)+m[il+1:]:c for m,c in x.items() if m[il]==2}) for j,x in p.items()} for p in X.r])
def magnetic(f):
    """Magnetic part of f(k, mu) at k = a p1 + b p2 + l:  (S0, S2) for S0 + S2 l^2,  with  l_mu l_nu -> l^2 delta_mn/4."""
    Q=[a*x+b*y for x,y in zip(p1,p2)]
    n0=dec([f(Q,m) for m in R4])
    n2=dec([msum(l2(f([x+(l if i==al else zero) for i,x in enumerate(Q)],m)) for al in R4)*(half*half) for m in R4])
    return n0[1].as_expr(),n2[1].as_expr()
