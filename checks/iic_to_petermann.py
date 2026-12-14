# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""From Karplus-Kroll (42), with the corrected sign in (31), to the parameter integrals (2.3)-(2.4) of Petermann, Nucl.
Phys. 5, 677 (1958), for the magnetic moment of diagram IIc.  Exact: no floating-point number enters, and no published
value of the moment is used.  Every step is an assertion.  The text is in notes/IIc-parameter-integrals.tex.

Units kappa = 1.  Momentum transfer q = p1 - p2, kept to first order.  Needs sympy.  Run time about 20 seconds.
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

print('1. Gordon identity: gamma_mu = (p1+p2)_mu/(2i) - (1/2) sigma_{mu nu} q_nu')
assert dec([Id*(p1[m]+p2[m]) for m in R4])==(I*2,I,zero)
F2=lambda S_: -2*S_      # so S sigma_{mu nu} q_nu is the anomalous moment -2S, in units of the Dirac moment

S=lambda p,k: sl([x-y for x,y in zip(p,k)])*I-Id

print('2. (42) with (31): the bracket acting on the electron at rest, as a sum of terms (Lean: K31_mul_spinor)')
k=[k1,k2,k3,k4]; S1=S(p1,k); S2=S(p2,k); ks=sl(k); kk=dot(k,k); D1=kk-dot(p1,k)*2; D2=kk-dot(p2,k)*2
pp=[x-y for x,y in zip(p2,k)]          # p' = p2 - k,  p'' = p2
A_=sl(pp)*I+Id; B_=sl(p2)*I+Id
def K31(n,sign):
    P=pp[n]+p2[n]; D=pp[n]-p2[n]
    return (A_*G[n]*B_*(1-u)
     - A_*(G[n]*(1-u**2)+Id*(I*(1-u)*(1-u*v)*P)-Id*(I*(1-u+2*u*v)*(1-u*v)*D))
     - (G[n]*(1-u**2)+Id*(I*(1-u+u*v)*(1-u)*P)+Id*(I*(1-u+u*v)*(1+u-2*u*v)*D))*B_
     + G[n]*(sign*(1-u)*((dot(pp,pp)+one)*(1-u*v)+(dot(p2,p2)+one)*(1-u+u*v)))
     - Id*(I*D*u*(1+u)*(1-2*v)) + G[n]*(kk*(1-u+u**2*v*(1-v)))
     - (G[n]*ks-ks*G[n])*(u*(1-u)*(-I*half)))
for n in R4:
    # S2 K = D2 (A1 + A2 + A3) + S2 (B + C + D + E);  C and A3 are proportional to k_nu
    rest=S2*G[n]*(-(1-u)*(1-u*v)*D2+kk*(1-u+u**2*v*(1-v)))+S2*(I*k[n]*u*(1+u)*(1-2*v))
    can=G[n]*(1-u**2)+Id*(I*(1-u)*(1-u*v)*(2*p2[n]-k[n]))+Id*(I*(1-u+2*u*v)*(1-u*v)*k[n])
    # S2 (i/2)[gamma_nu, k] = -D2 gamma_nu - S2 (2 gamma_nu + 2 i p2_nu - i k_nu)  before the spinor
    E=G[n]*(-D2)-S2*(G[n]*2+Id*(I*(2*p2[n]-k[n])))
    assert ((S2*K31(n,-1)-can*D2-rest-E*(u*(1-u)))*R).zero()
assert dot(pp,pp)+one==D2 and (S2*A_+Id*D2).zero()

print('3. the terms with k_nu (C, A3, part of E) have no magnetic part: the factor k cancels the denominator D1')
assert (L*ks*I*S1-L*D1).zero()
c_=dec([G[m]*S(p2,[b*x for x in p2]) for m in R4]); assert not c_[1] and not c_[2]     # k -> b p2: only p2 is left

print('4. magnetic part of the numerators at k = a p1 + b p2 + l:  S0 + S2 l^2,  with  l_mu l_nu -> l^2 delta_mn/4')
N={'A1':lambda k,m:msum(G[n]*S(p1,k)*G[m]*G[n] for n in R4),
 'A2':lambda k,m:sl([x*2-y for x,y in zip(p2,k)])*I*S(p1,k)*G[m],
 'G' :lambda k,m:msum(G[n]*S(p1,k)*G[m]*S(p2,k)*G[n] for n in R4),
 'P' :lambda k,m:sl(p2)*(I*2)*S(p1,k)*G[m]*S(p2,k)}
Q=[a*x+b*y for x,y in zip(p1,p2)]
il=K.gens.index(l)
def l2(X): return M([{j:K.from_dict({m[:il]+(0,)+m[il+1:]:c for m,c in x.items() if m[il]==2}) for j,x in p.items()} for p in X.r])
num={}
for nm,f in N.items():
    n0=dec([f(Q,m) for m in R4])
    n2=dec([msum(l2(f([x+(l if i==al else zero) for i,x in enumerate(Q)],m)) for al in R4)*(half*half) for m in R4])
    num[nm]=(n0[1].as_expr(),n2[1].as_expr()); print('  ',nm,' S0 =',sp.factor(num[nm][0]),'  S2 =',num[nm][1])
a,b=sp.symbols('a b'); c=a+b
assert [sp.expand(x-y) for nm,w in (('A1',(2*(c-1),0)),('A2',(2*a,0)),('G',(2*c*(1-c),0)),('P',(0,-1))) for x,y in zip(num[nm],w)]==[0]*8

print('5. the integral over k and the Feynman parameters')
# int d^4l (l^2+D)^-3 = pi^2/(2D),  int d^4l (l^2+D)^-4 = pi^2/(6D^2),  int d^4l l^2 (l^2+D)^-4 = pi^2/(3D).
r=sp.symbols('r',positive=True); D=sp.symbols('D',positive=True)
J=lambda n,m: sp.simplify(2*sp.pi**2*sp.integrate(r**(3+m)/(r**2+D)**n,(r,0,sp.oo)))
assert J(3,0)==sp.pi**2/(2*D) and J(4,0)==sp.pi**2/(6*D**2) and J(4,2)==sp.pi**2/(3*D)
I3=lambda nm,a_,b_,D_: num[nm][0].subs({a:a_,b:b_},simultaneous=True)/D_        # 2 (pi^2/2D) S0 / pi^2
I4=lambda nm,a_,b_,D_: num[nm][0].subs({a:a_,b:b_},simultaneous=True)/D_**2+2*num[nm][1]/D_   # 3! (...) / pi^2

# Lambda'^2 = u v (1-uv) [k^2 - 2 r p2.k + M]   for lambda = 0.  u, v as in Karplus and Kroll.
u,v,w,t,x,z,k2_,D2_,pk=sp.symbols('u v w t x z k2 D2 pk',positive=True)
Lam=u**2+k2_*u**2*v*(1-v)+u*(1-u)*v*D2_; r_=(1-u)/(1-u*v); M_=u/(v*(1-u*v)); W=u/(u*v*(1-u*v))   # W contains the u of u du dv
assert sp.simplify(Lam.subs(D2_,k2_-2*pk)-u*v*(1-u*v)*(k2_-2*r_*pk+M_))==0

# Prefactor: (42) relative to the Dirac vertex is (alpha^2/4 pi^4) int d^4k int u du dv (...);  pi^2 from the k integral.
pre=F2(1)*sp.Rational(1,4)          # in units (alpha/pi)^2
cK=1-u-u**2/2
# Feynman parameters.  x1, x2, y belong to D1, D2, Lambda'^2, the rest to k^2;  k is shifted by a p1 + b p2 with a = x1,
# b = x2 + y r, and Delta = (a+b)^2 + y M at q = 0 (corrections are of order q^2).
def par(xs,free,var,jac,M=M_):
    assert sp.expand(sp.Matrix(free).jacobian(var).det()**2-jac**2)==0
    x1,x2,y_=xs; a_=x1; b_=x2+y_*r_; return a_,b_,(a_+b_)**2+y_*M,jac
tri =lambda M=M_: par((w*(1-t),0,w*t),(w*(1-t),w*t),(w,t),w,M)          # k^2, D1, Lambda'^2
tri2=lambda M=M_: par((1-w,w*(1-t),w*t),(w*(1-t),w*t),(w,t),w,M)        # D1, D2, Lambda'^2 (the photon is cancelled)
X=(x*(1-w),x*w*(1-t),x*w*t); tet=par(X,X,(x,w,t),x**2*w)                # all four
def three(nm,p): a_,b_,D_,jac=p; return jac*I3(nm,a_,b_,D_)
def four(nm,p): a_,b_,D_,jac=p; return jac*I4(nm,a_,b_,D_)
mu={}
mu['A1']=pre*W*(1-u**2)*three('A1',tri())
mu['A2']=pre*W*(1-u)*(1-u*v)*three('A2',tri())
mu['B'] =-pre*W*(1-u)*(1-u*v)*three('G',tri())
mu['D'] =pre*W*(1-u+u**2*v*(1-v))*three('G',tri2())
mu['E1']=-pre*W*u*(1-u)*three('A1',tri())                             # -D2 gamma_nu
mu['E2']=-2*pre*W*u*(1-u)*four('G',tet)                               # -2 S2 gamma_nu
mu['E3']=-pre*W*u*(1-u)*four('P',tet)                                 # -2i p2_nu S2
# F: (L'-L0) int_0^1 dz / (L0 + z(L'-L0)),  L'-L0 = u^2 v(1-v) k^2 + u(1-u) v D2;  the denominator is z times the one above, M -> M/z
mu['F1']=pre*(W/z)*u**2*v*(1-v)*three('G',tri2(M_/z))
mu['F2']=pre*(W/z)*u*(1-u)*v*three('G',tri(M_/z))
# -(L'-L0) 2c/(L' L0) = 2c/L' - 2c/L0
mu['J'] =pre*W*2*cK*four('G',tet)

print('6. comparison with Petermann (2.3), (2.4), point by point (his v is 1 - v here)')
V=1-v; s=1-u+u*V; al=u*(1-V)*s; be=u*(1-V)*(1-u+u*V*(1-t)); ga=1-w*(1-be/al)
T=s/(u*t*s+w*(1-V)*(1-u+u*V*(1-t))**2);        Tp=w*s/(u*t*w*s+(1-V)*(1-u+u*V*(1-w*t))**2)
Tz=s/(u*t*s+z*w*(1-V)*(1-u+u*V*(1-t))**2);     Tzp=w*s/(u*t*w*s+z*(1-V)*(1-u+u*V*(1-w*t))**2)
Tj=w*(1-V)*s**3/(u*t*w*s+x*(1-V)*(1-u+u*V*(1-w*t))**2)**2; Tjp=w*x*s/(u*t*w*s+x*(1-V)*(1-u+u*V*(1-w*t))**2)
pet=dict(A1=(1-u**2)*(1-w*be/al)*T, A2=-(1-u)*(1-t)*w*s*T, B=(1-u)*s*w*be/al*(1-w*be/al)*T,
  D=-(1-u+u**2*V*(1-V))*w*(1-be/al)*ga*Tp, E1=-u*(1-u)*(1-w*be/al)*T, E2=2*u*(1-u)*x*ga*(1-x*ga)*Tj, E3=-u*(1-u)*Tjp,
  F1=-u**2*V*(1-V)*w*(1-be/al)*ga*Tzp, F2=-u*(1-u)*(1-V)*w*be/al*(1-w*be/al)*Tz, J=2*cK*x*ga*(1-x*ga)*Tj)
for nm in mu:
    ok=[sg_ for sg_ in (1,-1) if sp.cancel(sp.together(mu[nm]-sg_*pet[nm]))==0]; assert ok==[-1 if nm=='J' else 1],(nm,ok)
    print('  ',nm,'agrees' if ok==[1] else 'agrees except for the overall sign: (2.3) is printed with +, the correct sign is -')

print('7. the infrared term H = -2c/L0:  L0 = u^2 + lambda^2 (1-u)')
# second-order moment: the denominators are k^2, D1, D2, so Delta = c^2 with c = a + b, and da db -> c dc
c_=sp.symbols('c',positive=True); Gc=2*c_*(1-c_); assert sp.expand(Gc.subs(c_,a+b)-num['G'][0])==0
one_=sp.integrate(sp.cancel(c_*Gc/c_**2),(c_,0,1)); assert one_==1
assert sp.Rational(-1,4)*F2(one_)==sp.Rational(1,2)     # Schwinger: -(alpha/4 pi^3) pi^2 (-2) = alpha/2pi, same rules
# mu(H) = int u h(u)/L0 du,  where pre*(-2)*one_ = 1 and h = cK
y=sp.symbols('y',positive=True)      # y = lambda^2
lead=sp.integrate(u/(u**2+y),(u,0,1)); assert sp.limit(lead+sp.log(y)/2,y,0)==0
fin=sp.integrate(sp.expand((cK-1)/u),(u,0,1)); assert fin==-sp.Rational(5,4)
assert pre*(-2)*one_==1
print('   mu(H) = -(1/2) ln(lambda^2/kappa^2) - 5/4')
print('all steps verified')
