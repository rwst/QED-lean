# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Magnetic moment of diagram IId (electron self-energy inside the one-loop vertex), and the sum IIc + IId.

1. The renormalized self-energy, Karplus-Kroll (22)-(23), and its renormalization constant.
2. The magnetic moment as an integral over parameters, Karplus-Kroll (56).
3. The infrared term and the exact integration, Karplus-Kroll (57).
4. The sum with diagram IIc.
5. A numerical integration of (56) at small photon masses, as an independent check of step 3.
Steps 1-4 are exact, and every step is an assertion.  No published value is used.  The text is in notes/IId.tex.
Units kappa = 1.  Needs sympy and mpmath, numpy for step 5.  Run time about 15 seconds.
"""
import sympy as sp, numpy as np
from dirac import *
def vanishes(x): return sp.cancel(sp.together(x))==0

print('1. the self-energy')
p=[k1,k2,k3,k4]; assert all((msum(G[n]*G[m]*G[n] for n in R4)+G[m]*K(2)).zero() for m in R4)      # gamma_nu gamma_m gamma_nu = -2 gamma_m
assert (msum(G[n]*(sl(p)*I-Id)*G[n] for n in R4)-(sl(p)*I+Id*K(2))*K(-2)).zero()
P_=sl(p)*I+Id; assert (P_*(P_-Id*K(2))+Id*(dot(p,p)+one)).zero()                # p^2 + 1 = -P (P - 2),  P = i gamma.p + 1
# denominators (p-k)^2 + 1 and k^2 + lambda^2 with the weights u and 1-u, and k -> k + u p
P,u,z,y,x,w,L,LM=sp.symbols('P u z y x w L L_M',positive=True); m2,k2_,pk,p2_=sp.symbols('lambda2 k2 pk p2')
Lam0=u**2+m2*(1-u)                                                            # (18b)
assert vanishes(u*(p2_-2*pk+k2_+1)+(1-u)*(k2_+m2)-(k2_-2*u*pk+u**2*p2_)-(Lam0+(p2_+1)*u*(1-u)))        # (18a)
# Sigma = (alpha/2 pi) f(P),  f = int du [P(1-u) + 1+u] ln(L_M'/L'),  L' = L + u(1-u) Y,  Y = p^2+1 = -P(P-2).
# f - f(0) - P f'(0) for L_M -> oo.  ln L' - ln L = int_0^1 dz u(1-u) Y/(L + u(1-u) Y z).
Y=-P*(P-2); N=P*(1-u)+1+u; Lz=L+u*(1-u)*Y*z
assert sp.diff(Y,P).subs(P,0)==2
rest=-N*u*(1-u)*Y/Lz+P*(1+u)*2*u*(1-u)/L                       # the last term is P (1+u) d(ln L')/dP at P = 0
kk22=P**2*u*(1-u)*((1+u)+(P-2)*(1-u)*(1-2*u*(1+u)*z/L))/Lz
assert vanishes(rest-kk22); print('   f - f(0) - P f\'(0) is the last term of (22), point by point in u and z')

# f'(0) = int (1-u) ln(L_M/L) - 2u(1-u^2)(1/L - 1/L_M);   vertex constant (24) = int u ln(L_M/L) - 2u h (1/L - 1/L_M)
h=1-u-u**2/2
for X in (m2,sp.Symbol('M2')):     # the difference is a total derivative, for each of the two photon masses
    L_=Lam0.subs(m2,X); lnL=sp.log(L_)
    self_=-(1-u)*lnL-2*u*(1-u**2)/L_; vert=-u*lnL-2*u*h/L_
    prim=-u*(1-u)*lnL-u**2/2
    assert sp.simplify(sp.diff(prim,u)-(self_-vert))==0 and sp.limit(prim,u,0)==0 and prim.subs(u,1)==-sp.Rational(1,2)
print('   the renormalization constant is the one of the vertex, at every value of the regulator (Ward identity)')

print('2. the magnetic moment')
g1=magnetic(lambda k,m:msum(G[n]*S(p1,k)*G[m]*G[n] for n in R4)); g2=magnetic(lambda k,m:msum(G[n]*S(p1,k)*G[m]*S(p2,k)*G[n] for n in R4))
a_,b_,v=sp.symbols('a b v'); c=a_+b_
assert vanishes(g1[0]+2*(1-c)) and vanishes(g2[0]-2*c*(1-c)) and g1[1]==0==g2[1]
I1,I2=sl(p1)*I,sl(p2)*I; s=lambda f:dec([f(m) for m in R4])[1]; g=lambda A,B:lambda m:msum(G[n]*A*G[m]*B*G[n] for n in R4)
assert [s(lambda m:Id*(p1[m]*I)),s(lambda m:G[m]*I1),s(g(I1,Id)),s(g(Id,I1)),s(g(Id,I2)),s(g(I1,I1)),s(g(I2,I2)),s(g(I1,I2)),s(g(I2,I1))] \
    ==[-half,-one]+[K(-2)]*5+[K(-4),zero]; print('   the relations (55) hold')
# IId = -(1/4 pi^2) int d^4k u(1-u) du dz gamma_nu S1 gamma_mu [S2 (1-u) R + 1+u] gamma_nu / ((k^2+lambda^2) D1 (L + u(1-u) z D2))
# in units (alpha/pi)^2;  the moment is -2 times the magnetic part;  2! int d^4l (l^2+Delta)^-3 = pi^2/Delta.
R=1-2*u*(1+u)*z/L; m0=L/(u*(1-u)*z)                                          # third denominator: u(1-u)z (D2 + m0)
v,w=sp.symbols('v w',positive=True)    # weights: D1: v w,  D2 + m0: v(1-w),  k^2 + lambda^2: 1-v;  Jacobian v
Delta=v**2+m2*(1-v)+v*(1-w)*m0
num=g2[0].subs({a_:v*w,b_:v*(1-w)})*(1-u)*R+g1[0].subs({a_:v*w,b_:v*(1-w)})*(1+u)
mu=-2*sp.Rational(-1,4)*u*(1-u)*v*num/(u*(1-u)*z)/Delta
kk56=u*(1-u)*v*(1-v)*(v*(1-u)*R-(1+u))/((v**2+m2*(1-v))*u*(1-u)*z+v*(1-w)*L)
assert vanishes(mu-kk56); print('   integrand of (56) confirmed, point by point')

print('3. the infrared term and the integration')
V=v**2+m2*(1-v); A=V*u*(1-u)*z+v*(1-w)*L          # below w stands for 1-w
infra=-2*(1-u**2)*(1-v)*(u/L)*v**2/V
regular=u*v*(1-v)*(2*(1-u**2)*(1-w)*v**2/V+(1-u)*(v*(1-u)-(1+u)))/A
assert vanishes(kk56-infra-regular)
regular=sp.factor(regular.subs({m2:0,L:u**2}).subs(w,1-w)); reg0=(1-u)*(1-v)*(2*(1+u)*w+v*(1-u)-(1+u))/(v*(1-u)*z+u*w)
assert vanishes(regular-reg0)
# infrared term at lambda -> 0:  -int (1-u^2) u/L du = (1/2) ln lambda^2 + int u du
assert sp.integrate(2*(1-v),(v,0,1))==1 and sp.cancel(-(1-u**2)/u+1/u)==u; print('   infrared term: (1/2) ln(lambda^2/kappa^2) + 1/2')
# regular part: x = u/(u + v(1-u)), that is v = u(1-x)/(x(1-u)), 0 < u < x < 1
vx=u*(1-x)/(x*(1-u)); new=sp.cancel(sp.together(reg0.subs(v,vx)*-sp.diff(vx,x)))
den=(1-x)*z+x*w; lx,l1=sp.log(x),sp.log(1-x)
assert vanishes(new-(x-u)/(1-u)*((1+u)*(2*w-1)+(1-x)*u/x)/(x**2*den))
def is_int(F_,f,var,lo,hi,val):    # int_lo^hi f d(var) = val by a primitive
    assert sp.simplify(sp.diff(F_,var)-f)==0; assert sp.simplify(sp.expand_log(sp.limit(F_,var,hi)-sp.limit(F_,var,lo)-val,force=True))==0
E0=-((1-x)*l1+x*lx)/(x*(1-x)); E1=(-lx+(1-x)/x+((1-x)/x)**2*l1)/(2*(1-x))   # int int 1/den, int int w/den over z, w
zi=(sp.log(1-x+x*w)-sp.log(x*w))/(1-x)
is_int(sp.log(den)/(1-x),1/den,z,0,1,zi)
B=1-x+x*w; lB,lw=sp.log(B),sp.log(x*w)
is_int(((B*lB-B)/x-(w*lw-w))/(1-x),zi,w,0,1,E0)
is_int((w**2/2*lB-w**2/2*lw-((x*w)**2/2-(1-x)*x*w+(1-x)**2*lB)/(2*x**2)+w**2/4)/(1-x),w*zi,w,0,1,E1)
U0=x+(1-x)*l1; U1=x**2/2+x*(1-x)+(1-x)*l1
is_int(u+(1-x)*sp.log(1-u),(x-u)/(1-u),u,0,x,U0)
is_int(u**2/2+(1-x)*(u+sp.log(1-u)),u*(x-u)/(1-u),u,0,x,U1)
one_dim=((U0+U1)*(2*E1-E0)+(1-x)/x*U1*E0)/x**2
f=(1-x**2)/x**4*l1**2-(1-x)/x**3*lx*l1+(x-2)/(2*x**2)*lx+(6-2*x-x**2)/(2*x**3)*l1+(4-x)/(2*x**2)
assert sp.simplify(sp.expand(one_dim-f))==0; print('   regular part = int_0^1 f(x) dx,  f =',f)
Li=sp.polylog(2,x)
elem=(1-x)**2/(2*x**2)*lx*l1+(2-3*x)/(4*x)*lx-(1-x)**2*(1+2*x)/(3*x**3)*l1**2-(1-x)*(11+3*x)/(12*x**2)*l1-sp.Rational(7,12)/x
assert sp.simplify(sp.expand(sp.diff(elem,x)+l1/(3*x)-f))==0                    # Li2' = -ln(1-x)/x;  primitive elem - Li2/3
at1=-sp.Rational(7,12); ep=sp.symbols('ep',positive=True); lg=sp.Symbol('lg')
ser=sp.expand(elem.subs(lx,lg).subs(l1,-sum(x**i/i for i in range(1,6)))); at0=sp.expand(ser).coeff(x,0)
assert all(sp.expand(ser).coeff(x,-i)==0 for i in range(1,5)) and at0==-sp.Rational(13,24)  # x^n ln x -> 0, the pure logs cancel
t=sp.symbols('t',positive=True); ser1=elem.subs(x,1-t); assert sp.limit(ser1,t,0)==at1
reg=at1-sp.pi**2/18-at0; IId=sp.Rational(1,2)+reg; print('   IId =',IId,'+ (1/2) ln(lambda^2/kappa^2)  =',sp.N(IId,15),'+ ...')

print('4. the sum with IIc (iic_to_petermann.py, iic_closed_form.py)')
# mu(H) = int u h/L du for IIc;  -int (1-u^2) u/L du here.  The pole at u = 0 cancels before the integration.
both=sp.cancel(u*(h-(1-u**2))/u**2); assert both==-1+u/2 and sp.integrate(both,(u,0,1))==-sp.Rational(5,4)+sp.Rational(1,2)
IIc=-sp.Rational(67,24)+sp.pi**2/18+sp.pi**2/3*sp.log(2)-sp.zeta(3)/2
print('   IIc + IId =',sp.expand(IIc+IId),' =',sp.N(IIc+IId,15),'  no term with lambda')

print('5. numerical check: (56) at photon mass lambda, minus ln(lambda)')
def gl(n,lo,hi): X,W=np.polynomial.legendre.leggauss(n); return (hi-lo)/2*X+(hi+lo)/2,(hi-lo)/2*W
def nodes(n,T=3.1):    # tanh-sinh on (0,1);  returns x, 1-x, weight
    q=np.linspace(-T,T,n); e_=np.exp(-np.pi*np.sinh(q)); X=1/(1+e_); return X,e_*X,np.pi*np.cosh(q)*X*(e_*X)*(q[1]-q[0])
def direct(lam,n=90):
    X,Xc,W=nodes(n); ls=lam**2; tot=0.
    for uu,uc,wu in zip(X,Xc,W):
        L_=uu**2+ls*uc
        vv,ww,zz=np.meshgrid(X,X,X,indexing='ij',sparse=True); vc=Xc[:,None,None]
        n_=uu*uc*vv*vc*(vv*uc*(1-2*uu*(1+uu)*zz/L_)-(1+uu)); d_=(vv**2+ls*vc)*uu*uc*zz+vv*ww*L_
        tot+=wu*np.einsum('ijk,i,j,k->',n_/d_,W,W,W)
    return tot
lams=np.geomspace(.1,.004,16); r1,r2=[np.array([direct(q,n)-np.log(q) for q in lams]) for n in (90,110)]
print('   lambda = 0.1 ... 0.004:',np.round(r2[::5],6),' change with the grid < %.0e'%abs(r1-r2).max())
for N_ in (1,2,3):     # terms lambda^n ln^m(lambda), m <= n <= N_
    fit=np.linalg.lstsq(np.stack([lams**n*np.log(lams)**m for n in range(N_+1) for m in range(n+1)],1),r2,rcond=None)[0]
    err=abs(fit[0]-float(IId)); print('   extrapolated to lambda = 0 with terms up to lambda^%d: %.6f   exact: %.6f'%(N_,fit[0],float(IId)))
assert err<1e-5
print('all steps verified')
