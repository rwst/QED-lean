# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Karplus-Kroll (31) against Schwinger, Phys. Rev. 76, 790 (1949), Eq. (1.94).  Exact, explicit 4x4 matrices.

Karplus and Kroll say in footnote 19 that their expression differs from (1.94) only in the definition of v and by
"certain terms, zero for a real electron".  With v = (1+v_s)/2, and odd powers of v_s dropped as Schwinger does:
* (30)-(31) without the off-shell term equals (1.94);
* the true numerator is (1.94) MINUS 2(1-u)(1-u/2)[(p'^2+kappa^2)+(p''^2+kappa^2)] gamma_mu.
So the off-shell term is Karplus and Kroll's own addition, and its printed sign (+) is wrong.  Needs sympy.
"""
import sympy as sp, itertools
I=sp.I
s=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-I],[I,0]]),sp.Matrix([[1,0],[0,-1]])]
Z=sp.zeros(2);E2=sp.eye(2)
def blk(a,b,c,d): return sp.Matrix(sp.BlockMatrix([[a,b],[c,d]]))
g=[blk(Z,-I*x,I*x,Z) for x in s]+[blk(E2,Z,Z,-E2)]
E=sp.eye(4)
for a in range(4):
  for b in range(4): assert g[a]*g[b]+g[b]*g[a]==2*(a==b)*E
P=sp.symbols('p0:4'); Q=sp.symbols('q0:4'); u,v,K=sp.symbols('u v kappa')
sl=lambda a: sum((a[i]*g[i] for i in range(4)),sp.zeros(4))
dot=lambda a,b: sum(x*y for x,y in zip(a,b))
A=[(1-u*v)*P[i]-u*(1-v)*Q[i] for i in range(4)]
Aprint=[(1-u*v)*P[i]-v*(1-u)*Q[i] for i in range(4)]
B=[(1-u+u*v)*Q[i]-u*v*P[i] for i in range(4)]
ex=lambda M: M.applyfunc(sp.expand)
def N0(m,A): return ex(sum((g[n]*(I*sl(A)-K*E)*g[m]*(I*sl(B)-K*E)*g[n] for n in range(4)),sp.zeros(4)))
d=[P[i]-Q[i] for i in range(4)]; S=[P[i]+Q[i] for i in range(4)]
def Kmu(m,sg):
  a=I*sl(P)+K*E; b=I*sl(Q)+K*E
  sig=sum(((g[m]*g[n]-g[n]*g[m])*d[n] for n in range(4)),sp.zeros(4))*sg*I/2
  r=(1-u)*a*g[m]*b
  r-=a*(K*(1-u**2)*g[m]+I*(1-u)*(1-u*v)*S[m]*E-I*(1-u+2*u*v)*(1-u*v)*d[m]*E)
  r-=(K*(1-u**2)*g[m]+I*(1-u+u*v)*(1-u)*S[m]*E+I*(1-u+u*v)*(1+u-2*u*v)*d[m]*E)*b
  r+=(1-u)*g[m]*((dot(P,P)+K**2)*(1-u*v)+(dot(Q,Q)+K**2)*(1-u+u*v))
  r+=-I*K*d[m]*u*(1+u)*(1-2*v)*E+g[m]*dot(d,d)*(1-u+u**2*v*(1-v))+K*u*(1-u)*sig
  return r
vs=sp.symbols('v_s')   # Schwinger's v in [-1,1];  K&K's v = (1+v_s)/2
Z4=sp.zeros(4); a=I*sl(P)+K*E; b=I*sl(Q)+K*E
def even(M):
  M=ex(M.subs(v,(1+vs)/2)); return ex((M+M.subs(vs,-vs))/2)
R=sp.Rational
def S94(m):
  sig=sum(((g[m]*g[n]-g[n]*g[m])*d[n] for n in range(4)),Z4)*(-I/2)
  r=4*K**2*(1-u-u**2/2)*g[m]+2*K*(u-u**2)*sig+2*dot(d,d)*(1-u+(1-vs**2)/4*u**2)*g[m]
  r+=I*(1-u**2*vs**2)*d[m]*(a-b)
  r-=2*(1-u)*(a*(K*(1+u)*g[m]+I*Q[m]*E+I*(1-u)/2*S[m]*E)-a*g[m]*b+(K*(1+u)*g[m]+I*P[m]*E+I*(1-u)/2*S[m]*E)*b)
  return r
oP=dot(P,P)+K**2; oQ=dot(Q,Q)+K**2
for m in range(4):
  num=even(N0(m,A)); off=(1-u)*g[m]*(oP*(1-u*v)+oQ*(1-u+u*v))
  kk0=even(4*K**2*(1-u-u**2/2)*g[m]+2*(Kmu(m,-1)-off))
  print(m,'true numerator - (1.94) = -2(1-u)(1-u/2)(offP+offQ) gamma:',ex(num-S94(m)+2*(1-u)*(1-u/2)*(oP+oQ)*g[m])==Z4,
   '| K&K without off-shell term = (1.94):',ex(kk0-S94(m))==Z4)
