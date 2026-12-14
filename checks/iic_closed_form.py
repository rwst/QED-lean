# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Closed form of the magnetic moment of diagram IIc: exact integration of the parameter integrals (2.3) of Petermann,
Nucl. Phys. 5, 677 (1958), with the corrected sign of mu(J).  They are derived from Karplus-Kroll (42) in
iic_to_petermann.py.  The text is in notes/IIc-closed-form.tex.

1. With tau = u v t/(1-u+uv), or u v t w/(1-u+uv), all integrals except those over tau and v are elementary.
2. The integral over v, then the one over t = 1-tau, is done with iterated integrals (hyperlogarithms)
     L_{s w}(x) = int_0^x dy/(y-s) L_w(y),    L_{0...0}(x) = log(x)^n/n!.
3. Six constants remain; they are classical integrals.
4. The closed form of every term is compared with a numerical integration of step 1.  It is not used before.
Steps 1-3 are exact.  Needs sympy and mpmath.  Run time about 15 seconds.
"""
import sympy as sp, mpmath as mp
from sympy import QQ
from sympy.polys.fields import field
from collections import defaultdict
F,t=field('t',QQ)
one=F(1); zero=F(0)
def tofield(x):
    n,d=sp.fraction(sp.together(sp.sympify(x))); return F.from_expr(sp.expand(n))/F.from_expr(sp.expand(d))
# partial fractions: dict {('p',k):c} for x^k, {(i,k):c} for (x-L[i])^-k ; L = list of letters (field elements)
class Alg:
    def __init__(s,L,K1=one): s.L=L; s.one=K1; s.zero=K1-K1
    def add(s,A,B,c=None):
        for k,x in B.items():
            y=A.get(k,s.zero)+(x if c is None else x*c)
            if y: A[k]=y
            else: A.pop(k,None)
        return A
    def times_pole(s,R,i):      # R/(x-L[i])
        out={}
        for (j,k),c in R.items():
            if j=='p':          # x^k/(x-s) = sum x^(k-1-m) s^m + s^k/(x-s)
                sg=s.L[i]; pw=s.one
                for m in range(k): s.add(out,{('p',k-1-m):c*pw}); pw=pw*sg
                s.add(out,{(i,1):c*pw})
            elif j==i: s.add(out,{(i,k+1):c})
            else:               # 1/(x-b) = sum_{n<k} (-1)^n (x-a)^n/d^(n+1) + (-1)^k (x-a)^k/(d^k (x-b)),  d = a-b
                d=s.L[j]-s.L[i]
                for n in range(k): s.add(out,{(j,k-n):c*(-1)**n/d**(n+1)})
                s.add(out,{(i,1):c*(-1)**k/d**k})
        return out
    def primitive(s,f):         # f: {word:R}  ->  G with dG = f, words are tuples of letter indices
        rem={w:dict(R) for w,R in f.items()}; G=defaultdict(dict)
        for n in range(max(map(len,rem)),-1,-1):
            for w in [w for w in rem if len(w)==n]:
                P={}
                for (j,k),c in rem[w].items():
                    if j=='p': P[('p',k+1)]=c/(k+1)
                    elif k==1: s.add(G[(j,)+w],{('p',0):c})
                    else: P[(j,k-1)]=-c/(k-1)
                if P:
                    s.add(G[w],P)
                    if w: s.add(rem.setdefault(w[1:],{}),s.times_pole(P,w[0]),-s.one)
        G={w:R for w,R in G.items() if R}; s.check(G,f); return G
    def check(s,G,f):           # d/dx G = f
        d={}
        for w,R in G.items():
            for (j,k),c in R.items():
                if j!='p': s.add(d.setdefault(w,{}),{(j,k+1):c*(-k)})
                elif k: s.add(d.setdefault(w,{}),{('p',k-1):c*k})
            if w: s.add(d.setdefault(w[1:],{}),s.times_pole(R,w[0]))
        for w,R in f.items(): s.add(d.setdefault(w,{}),R,-s.one)
        assert not any(d.values())
    def ser0(s,w,N):            # power series of L_w at 0 up to x^N ; w=(0,) excluded
        if not w: return [s.one]+[s.zero]*N
        a=s.ser0(w[1:],N)
        if not s.L[w[0]]:
            assert not a[0],('log at 0',w)
            return [s.zero]+[a[n]/n for n in range(1,N+1)]
        # 1/(x-s) = - sum x^n/s^(n+1)
        si=1/s.L[w[0]]; b=[]; acc=s.zero
        for n in range(N): acc=acc*si+a[n]*si; b.append(-acc)      # coefficient of x^n
        return [s.zero]+[b[n]/(n+1) for n in range(N)]
    def at0(s,G):               # constant term at x=0; all other singular terms must vanish
        out=defaultdict(lambda:s.zero)
        for w,R in G.items():
            N=max([k for (j,k) in R if j!='p' and not s.L[j]],default=0)
            if w==(0,)*len(w) and w: raise ValueError('log remains')
            S=s.ser0(w,N)
            for (j,k),c in R.items():
                if j=='p': 
                    if k==0: out[0]+=c*S[0]
                elif not s.L[j]:
                    for n in range(0,k+1): out[n-k]+=c*S[n]
                else: out[0]+=c*(-s.L[j])**(-k)*S[0]
        for n,c in out.items(): assert n==0 or not c,('pole at 0',n)
        return out[0]
    def ser1(s,w,N,memo):       # L_w at x=1-y: {(n,j):{const word:coef}}  for y^n log^j y
        if (w,N) in memo: return memo[(w,N)]
        if not w: r={(0,0):{():s.one}}
        else:
            a=s.ser1(w[1:],N,memo); r=defaultdict(dict)
            def integ(n,j,v):   # + int y^n log^j y dy * v   (n>=0) or n=-1
                if n==-1: s.add(r[(0,j+1)],v,s.one/(j+1)); return
                co=s.one/(n+1)
                for m in range(j,-1,-1):
                    s.add(r[(n+1,m)],v,co); co=co*(-m)/(n+1)
            d=s.one-s.L[w[0]]
            for (n,j),v in a.items():
                if not d: integ(n-1,j,v)                # dL/dy = L'/y
                else:                                    # dL/dy = -L'/(d-y) = -L' sum y^m/d^(m+1)
                    for m in range(0,N-n): integ(n+m,j,{k:-c/d**(m+1) for k,c in v.items()})
            s.add(r[(0,0)],{w:s.one})
            r={k:v for k,v in r.items() if v and k[0]<=N}
        memo[(w,N)]=r; return r
    def at1(s,G):               # {(n,j):{const word:coef}}
        out=defaultdict(dict); memo={}
        for w,R in G.items():
            N=max([k for (j,k) in R if j!='p' and not (s.L[j]-s.one)],default=0); S=s.ser1(w,N,memo)
            for (i,k),c in R.items():
                if i!='p' and not (s.L[i]-s.one):
                    for (n,j),v in S.items():
                        if n<=k: s.add(out[(n-k,j)],v,c*(-1)**k)
                else:
                    # value of the coefficient at y=0 is enough: L_w has at most log divergences and y*log -> 0
                    val=s.one if i=='p' else (s.one-s.L[i])**(-k)
                    for (n,j),v in S.items():
                        if n==0: s.add(out[(0,j)],v,c*val)
        return {k:v for k,v in out.items() if v}

print('1. reduction of (2.3) to two-dimensional integrals')
u,v,w,tt,x,z,T,y,X=sp.symbols('u v w t x z tau y X',positive=True); l,la=sp.symbols('l la')
s=1-u+u*v; ba=(1-u+u*v*(1-tt))/s; g=1-w*(1-ba); hh=1-u-u**2/2; b1=1-u+u*v*(1-tt); b2=1-u+u*v*(1-w*tt)
Tz=s/(u*tt*s+z*w*(1-v)*b1**2); T1=Tz.subs(z,1); Tzp=w*s/(u*tt*w*s+z*(1-v)*b2**2); T1p=Tzp.subs(z,1)
Tj=w*(1-v)*s**3/(u*tt*w*s+x*(1-v)*b2**2)**2; Tjp=w*x*s/(u*tt*w*s+x*(1-v)*b2**2)
# name: (integrand, kind).  Kind 1: y = w.  Kind 2: w is integrated first, y is x or z or absent.  Kind 3: y = z w.
pet={'A1':((1-u**2)*(1-w*ba)*T1,1),'A2':(-(1-u)*(1-tt)*w*s*T1,1),'B':((1-u)*s*w*ba*(1-w*ba)*T1,1),
 'D':(-(1-u+u**2*v*(1-v))*w*(1-ba)*g*T1p,2),'E1':(-u*(1-u)*(1-w*ba)*T1,1),'E2':(2*u*(1-u)*x*g*(1-x*g)*Tj,2),
 'E3':(-u*(1-u)*Tjp,2),'F1':(-u**2*v*(1-v)*w*(1-ba)*g*Tzp,2),'F2':(-u*(1-u)*(1-v)*w*ba*(1-w*ba)*Tz,3),
 'J':(-2*hh*x*g*(1-x*g)*Tj,2)}
V=v*(1-v)*(1-T)**2; a_=T/(T+v-T*v)                              # u > a_ is the condition tau < u v/(1-u+uv)
assert sp.simplify((u*v-T*s).subs(u,a_))==0 and sp.expand(T+V-(1-v*(1-T))*(T+v*(1-T)))==0
Vs,as_=sp.symbols('V a')
def int_u(e):               # int_a^1 du of a Laurent polynomial;  la = log a
    r=0
    for k in sp.Add.make_args(sp.expand(e)):
        c,p=k.as_independent(u); n=sp.degree(p,u) if p.is_polynomial(u) else -sp.degree(1/p,u)
        assert sp.simplify(p-u**n)==0; r+=c*(-la if n==-1 else (1-as_**(n+1))/(n+1))
    return r
def int_y(p,n):             # int_0^1 dy p(y)/(tau+yV)^n, with X = tau+yV;  l = log(1+V/tau)
    r=0
    for k in sp.Add.make_args(sp.expand(sp.expand(p.subs(y,(X-T)/Vs))/X**n/Vs)):
        c,q=k.as_independent(X); m=sp.degree(q,X) if q.is_polynomial(X) else -sp.degree(1/q,X)
        assert sp.simplify(q-X**m)==0; r+=c*(l if m==-1 else ((T+Vs)**(m+1)-T**(m+1))/(m+1))
    return r
terms={}
for nm,(e,kind) in pet.items():
    if kind==2:             # t -> tau = u v t w/s;  the integrand does not depend on w, and w > tau s/(uv)
        e=sp.factor(e.subs(tt,T*s/(u*v*w))*s/(u*v*w)); assert not e.has(w)
        e=e*(1-T*s/(u*v)); e=e.subs({x:y,z:y}); n={'D':0,'F1':1,'E3':1}.get(nm,2)
    else:
        e=sp.factor(e.subs(tt,T*s/(u*v))*s/(u*v)); n=1
        if kind==1: e=e.subs(w,y)
        else:               # z -> y = z w, then int_y^1 dw
            e=sp.factor(e.subs(z,y/w)/w); P=sp.integrate(sp.expand(sp.cancel(e*(T+y*V))),w); e=(P.subs(w,1)-P.subs(w,y))/(T+y*V)
    if nm=='D': num=sp.cancel(sp.together(e*(T+V))); terms[nm]=int_u(num)/(T+Vs); continue
    num=sp.expand(sp.cancel(sp.together(e*(T+y*V)**n))); r=0
    for (k,),c in sp.Poly(num,y).terms(): r+=int_u(c)*int_y(y**k,n)
    terms[nm]=r

print('2. exact integration over v and t = 1-tau')
# letters in v: 0, 1, b = -tau/(1-tau), c = 1/(1-tau).   log a = -L_b(v),   log(1+V/tau) = L_b(v)+L_c(v)
A=Alg([zero,one,-(1-t)/t,1/t])
ts=sp.Symbol('t')
B,C=2,3
# la = -L_b,  l = L_b+L_c
words={(0,0):{():1},(1,0):{(B,):-1},(0,1):{(B,):1,(C,):1},(1,1):{(B,B):-2,(B,C):-1,(C,B):-1}}
def pf(e):  # partial fractions in v over Q(t)
    e=sp.factor(sp.together(e.subs(T,1-ts))); n,d=sp.fraction(e); 
    R=None; co,fl=sp.factor_list(d); poles={}; const=sp.Integer(1)*co
    lin=[v,v-1,ts*v+1-ts,ts*v-1]; lead=[1,1,ts,ts]
    for f_,k in fl:
        if not f_.has(v): const*=f_**k; continue
        for i,g in enumerate(lin):
            r=sp.cancel(f_/g)
            if not r.has(v): poles[i]=k; const*=r**k*lead[i]**k; break
        else: raise ValueError(f_)
    P=sp.Poly(sp.expand(n),v); Rr={('p',m[0]):tofield(c/const) for m,c in P.terms()}
    for i,k in poles.items():
        for _ in range(k): Rr=A.times_pole(Rr,i)
    return Rr
def first(e):
    n,D=sp.together(e.subs({Vs:V,as_:a_})).as_numer_denom(); P=sp.Poly(n,la,l)
    f={}
    for (i,j),c in P.terms():
        R=pf(c/D)
        for w,k in words[(i,j)].items(): A.add(f.setdefault(w,{}),R,one*k)
    return {w:R for w,R in f.items() if R}
# step 2: constants L_w(1) as functions of t, words in dt/(t-0),dt/(t-1),dt/(t-2)
dl={}
def setd(i,j,x): dl[(i,j)]=dl[(j,i)]=x
setd(2,0,{1:1,0:-1}); setd(2,1,{0:-1}); setd(3,0,{0:-1}); setd(3,1,{1:1,0:-1}); setd(3,2,{2:1,0:-1}); setd(0,1,{})
for i in range(4): dl[(i,i)]={}
memo={}
def H(w):     # {t-word: integer}
    if w in memo: return memo[w]
    if not w: return {():1}
    if all(x<2 for x in w): assert len(w)==1; return {}
    out=defaultdict(int); s=(1,)+w+(0,)
    for i in range(1,len(w)+1):
        sub_=H(w[:i-1]+w[i:])
        for sg,(p,q_) in ((1,(s[i-1],s[i])),(-1,(s[i],s[i+1]))):
            for x,c in dl[(p,q_)].items():
                for u_,k in sub_.items(): out[(x,)+u_]+=sg*c*k
    memo[w]={k:c for k,c in out.items() if c}; return memo[w]
def toH(d):
    r={}
    for w,c in d.items():
        for u_,k in H(w).items(): r[u_]=r.get(u_,zero)+c*k
    return {w:c for w,c in r.items() if c}
Q=QQ
B2=Alg([Q(0),Q(1),Q(2)],Q(1))
def pft(c):   # element of Q(t) -> partial fractions
    n,d=sp.fraction(sp.factor(c.as_expr())); co,fl=sp.factor_list(d); k1=Q(co.p,co.q); R={('p',m[0]):Q(x.p,x.q)/k1 for m,x in sp.Poly(n,ts).terms()}
    for f_,k in fl:
        i=[ts,ts-1,ts-2].index(f_)
        for _ in range(k): R=B2.times_pole(R,i)
    return R
def run(e):
    f=first(e); G=A.primitive(f); lo=A.at0(G); hi=A.at1(G)
    g={}
    for k,v_ in hi.items():
        h=toH(v_)
        if k==(0,0): g=h
        else: assert not h,('divergence at v=1',k,h)
    g[()]=g.get((),zero)-lo; g={w:c for w,c in g.items() if c}
    G2=B2.primitive({w:pft(c) for w,c in g.items()}); lo2=B2.at0(G2); hi2=B2.at1(G2)
    assert set(hi2)<={(0,0)},'divergence at t=1'
    r=dict(hi2[(0,0)]); r[()]=r.get((),Q(0))-lo2
    return g,{w:c for w,c in r.items() if c}
res={}; g_tot={}
for nm,e in terms.items():
    g1,res[nm]=run(e)
    for k,c in g1.items(): g_tot[k]=g_tot.get(k,zero)+c
print('   the sum of the ten terms as an integral over t, coefficients of L_w(t) (- is L = 1):')
for k,c in sorted(g_tot.items(),key=lambda p:(len(p[0]),p[0])): print('    ',''.join(map(str,k)) or '-',':',sp.apart(c.as_expr(),ts))

print('3. the constants L_w(1)')
z3,l2=sp.zeta(3),sp.log(2); z2=sp.pi**2/6
# C = int_0^1 log(1+x)^2/x,  E = int_0^1 log(1-x) log(1+x)/x:   2 zeta(3) + C + 2E = zeta(3),  2 zeta(3) + C - 2E = 7/2 zeta(3)
C_,E_=sp.symbols('C E'); sol=sp.solve([2*z3+C_+2*E_-z3,2*z3+C_-2*E_-sp.Rational(7,2)*z3],[C_,E_]); C1,E1=sol[C_],sol[E_]
# I = int log x log(1-x)/(1+x),  K = int log x log(1+x)/(1-x):  I - K = -E,
# I + K + zeta(3) - C/2 = (1/2) [ -psi''(1/2)/2 + (gamma+psi(1/2)) psi'(1/2) ]
h_=sp.Rational(1,2); beta=sp.expand(sp.simplify(sp.expand_func(-sp.polygamma(2,h_)/2+(sp.EulerGamma+sp.digamma(h_))*sp.polygamma(1,h_))))
assert sp.simplify(beta-(7*z3-sp.pi**2*l2))==0
I_,K_=sp.symbols('I K'); I1=sp.expand(sp.solve([I_-K_+E1,I_+K_+z3-C1/2-beta/2],[I_,K_])[I_])
Z={():sp.Integer(1),(0,1):-z2,(2,1):z2/2,(0,1,1):z3,(2,1,1):-sp.Rational(3,4)*z3,(2,2,1):-C1/2,(0,2,1):I1}
for k,c in Z.items():
    if k: print('    ',''.join(map(str,k)),'=',c)

print('4. closed forms, and the difference from a numerical integration over tau and v')
mp.mp.dps=90
fn=[sp.lambdify((T,v),e.subs({l:sp.log(1+V/T),la:sp.log(a_)}).subs({Vs:V,as_:a_}),'mpmath',cse=True) for e in terms.values()]
def nodes(h):
    for k in range(-int(3.6/h),int(3.6/h)+1):
        q=mp.exp(mp.pi*mp.sinh(k*h)); wt=h*mp.pi*mp.cosh(k*h)*q/(1+q)**2
        if wt>1e-22: yield q/(1+q),wt
nd=list(nodes(mp.mpf(1)/11)); I=[mp.mpf(0)]*len(fn)
for T0,w0 in nd:            # v or 1-v = tau ((1+1/(2 tau))^y - 1) resolves the corners
    L0=mp.log(1+1/(2*T0))
    for y0,w1 in nd:
        E0=T0*mp.exp(L0*y0); v0=E0-T0
        for i,f in enumerate(fn): I[i]+=w0*w1*L0*E0*(f(T0,v0)+f(T0,1-v0))
total=-sp.Rational(5,4)     # mu(H) without the term -(1/2) ln(lambda^2/kappa^2)
for i,(nm,r) in enumerate(res.items()):
    val=sp.expand(sum(sp.Rational(int(c.numerator),int(c.denominator))*Z[k] for k,c in r.items())); total+=val
    d=abs(mp.mpf(sp.N(val,40))-I[i]); assert d<1e-12,(nm,d); print('    ',nm,'=',val,'  [%s]'%mp.nstr(d,2))
total=sp.expand(total); print('IIc =',total,'=',sp.N(total,20))
petermann=-sp.Rational(67,24)+sp.pi**2/18+sp.pi**2/3*l2-z3/2
print('equal to the closed form of Petermann (1957):',sp.expand(total-petermann)==0)
