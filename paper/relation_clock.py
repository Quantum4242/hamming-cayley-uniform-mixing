"""Exact small-input reference for the relation-code rational-clock test.

Computes the *actual* integer gap lattice in the cyclotomic power basis,
the target-character word histogram, and integer autocorrelation blocks
modulo the primitive rational direction. No floating point; not an
efficient implementation for enormous groups.
For rank <= 2 the rational-fibre criterion also characterizes physical
rational mixing clocks by the classical arithmetic argument. At higher
rank that implication uses the stated transcendence-rank property.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, lcm
from functools import reduce
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

X=sp.Symbol("x")

def add(a,b,q): return tuple((x+y)%m for x,y,m in zip(a,b,q))
def neg(a,q): return tuple(-x%m for x,m in zip(a,q))
def order(a,q): return lcm(*(m//gcd(x,m) for x,m in zip(a,q)))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))

def prepare(moduli, connection):
    q=tuple(moduli); assert q and all(m>=2 for m in q); n=sp.prod(q); L=lcm(*q)
    zero=(0,)*len(q); G=list(product(*(range(m) for m in q)))
    S={tuple(a) for a in connection}
    assert zero not in S and S=={neg(a,q) for a in S}
    assert all(a in G for a in S)
    reach={zero}; stack=[zero]
    while stack:
        a=stack.pop()
        for s in S:
            v=add(a,s,q)
            if v not in reach: reach.add(v); stack.append(v)
    if len(reach)!=n: return None
    reps=sorted(s for s in S if s<=neg(s,q))
    cyclo=sp.Poly(sp.cyclotomic_poly(L,X),X,domain=sp.ZZ)
    r0=cyclo.degree()
    def rootvec(k):
        p=sp.Poly(X**(k%L),X,domain=sp.ZZ).rem(cyclo)
        return sp.Matrix([p.nth(j) for j in range(r0)])
    one=rootvec(0)
    gap={}
    for s in reps:
        b=order(s,q)
        for j in range(b):
            gap[s,j]=(rootvec((L//b)*j)-one if b==2 else
                       rootvec((L//b)*j)+rootvec(-(L//b)*j)-2*one)
    B=hermite_normal_form(sp.Matrix.hstack(*gap.values()))
    rank=B.cols
    assert rank and B.rank()==rank
    words={}
    for key,v in gap.items():
        w=B.gauss_jordan_solve(v)[0]
        assert all(x.q==1 for x in w) and B*w==v
        words[key]=tuple(int(x) for x in w)
    # B spans the exact integer column lattice, not just its Q-span.
    # Rational direction is the primitive integral vector of coordinates
    # with no nonconstant cyclotomic coefficients.
    axis=B[1:,:].nullspace()
    assert len(axis)==1
    a=axis[0]; den=lcm(*(int(x.q) for x in a))
    v=tuple(int(x*den) for x in a)
    g=reduce(gcd,(abs(x) for x in v)); v=tuple(x//g for x in v)
    beta0=(B*sp.Matrix(v))[0]
    if beta0<0: v=tuple(-x for x in v); beta0=-beta0
    assert beta0.is_Integer and beta0>0 and all(x==0 for x in (B*sp.Matrix(v))[1:])
    W={}
    for a in G:
        w=[0]*rank
        for s in reps:
            b=order(s,q)
            e=sum(ai*si*(L//m) for ai,si,m in zip(a,s,q))%L
            assert e%(L//b)==0
            lo=words[s,e//(L//b)]
            for j,x in enumerate(lo): w[j]+=x
        W[a]=tuple(w)
    return q,G,W,v,int(beta0),rank

def autocorrelations(q,G,W):
    zero=(0,)*len(q)
    for e in G:
        if e==zero: continue
        yield e,Counter(sub(W[add(a,e,q)],W[a]) for a in G)

def blocks(c,v):
    # Projection to the quotient Z^r / Zv encoded by cross-products.
    j=next(i for i,x in enumerate(v) if x)
    groups={}
    for word,m in c.items():
        k=tuple(v[j]*word[i]-v[i]*word[j] for i in range(len(v)) if i!=j)
        if k not in groups: groups[k]=(word,Counter())
        anchor,h=groups[k]
        diff=word[j]-anchor[j]
        assert diff%v[j]==0
        t=diff//v[j]
        assert tuple(word[i]-anchor[i] for i in range(len(v)))==tuple(t*x for x in v)
        h[t]+=m
    for _,h in groups.values():
        low=min(h)
        yield sp.Poly(sum(m*X**(j-low) for j,m in h.items()),X,domain=sp.ZZ)

def rational_clock_test(moduli, S):
    d=prepare(moduli,S)
    if d is None: return {"connected":False,"orders":[]}
    q,G,W,v,beta0,rank=d
    polynomials=[p for _,c in autocorrelations(q,G,W) for p in blocks(c,v)]
    assert polynomials
    width=min(p.degree() for p in polynomials)
    # gcd of nonnegative shifted integer block polynomials. A root of
    # unity of order m works on the full fibre iff Phi_m divides gcd.
    h=reduce(sp.gcd,polynomials)
    # phi(m)^2 >= m/2 by the prime factor formula.
    orders=[]
    for m in range(1,2*int(width)**2+1):
        if sp.totient(m)<=width and h.rem(sp.Poly(sp.cyclotomic_poly(m,X),X,domain=sp.ZZ)).is_zero:
            orders.append(m)
    # check singleton or m=1 exclusions directly
    assert 1 not in orders
    return {"connected":True,"n":len(G),"rank":rank,"primitive_integer":beta0,
            "blocks":len(polynomials),"min_width":int(width),
            "gcd_degree":int(h.degree()),"orders":orders}

def integral_spectrum_test(moduli,S):
    """All real times, not only rational multiples of pi, for integral target spectrum.
    Actual character gap words must lie on the rational direction of the exact source
    gap lattice; no integrality of individual local factors is required.
    """
    d=prepare(moduli,S)
    if d is None:return {"connected":False,"IUM":False}
    q,G,W,v,beta0,rank=d; j=next(i for i,a in enumerate(v) if a)
    M={}
    for x,w in W.items():
        if w[j]%v[j]: return None
        a=w[j]//v[j]
        if tuple(a*k for k in v)!=w:return None
        M[x]=a
    polynomials=[]
    for e in G:
        if e==(0,)*len(q):continue
        C=Counter(M[add(a,e,q)]-M[a] for a in G)
        assert all(C[k]==C[-k] for k in C)
        T=sp.Poly(C[0]+2*sum(c*sp.chebyshevt(k,X) for k,c in C.items() if k>0),X,domain=sp.ZZ)
        assert not T.is_zero and T.eval(1)==len(G)
        polynomials.append(T)
    h=reduce(sp.gcd,polynomials)
    roots=h.count_roots(-1,1)
    return {"connected":True,"rank_source":rank,"gcd":str(h.as_expr()),"root_count":int(roots),"IUM":bool(roots)}

def exact_example(name,q,S,expected):
    out=rational_clock_test(q,S)
    assert out["orders"]==expected,(name,out,expected)
    print(name,out)

if __name__=="__main__":
    exact_example("K2",(2,),[(1,)],[4])
    exact_example("C3",(3,),[(1,),(2,)],[3])
    exact_example("C4",(4,),[(1,),(3,)],[4])
    exact_example("C5",(5,),[(1,),(4,)],[])
    exact_example("K5",(5,),[(1,),(2,),(3,),(4,)],[])
    exact_example("C4 x K2",(4,2),[(1,0),(3,0),(0,1)],[4])
    # Complete four-vertex graph, group Z4: local gap lattice generator is 2,
    # mixing at pi/4 corresponds to order 4 on this rational axis.
    exact_example("K4",(4,),[(1,),(2,),(3,)],[4])
    print("PASS rational-fibre checks (integer lattice, no floating point)")
    for name,q,S,expected in (
      ("K2",(2,),[(1,)],True),("C3",(3,),[(1,),(2,)],True),
      ("C4",(4,),[(1,),(3,)],True),("K4",(4,),[(1,),(2,),(3,)],True),
      ("K5",(5,),[(1,),(2,),(3,),(4,)],False),
      ("C4 x K2",(4,2),[(1,0),(3,0),(0,1)],True)):
        out=integral_spectrum_test(q,S)
        assert out["IUM"]==expected,(name,out)
        print("ALL TIME",name,out)
    assert integral_spectrum_test((5,),[(1,),(4,)]) is None
    print("PASS integral-target exact all-time criterion")
    # A genuinely nonlinear 64-vertex family previously constructed by
    # the parity-interference switch. These are independent all-time
    # autocorrelation/GCD checks of the archived forced-clock analysis.
    P={1:[2,6],2:[1,4],3:[4,5],4:[0,2],5:[],6:[1,2],7:[0,1,2]}
    vec=lambda p,u:tuple(((p>>i)&1)+2*((u>>i)&1) for i in range(3))
    S4=[vec(p,u0) for p,U in P.items() for u in U for u0 in (u,u^p)]
    assert len(S4)==len(set(S4))==26
    for name,L,expected in (("none",[],False),("one",[4],False),("two",[3,4],True)):
        S=S4+[vec(0,j) for j in L]
        out=integral_spectrum_test((4,4,4),S)
        assert out["IUM"]==expected,(name,out)
        print("NONLINEAR SWITCH",name,"degree",len(S),out)
    print("PASS unrestricted-time nonlinear switch checks")
