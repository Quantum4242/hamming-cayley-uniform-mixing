"""Exact fixed-block certificate and visualization data for the switch family.

The proof classifies all involution choices by two counts, not by enumerating
128 graphs. The finite computation verifies the base 64-character table,
and nine parameter representatives; the general formulas are algebraic.
"""
from itertools import product
from collections import Counter
from math import comb
import sympy as sp
from relation_clock import X, prepare, add, neg, autocorrelations, integral_spectrum_test

P={1:[2,6],2:[1,4],3:[4,5],4:[0,2],5:[],6:[1,2],7:[0,1,2]}
Q=(4,4,4)
def vec(p,u=0): return tuple(((p>>i)&1)+2*((u>>i)&1) for i in range(3))
S0=[vec(p,h) for p,U in P.items() for u in U for h in (u,u^p)]
assert len(S0)==len(set(S0))==26
G=list(product(range(4),repeat=3))
zero=(0,0,0)
E=(1,0,1); H=(1,2,3); FORCED=(0,2,2)
# Independent integer spectrum from actual connection list.
def levels(S):
    roots=(1,0,-1,0)
    return {a:sum(roots[sum(i*j for i,j in zip(a,s))%4] for s in S) for a in G}
def word_levels(S):
    vals=levels(S); a0=vals[zero]
    assert all((v-a0)%2==0 for v in vals.values())
    return {a:(v-a0)//2 for a,v in vals.items()}
def hist(W,e):
    return Counter(W[add(a,e,Q)]-W[a] for a in G)
def fold(h):
    return {k:h[k]+h[-k] if k else h[0] for k in range(max(map(abs,h))+1) if h[k]+h[-k]}
def block(W,e):
    R={}
    for a in G:
        l=tuple(v%2 for v in a);h=R.setdefault(l,Counter())
        h[(W[add(a,e,Q)]-W[a])%8]+=1
    mod=sp.Poly(X**4+1,X,domain=sp.ZZ)
    return {l:sp.Poly(sum(c*X**k for k,c in h.items()),X,domain=sp.ZZ).rem(mod).as_expr() for l,h in R.items()}
def at_clock(W,e,j):
    h=hist(W,e)
    return sp.Poly(sum(c*X**((j*k)%8) for k,c in h.items()),X,domain=sp.ZZ).rem(sp.Poly(X**4+1,X,domain=sp.ZZ)).as_expr()
def cos_exact(k,j):return sp.expand_trig(sp.cos(sp.pi*k*j/4))
def sin_exact(k,j):return sp.expand_trig(sp.sin(sp.pi*k*j/4))

def main():
    W=word_levels(S0)
    d=prepare(Q,S0)
    assert d is not None and d[-1]==1 and d[-2]==2
    _,_,words,v,_,_=d
    assert all(words[a]==tuple(W[a]*k for k in v) for a in G)
    force=fold(hist(W,FORCED))
    assert force=={0:32,4:30,12:2}
    print('FORCED CLOCK',FORCED,force,'theta=2t')
    # All nontrivial even characters sum to zero at forced clocks;
    # odd-displacement *conditional* sums vanish except four rows.
    for e in G[1:]:
        B=block(W,e)
        if all(i%2==0 for i in e):
            assert sum(B.values())==0
        elif e in (E,neg(E,Q),H,neg(H,Q)):
            for l,z in B.items():
                want=0 if sum(l)%2 else (8 if e in (E,neg(E,Q)) else -8*(-1)**l[1])
                assert z==want,(e,l,z,want)
        else:
            assert all(z==0 for z in B.values()),(e,B)
    print('PASS all 63 displacement rows; 4 exceptional odd rows, all other odd blocks zero')
    print('ACTIVE PAIRS {1,6}, {3,4}; inactive {2,5,7}')
    counts={'IUM':0,'UAM-only':0,'impossible':0}
    for m,n in product(range(3),repeat=2):
        I=[1,6][:m]+[3,4][:n]
        S=S0+[vec(0,r) for r in I];V=word_levels(S)
        assert fold(hist(V,FORCED))==force
        out=integral_spectrum_test(Q,S)
        cls='IUM' if (m,n) in ((2,0),(0,2)) else 'UAM-only' if (m+n)%2 else 'impossible'
        assert out['IUM']==(cls=='IUM')
        for j in (1,3,5,7):
            # Evaluation via the exact polynomial basis; map X -> exp(pi i/4).
            z=(1+sp.I)/sp.sqrt(2)
            for e in G[1:]:
                got=sp.expand_complex(at_clock(V,e,j).subs(X,z)).simplify()
                want=(32*cos_exact(m,j)*cos_exact(n,j) if e in (E,neg(E,Q)) else
                      32*sin_exact(m,j)*sin_exact(n,j) if e in (H,neg(H,Q)) else 0)
                assert sp.simplify(got-want)==0,(m,n,j,e,got,want)
        multiplicity=8*comb(2,m)*comb(2,n)
        counts[cls]+=multiplicity
        print(f'{m},{n} {cls:10} multiplicity={multiplicity:2} IUM gcd={out["gcd"]}')
    assert counts=={'IUM':16,'UAM-only':64,'impossible':48}
    print('TOTALS',counts)
    # The two possible irrational types have the same sign at each clock,
    # hence a common-time Cartesian product cannot contain two UAM-only factors.
    for j in (1,3,5,7):
        assert sp.simplify(sin_exact(2,j)*sin_exact(1,j)-cos_exact(1,j))==0
    print('PASS product obstruction: common sign, two nonzero factors imply nonzero correlation')
if __name__=='__main__':main()
