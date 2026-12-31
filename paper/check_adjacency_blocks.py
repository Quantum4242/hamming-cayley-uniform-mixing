"""Exact block identity for the pictured 64-vertex graph. Bit order is the
same as switch_family.py: integer 1 represents the first coordinate."""
import itertools
import numpy as np
from draw_structures import gen_switch
masks={1:[2,6],2:[1,4],3:[4,5],4:[0,2],5:[],6:[1,2],7:[0,1,2]}
U={a:set(hs)|{h^a for h in hs} for a,hs in masks.items()}
A,B=gen_switch()
for p,r,h,k in itertools.product(range(8),repeat=4):
    a=p^r
    high=k^h^(p & (~r & 7))
    expect=1 if a and high in U[a] else 0
    new=2 if a==0 and high in {1,6} else expect
    assert (A[8*p+h,8*r+k],B[8*p+h,8*r+k])==(expect,new)
assert np.sum(A!=0)//2==832 and np.sum(B!=0)//2==896
assert np.sum(B==2)//2==64 and np.all(A.T==A) and np.all(B.T==B)
print("4096 entries in each matrix: block formula exact; 832/896 edges; 64 new involution edges.")
