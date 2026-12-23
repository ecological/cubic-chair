"""A second enumeration path, sharing only the stated parameters and tables.
This is for error detection, not independent review. Use Python 3.10+.
"""
from itertools import product, permutations
from collections import Counter
from verify import DATA,table,special
if not __debug__: raise RuntimeError("Run without -O")
def difference(x,y): return tuple(u-v for u,v in zip(x,y))
def plus(x,y): return tuple(u+v for u,v in zip(x,y))
def neg(x):return tuple(-u for u in x)
def inner(a,b):return sum(x*y for x,y in zip(a,b))
unit=[(1,0,0),(0,1,0),(0,0,1)]
def cross(a,b):
    x,y,z=a;u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)
normals=[v for e in unit for v in [neg(e),e]]
proper=[(x,y,cross(x,y)) for x in normals for y in normals if not inner(x,y)]
frames=proper+[tuple(map(neg,R)) for R in proper]
def apply(R,x):return tuple(inner(row,x) for row in R)
def projective(w):
    v=tuple(t%11 for t in w)
    return min(tuple(t*k%11 for t in v) for k in range(1,11))
def regions():
    W={};S=[]
    for b in product(range(6),repeat=3):
        for r in table:
            ref=tuple(2*int(x)-5 for x in r)
            for R in proper:
                if apply(R,ref)==tuple(2*y-5 for y in b):
                    w=apply(R,special.get(r,tuple(1 if y>0 else -1 for y in ref)))
                    assert W.setdefault(b,projective(w))==projective(w)
    assert len(W)==216
    for hand in [1,-1]:
        for t in W:
            if all(W[b]==W[tuple((hand*x+y)%6 for x,y in zip(b,t))] for b in W):S.append((hand,t))
    assert S==[(1,(0,0,0))]
    print('Only identity preserves block directions under shifts and shifted inversion.')
    L=set(W.values())
    D={a for a in product(range(11),repeat=3) if 0 not in {inner(w,a)%11 for w in L}}
    assert D=={tuple(k*t%11 for t in apply(R,(1,2,4))) for k in range(1,11) for R in proper}
    # Enumerate by first coordinate. Do not fix the second point or use a clique search.
    rows=[sorted(v for v in D if v[0]==i) for i in range(11)]
    def fill(A):
        if len(A)==11:
            a=A[1]
            assert all(v==tuple(i*t%11 for t in a) for i,v in enumerate(A))
            return 1
        return sum(fill(A+[v]) for v in rows[len(A)] if all(
          tuple((x-y)%11 for x,y in zip(v,w)) in D for w in A))
    assert fill([(0,0,0)])==24
    print('Rooted sets of eleven, without normalizing the second point: 24. All are lines.')
    for a in rows[1]:
        pts={tuple(i*t%11 for t in a) for i in range(11)}
        assert sum({tuple(v%11 for v in apply(R,b))for b in pts}==pts for R in proper)==1
    print('Every one of the 24 lines has trivial proper stabilizer.')
def chairs(exact):
    # Store ordinary cell indices, along with the actual outward face and placed key vector.
    V=set(product((-1,1),repeat=3))-{(1,1,1)}
    boundary=[(x,n) for x in sorted(V) for n in normals if plus(plus(x,n),n) not in V]
    def placement(R,c):
        def cell(x):return tuple((v-1)//2+t for v,t in zip(apply(R,x),c))
        keys={}
        for (x,n),word in zip(boundary,DATA):
            a=cell(x);b=plus(a,apply(R,n))
            w=tuple({'+':1,'-':-1,'0':0}[t] for t in word[1:])
            keys[a,b]=(word[0],apply(R,w))
        return frozenset(map(cell,V)),keys
    def fit(A,B):
        X,K=A;Y,J=B
        if X&Y:return False
        for (a,b),(t,s) in K.items():
            if b in Y:
                u,r=J[b,a]
                if u!=t or (exact and s!=neg(r)):return False
        return True
    ref=placement(unit,(0,0,0))
    empty={b for a,b in ref[1]}
    poses=[];desc=[]
    # All candidate translations come from pairing a donor cell with a required site.
    for R in (frames if exact else proper):
        X,_=placement(R,(0,0,0))
        for c in {difference(b,x) for b in empty for x in X}:
            P=placement(R,c)
            if fit(ref,P):poses.append(P);desc.append((R,c))
    good=[set() for _ in poses]
    for i,A in enumerate(poses):
        for j in range(i):
            if fit(A,poses[j]):good[i].add(j);good[j].add(i)
    nbr={v:{i for i,P in enumerate(poses) if v in P[0]}for v in empty}
    def fill(need,available):
        if not need:
            yield ();return
        for i in nbr[min(need)]&available:
            for rest in fill(need-poses[i][0],available&good[i]):yield (i,)+rest
    F=list(fill(empty,set(range(len(poses)))))
    visible={desc[i] for patch in F for i in patch}
    if exact:
        assert (len(poses),len(F),len(visible))==(307,154,34)
        assert all(R in proper for R,c in visible)
    else:
        def reverse(R,c):
            M=tuple(zip(*R))
            return M,neg(apply(M,c))
        kept=[A for A in F if all(reverse(*desc[i]) in visible for i in A)]
        assert (len(poses),len(F),len(kept))==(572,197,145)
        assert Counter(map(len,kept))=={7:128,8:17}
    print('Direct placement check', 'exact' if exact else 'depth',len(poses),len(F),len(visible))
if __name__=='__main__':
    regions()
    chairs(True)
    chairs(False)
