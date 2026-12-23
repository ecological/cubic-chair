"""Consistency checks connecting the two geometries, marked chairs and seed."""
import verify as v
import chair as c
from itertools import permutations,product
import csv
from pathlib import Path
if not __debug__:raise RuntimeError("Run without -O")
assert v.panels==c.P and set(v.kids)==set(c.K)
assert {i for i,(h,b) in enumerate(v.PANEL.values(),1) if h==2}==c.M
expected=[(16,9),(20,13),(22,12),(4,7),(21,17),(5,15),(9,16),(0,0)]
for i,edge in zip(sorted(c.M),expected):
    y,n=c.P[i-1]
    E=[]
    for e in c.axes:
        if v.dot(n,e):continue
        z=c.add(y,c.mul(2,e))
        if z in c.V:
            j=c.P.index((z,n))+1 if (z,n) in c.P else 0
            if j not in c.M:E.append((e,j))
    assert len({tuple(map(abs,e))for e,j in E})==2 and tuple(j for e,j in E)==edge
C0={c.relative(g,h) for g,h in permutations(c.K,2) if c.pair(g,h)}
def expand(A):
    return C0|{c.relative(g,h)for z in A for g in c.K for h in c.children(z) if c.pair(g,h)}
C=expand(C0)
L=C|{((-1,3,2),(-2,0,0)),((3,-2,1),(0,-2,0))}
assert len(C)==30 and len(L)==32 and expand(C)==C and expand(L)==L
for r,t in L:
    for i,j in c.pair(c.base,(r,t)):
        h,b=v.PANEL[c.P[i-1]]
        h1,b1=v.PANEL[c.P[j-1]]
        assert h==h1
        assert b==c.mul(-1,c.act(r,b1))
    assert (c.act(c.J,c.act(r,c.J)),c.act(c.J,t)) in L
print('Protected edges, both transfer tables and all 32 full-rule contacts and their J-conjugates agree.')
def properize(r):return r if c.det(r)>0 else c.act(r,c.J)
def transform(r,A):
    return {(properize(c.act(r,s)),c.act(r,t))for s,t in A}
seed={(properize(tuple((j+1)*a for j,a in enumerate(e))),e)
      for e in product((-1,1),repeat=3)}
assert transform(c.J,c.K)==set(c.K)
assert all(c.agrees(g,h) and (not c.pair(g,h) or c.relative(g,h) in C)
           for g,h in permutations(seed,2))
assert seed<=set().union(*(c.children(g) for g in seed))
assert all(c.act(r,c.N)==t for r,t in seed)
stab={r for r in c.G if transform(r,seed)==seed}
assert len(stab)==16 and len(stab&set(c.R))==8
print('Nested seed in the ordinary language. Stabilizer orders 16 and 8.')
base={x for x in product(range(4),repeat=3) if min(x)<2}
plus=set()
minus=set()
for (x,n),(h,b) in v.PANEL.items():
    if h==1: continue
    m=c.add((2,2,2),c.add(x,n))
    w=c.add(b,n)
    plus.add(c.add(m,tuple(a//2 for a in w)))
    minus.add(c.add(m,tuple(-a//2 for a in w)))
with Path(__file__).with_name('cells56.csv').open() as f:
    rows=csv.reader(f)
    next(rows)
    assert (base-minus)|plus=={tuple(map(int,a))for a in rows}
assert (len(plus),len(minus))==(8,8)
print('56-cube lower corners match the eight long-key directions.')
