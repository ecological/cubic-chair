"""Exact chair geometry. Centers are in doubled spatial coordinates.
Poses (R, c) store centers c in ordinary units and signed row indices R."""
from itertools import product, permutations
from collections import Counter
from functools import lru_cache

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(n,a): return tuple(n*x for x in a)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def act(r,x): return tuple(x[i-1] if i>0 else -x[-1-i] for i in r)
def det(r): return (-1)**(sum(i<0 for i in r)+sum(abs(i)>abs(j) for i,j in ((r[0],r[1]),(r[0],r[2]),(r[1],r[2]))))
I=(1,2,3)
J=(2,1,3)
O=(0,0,0)
base=I,O
N=(1,1,1)
V=list(product((-1,1),repeat=3))[:-1]
axes=[mul(s,e) for e in [(1,0,0),(0,1,0),(0,0,1)] for s in (-1,1)]
P=[(v,n) for v in V for n in axes if add(v,mul(2,n)) not in V]
M=frozenset([3,6,8,10,14,18,23,24])
colors='BWG' 'WBG' 'BGW' 'GWBW' 'GWB' 'WGBB' 'BWGG'
arrows=('0+0 +00 ++0 0+0 +00 ++0 00+ +0+ +00 0-- 0+0 00- 0-0 0++ 00+ 0+0 00- -0- +00 -00 0-0 -00 --0 ++0').split()
arrows=[tuple('0+'.find(c) for c in a) for a in arrows]
assert frozenset(i+1 for i,c in enumerate(colors) if c=='G')==M
G=[act(s,p) for p in permutations(I) for s in product(*[(-i,i) for i in I])]
R=[r for r in G if det(r)>0]
K=list(zip([I,(2,1,-3),(1,-3,2),(3,-1,-2),(-3,2,1),(-2,3,-1),(-1,-2,3),I], V+[O]))
def prod(g,h):
 r,x=g; s,y=h
 return act(r,s),add(x,act(r,y))
def inv(g):
 r,x=g
 t=tuple(r.index(i)+1 if i in r else -1-r.index(-i) for i in I)
 return t, mul(-1,act(t,x))
def relative(g,h):return prod(inv(g),h)
def children(g):
 r,x=g;return [prod((r,mul(2,x)),h) for h in K]
@lru_cache(None)
def geo(g):
 r,x=g
 def f(w):return add(mul(2,x),act(r,w))
 return frozenset(map(f,V)),{f(add(v,n)):i for i,(v,n) in enumerate(P,1)}
root,faces=geo(base)
ring={add(v,mul(2,n)) for v,n in P}
def opposite(i):
 v,n=P[i-1];return add(v,mul(2,n))
def pair(g,h):
 v,p=geo(g);w,q=geo(h)
 return [(p[k],q[k]) for k in p.keys() & q.keys()]
def contacts(rots=R):
 for g in product(rots,product(range(-2,3),repeat=3)):
  w,q=geo(g)
  if not w&root and w&ring:yield g
def agrees(g,h):
 return not geo(g)[0]&geo(h)[0] and all((i in M)==(j in M) for i,j in pair(g,h))
def search(B, need, compat=agrees):
 Vlist=[geo(g)[0] for g in B]; cover={x:{i for i,v in enumerate(Vlist) if x in v} for x in need}
 bad=[{j for j,h in enumerate(B) if not compat(g,h)} for g in B]
 def dfs(left,avail,chosen):
  if not left:
   yield frozenset(chosen)
   return
  x=min(left,key=lambda x:len(cover[x]&avail))
  for i in cover[x]&avail:
   yield from dfs(left-Vlist[i],avail-bad[i],chosen+[B[i]])
 yield from dfs(set(need),set(range(len(B))),[])
