"""Exact point query for the proposed solid. No array proportional to the volume is needed.
python solid.py x y z   tests the cubie with that integer lower corner.
python solid.py         tests all edits and the local socket conditions.
"""
from verify import add, sub, mul, p, PANEL, V, axes, in_region, product
import sys
def inside_base(x):
    v=tuple(1 if a>=0 else -1 for a in x)
    return all(-p<=a<p for a in x) and v in V and in_region(sub(x,mul(p//2,v)))
additions=set()
cuts=set()
ports=[]
for (v,n),(h,b) in PANEL.items():
    m=mul(p//2,add(v,n))
    def place(j):
        w=add(b,mul(2*j-1,n))
        return tuple((z-1)//2 for z in w)
    for j in range(1,h+1):
        w=place(j)
        tip=add(m,w)
        base=sub(m,add(w,(1,1,1)))
        cuts.add(base);additions.add(tip)
    ports.append((base,tip,n))
def occupied(x):
    return x in additions or (x not in cuts and inside_base(x))
def check():
    assert len(additions)==len(cuts)==32 and not additions&cuts
    assert all(inside_base(b) for b in cuts)
    assert not any(inside_base(b) for b in additions)
    for b,t,n in ports:
        assert {a for a in axes if not occupied(add(b,a))}=={n}
        assert {a for a in axes if occupied(add(t,a))}=={mul(-1,n)}
        for d in product(range(-1,2),repeat=3):
            if any(a*r>0 for a,r in zip(n,d)) or not any(d):continue
            assert occupied(add(b,d))
    tips={t for b,t,n in ports}
    for t in cuts|additions:
        for a in axes+[(0,0,0)]:
            b=add(t,a)
            if occupied(b):assert (sum(occupied(add(b,r)) for r in axes)==1)==(b in tips)
    for a in range(3):
        assert min(t[a] for t in tips)==-p-2 and max(t[a] for t in tips)==p+1
    print('32 cuts and additions, 24 sockets and tips, backing cubes, altered degrees and box extents verified.')
if __name__=='__main__':
    if len(sys.argv)==1:check()
    elif len(sys.argv)==4:print(int(occupied(tuple(map(int,sys.argv[1:])))))
    else:raise SystemExit('Use no arguments or three integers.')
