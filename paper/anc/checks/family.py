"""Lower-corner membership in Q_q. Run e.g. python3 family.py 11 363 363 -363."""
from verify import B,V,axes,PANEL,add,sub,mul,dot,product
from math import gcd
import sys
if not __debug__: raise RuntimeError("Run without -O")
def build(q):
    if q<11 or gcd(q,210)!=1:raise ValueError("q>=11, coprime to 210 required")
    D=6*q
    p=D*q
    def in_region(x):
        v,y=zip(*(divmod(i+D//2,D) for i in x))
        b,u=zip(*(divmod(i,q) for i in y))
        l,w=B[b]
        rhs=(0 if l=='O' else (q-1)//2 if l=='F'
             else u[l] if b[l]>=3 else q-1-u[l])
        return (dot(v,w)-rhs)%q==0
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
    def test():
        check()
        r=(q-1)//2
        quadrants=[int(occupied((-p+3*q-1+i,-p+q-1+j,-p+2*q+r+1)))
                   for i,j in [(0,0),(1,0),(0,1),(1,1)]]
        assert quadrants==[0,1,1,0]
        for b in B:
            x=tuple(q*(z-3)+i for z,i in zip(b,[0,1,q-1]))
            assert sum(in_region(sub(x,mul(j*D,(1,2,4)))) for j in range(q))==1
        print('q',q,'pitch',p,'volume',7*p**3//q,'local geometry OK')
    return occupied,test
if __name__=='__main__':
    if len(sys.argv)==5:
        print(int(build(int(sys.argv[1]))[0](tuple(map(int,sys.argv[2:])))))
    elif len(sys.argv)==1:
        from solid import occupied
        for q in [11,13,17,121,143]:
            contains,test=build(q)
            test()
            if q==11:
                assert all(occupied(x)==contains(x) for x in
                           product(range(-733,734,89),repeat=3))
    else:raise SystemExit('Usage: python3 family.py [q x y z]')
