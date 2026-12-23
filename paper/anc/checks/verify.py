"""Finite lemmas for the eleven-network chair. Python 3.10+, no dependencies.
See the proof for the arguments extending the tests to every tiling.
All physical key vectors and logical cubie centers are doubled in the chair test.
"""
from itertools import permutations, product
from collections import Counter,defaultdict
from functools import lru_cache
if not __debug__: raise RuntimeError("Assertions are required")
I=(1,2,3)
Z=(0,0,0)
signs=list(product((-1,1),repeat=3))
axes=[tuple(a*(j==k) for k in range(3)) for j in range(3) for a in [-1,1]]
def mul(n,x):return tuple(n*a for a in x)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cross(a,b):return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def act(R,x):return tuple(x[abs(a)-1]*(1 if a>0 else -1) for a in R)
def inv(R):return tuple(R.index(a)+1 if a in R else -R.index(-a)-1 for a in I)
def det(R):
    x,y,z=R;i,j,k=map(abs,R)
    return (j-i)*(k-i)*(k-j)*x*y*z//12
ALL=[tuple(x*y for x,y in zip(p,s)) for p in permutations(I) for s in signs]
G=[R for R in ALL if det(R)==1]
assert len(G)==24 and all(act(inv(R),R)==I for R in ALL)
def pose_inv(P):
    R,c=P
    S=inv(R)
    return S,act(S,mul(-1,c))
def compose(P,Q):
    R,c=P;S,d=Q
    return act(R,S),add(c,act(R,d))
def relative(P,Q):return compose(pose_inv(P),Q)
V=signs[:-1]
panels=[(v,n) for v in V for n in axes if add(v,mul(2,n)) not in V]
# Directly specify the depth and twice the placed tangent offset.
DATA="""10+- 1-0+ 2+-0 10-- 1+0+ 2-+0 10++ 2+0- 1--0
20-+ 10-+ 1-0- 1++0 20-+ 1-0- 1++0 10++ 2+0- 1+0- 1--0
10-- 1+0+ 2-+0 2-+0""".split()
def port(n,word):
    b=tuple({'0':0,'+':1,'-':-1}[z] for z in word[1:])
    assert all(abs(z)+abs(r)==1 for z,r in zip(n,b))
    return int(word[0]),b
assert len(panels)==len(DATA)==24
PANEL={(v,n):port(n,item) for (v,n),item in zip(panels,DATA)}
kids=[(I,Z)]+list(zip([I,(2,1,-3),(1,-3,2),(3,-1,-2),(-3,2,1),(-2,3,-1),(-1,-2,3)],V))
def inflate(P):
    R,c=P
    return [compose((R,mul(2,c)),Q) for Q in kids]
@lru_cache(None)
def box(P):
    R,c=P
    return frozenset(add(mul(2,c),act(R,v))for v in V)
@lru_cache(None)
def faces(P):
    R,c=P
    return {(add(mul(2,c),act(R,add(v,n))),act(R,n)):(h,act(R,b))
            for (v,n),(h,b) in PANEL.items()}
root=(I,Z)
home=box(root)
shell_cells=frozenset(add(v,mul(2,n)) for v,n in panels)
@lru_cache(None)
def status(P):
    # -1 overlap, 0 separate, 1 no depth match, 2 only depth, 3 exact.
    if home & box(P):return -1
    if not shell_cells & box(P):return 0
    other=faces(P);val=3
    for (m,n),(h,b) in faces(root).items():
        k=other.get((m,mul(-1,n)))
        if k is None:continue
        a,y=k
        if h!=a:return 1
        if b!=mul(-1,y):val=2
    return val
def census(exact):
    group=ALL if exact else G
    cut=3 if exact else 2
    offsets=list(product(range(-2,3),repeat=3))
    touch=[(R,c) for R in group for c in offsets if status((R,c))>0]
    choices=[P for P in touch if status(P)>=cut]
    cover={u:{P for P in choices if u in box(P)} for u in shell_cells}
    @lru_cache(None)
    def allowed(P,Q):
        t=status(relative(P,Q))
        return t==0 or t>=cut
    def fill(open_cells,available,used):
        if not open_cells:
            yield frozenset(used);return
        A=min((cover[u]&available for u in open_cells),key=len)
        for P in A:
            nxt={Q for Q in available if allowed(P,Q)}
            yield from fill(open_cells-box(P),nxt,used+[P])
    shells=set(fill(shell_cells,set(choices),[]))
    present=set.union(*[set(s) for s in shells])
    print('exact' if exact else 'depth',len(touch),len(choices),len(shells),len(present))
    if exact:
        assert (len(touch),len(choices),len(shells),len(present))==(2388,307,154,34)
        assert sum(det(R)<0 for R,c in choices)==245
        print("Improper full-rule pairs before shell completion: 245")
        assert all(det(R)==1 for R,c in present)
        return
    keep=[s for s in shells if all(pose_inv(p) in present for p in s)]
    assert (len(touch),len(choices),len(shells),len(keep))==(1194,572,197,145)
    axial={mul(2,n) for n in axes}
    counts=Counter()
    for s in keep:
        X={c for R,c in s}
        assert len(X)==len(s) and X<=axial|set(signs)
        h=sum(add(mul(2,c),act(R,(1,1,1))) in home for R,c in s)
        counts[len(X&axial),len(X&set(signs)),h]+=1
        if not X&axial:
            assert X==set(signs) and set(kids[1:])<=s
            assert all(add(mul(2,c),act(R,(1,1,1))) in home for R,c in kids[1:])
        else:
            assert axial<=X and (1,1,1) in X
    print('surviving shell counts',sorted(counts.items()))
    assert counts=={(6,1,0):128,(6,2,1):16,(0,8,7):1}
def subdivision():
    assert all(det(R)==1 for R,c in kids)
    relaxation=lambda P:{k:h for k,(h,b) in faces(P).items()}
    assert [R for R in ALL if relaxation((R,Z))==relaxation(root)]==[(1,2,3),(2,1,3)]
    assert [R for R in ALL if faces((R,Z))==faces(root)]==[I]
    union=set().union(*(box(P) for P in kids))
    assert len(union)==56 and union=={add(mul(2,v),e) for v in V for e in signs}
    FF={k:h for P in kids for k,(h,b) in faces(P).items()}
    for (m,n),(h,b) in faces(root).items():
        tangents={sub(e,mul(dot(e,n),n)) for e in signs}
        assert len(tangents)==4
        assert sum(FF[add(mul(2,m),t),n]==2 for t in tangents)==h
    def join(A,B):
        out=set()
        for P in A:
            for Q in B:
                if P==Q and A is B:continue
                rel=relative(P,Q)
                s=status(rel)
                assert s in (0,3)
                if s==3:out.add(rel)
        return out
    C=join(kids,kids)
    sizes=[len(C)]
    for _ in range(2):
        C=C.union(*(join(kids,inflate(P)) for P in C))
        sizes.append(len(C))
    assert sizes==[21,30,30]
    print('substitution contact closure',sizes)
if __name__=='__main__':
    subdivision()
    census(True)
    census(False)

# Periodic support. In grid coordinates the cubie x+[0,1]^3 has integer lower corner x.
q=11; D=66; p=726
table={'000':'O','001':'x','002':'x','011':'z','012':'z','013':'y',
       '022':'F','111':'O','112':'z','122':'y','222':'O'}
special={'001':(0,0,1),'002':(0,0,1),'011':(0,1,1),'013':(0,1,-1)}
def sign(b):return tuple(1 if t>=3 else -1 for t in b)
def blocks():
    B={}
    for key,k in table.items():
        b=tuple(map(int,key))
        w=special.get(key,sign(b))
        for R in G:
            d=act(R,tuple(2*i-5 for i in b))
            t=tuple((i+5)//2 for i in d)
            mode=k if k in 'OF' else next(j for j,i in enumerate(R) if abs(i)-1=='xyz'.index(k))
            desc=(mode,act(R,w))
            if t in B:assert B[t]==desc
            B[t]=desc
    assert len(B)==216
    return B
B=blocks()
def in_region(x):
    v=tuple((i+33)//66 for i in x)
    y=tuple((i+33)%66 for i in x)
    b=tuple(i//11 for i in y)
    u=tuple(i%11 for i in y)
    k,w=B[b]
    t=dot(v,w)%11
    return t==({'O':0,'F':5}[k] if k in ('O','F') else (u[k] if b[k]>=3 else 10-u[k]))
def check_blocks():
    H={b:set() for b,(k,w) in B.items() if isinstance(k,int)}
    assert len(H)==168
    bridges=Counter()
    for b,(k,w) in B.items():
        avoid=0
        for n in axes:
            j=next(i for i,r in enumerate(n) if r)
            d=add(b,n)
            r=tuple(i%6 for i in d)
            if r not in H:continue
            l,a=B[r]
            if j==l:continue
            if b not in H:
                if r==d:avoid+=1
                continue
            if k==j:continue
            if d!=r:
                if l!=k:bridges[n]+=1
            elif k!=l or mul(sign(b)[k],w)==mul(sign(r)[l],a):
                H[b].add(r)
        if b not in H: assert avoid>=2
    seen={next(iter(H))}
    Q=list(seen)
    for u in Q:
        for v in H[u]-seen:seen.add(v);Q.append(v)
    assert len(seen)==168 and all(bridges[n]>0 for n in axes)
    # Central cube and every face pad.
    assert all(B[b]==('O',sign(b)) for b in product((2,3),repeat=3))
    for n in axes:
        for b in product((2,3),repeat=3):
            d=tuple(0 if u<0 else 5 if u>0 else t for t,u in zip(b,n))
            assert B[d]==('F',sign(d)) and dot(mul(5,n),sign(d))==5
    # The thickness-2 cuts retain the interior-facing side of every pad block.
    for h in (1,2):
        S=set(product(range(11),repeat=3))-{(0,0,10-i) for i in range(h)}
        assert min(sum(add(a,n) in S for n in axes) for a in S)>=2
        A=[(0,0,0)];T=set(A)
        for x in A:
            for n in axes:
                y=add(x,n)
                if y in S and y not in T:A.append(y);T.add(y)
        assert T==S
    print('blocks, connected sheets, crossings by direction',len(B),len(seen),sorted(bridges.values()))
    print('pitch, node volume, tile volume',p,p**3//q,7*p**3//q)
def line(w):
    r=pow(next(x for x in w if x%q),-1,q)
    return tuple((t*r)%q for t in w)
def mod(u,n):return tuple(i%n for i in u)
def phases():
    # The projective coefficient field, ignoring the right side of its equation.
    lines={b:line(w) for b,(k,w) in B.items()}
    assert len(set(lines.values()))==13
    for n in axes:assert any(lines[b]!=lines[mod(add(b,n),6)] for b in B)
    for eps in (1,-1):
        def transform(b,t):
            return tuple((a+eps*x-int(eps<0))%6 for x,a in zip(b,t))
        shifts=[t for t in B if all(lines[b]==lines[transform(b,t)] for b in B)]
        assert shifts==([Z] if eps==1 else [])
        print('coefficient pattern, sign',eps,'shifts',shifts)
    v=(1,2,4)
    direct={u for u in product(range(q),repeat=3) if all(dot(u,w)%q for w in set(lines.values()))}
    orbit={line(act(R,v)) for R in G}
    assert len(orbit)==24 and {R for R in G if line(act(R,v))==line(v)}=={I}
    assert len(direct)==240 and {line(u) for u in direct}==orbit
    # Normalize two points to zero and v, then enumerate all possible completions.
    A={u for u in direct if mod(sub(u,v),q) in direct}
    assert len(A)==45
    H={u:{t for t in A if mod(sub(u,t),q) in direct} for u in A}
    def extend(points,available):
        if len(points)==11:
            yield frozenset(points);return
        pool=set(available)
        while len(points)+len(pool)>=11:
            a=min(pool);pool.remove(a)
            yield from extend(points+[a],pool&H[a])
    complete=list(extend([Z,v],A))
    assert complete==[frozenset(mod(mul(i,v),q) for i in range(q))]
    print('offsets, directions, candidates after two, full completions',len(direct),len(orbit),len(A),len(complete))
if __name__=='__main__':
    check_blocks()
    phases()
