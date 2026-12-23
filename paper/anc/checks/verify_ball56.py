"""Exact finite certificate for the 56-cell polyhedral ball.
Python 3.10+ standard library. Run WITHOUT -O. No files required.

Unit-cube indices use lower corners in [0,4)^3 before surface edits.
All internal centers are doubled relative to (2,2,2), while translations
are in whole unit or macro steps as indicated. A rotation/reflection is a
tuple listing the signed input axis for each output coordinate.
"""
from collections import Counter, defaultdict
from itertools import product, combinations, permutations
from functools import cache

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def mul(k,x):
    return tuple(k*a for a in x)

def act(r,x):
    return tuple(x[i-1] if i>0 else -x[-i-1] for i in r)

def compose(a,b):
    r,c = a
    s,d = b
    return act(r,s),add(c, act(r,d))

@cache
def inv(a):
    r,c = a
    s=tuple(r.index(i)+1 if i in r else -(r.index(-i)+1) for i in (1,2,3))
    return s,mul(-1,act(s,c))

def rel(a,b):
    return compose(inv(a),b)

def moved(a,x):
    r,c = a
    return add(act(r,x),mul(2,c))

def proper(r):
    return r[0]*r[1]*r[2]*(-1)**sum(abs(i)>abs(j) for i,j in combinations(r,2))==6

frames = [tuple(a*b for a,b in zip(s,p)) for p in permutations((1,2,3))
          for s in product((-1,1),repeat=3)]
origin = ((1,2,3),(0,0,0))
normals = [tuple(s*(i==j) for i in range(3)) for j in range(3) for s in (-1,1)]
def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i-1)%3]-a[(i-1)%3]*b[(i+1)%3] for i in range(3))

# Macrovoxels. Panel data from Section 3 in voxel, axis, sign order.
V = set(product((-1,1),repeat=3)) - {(1,1,1)}
panels = [(v,n) for v in sorted(V) for n in normals if add(v,mul(2,n)) not in V]
colors = 'BWG' 'WBG' 'BGW' 'GWBW' 'GWB' 'WGBB' 'BWGG'
arrows = ('0+0 +00 ++0 0+0 +00 ++0 00+ +0+ +00 0-- 0+0 00- '
          '0-0 0++ 00+ 0+0 00- -0- +00 -00 0-0 -00 --0 ++0').split()
arrows = [tuple('-0+'.index(c)-1 for c in a) for a in arrows]
assert len(panels)==len(colors)==len(arrows)==24
ring = {add(v,mul(2,n)) for v,n in panels}
base = {x for x in product(range(4),repeat=3) if min(x)<2}
bumps,dents = set(),set()
for (v,n),color,a in zip(panels,colors,arrows):
    if color!='G':
        continue
    # For macro v=(-1,-1,-1), lower cell index 0, face center indexes average 0.5 = 1/2.
    center=tuple(2*i+3 for i in v)
    b=cross(n,a)
    for sign in (-1,1):
        pos=add(add(center,mul(2+sign,n)),mul(sign,b))
        assert all(k%2==0 for k in pos)
        (bumps if sign==1 else dents).add(tuple(k//2 for k in pos))
assert len(dents)==len(bumps)==8 and dents<=base and not (bumps&base)
Q = (base-dents)|bumps
print('Dents:',sorted(dents))
print('Bumps:',sorted(bumps))
assert len(Q)==56
assert max(Counter(tuple(z//2 for z in x) for x in dents).values())==2


# Topology. A connected oriented cubical surface with vertex links single
# cycles, two faces per edge and Euler characteristic 2 is a 2-sphere.
def connected(graph):
    seen={next(iter(graph))}
    while True:
        more=seen|set().union(*(graph[x] for x in seen))
        if more==seen:
            return seen==set(graph)
        seen=more
assert connected({x:{add(x,n) for n in normals}&Q for x in Q})
graph=defaultdict(set)
links=defaultdict(lambda:defaultdict(list))
faces=0
for x in Q:
    for n in normals:
        if add(x,n) in Q:
            continue
        faces+=1
        p=add(x,tuple(int(a>0) for a in n))
        a,b=[u for u in normals[1::2] if sum(i*j for i,j in zip(u,n))==0]
        quad=[p,add(p,a),add(add(p,a),b),add(p,b)]
        for i,v in enumerate(quad):
            h,k=quad[i-1],quad[(i+1)%4]
            graph[v].update((h,k))
            links[v][h].append(k)
            links[v][k].append(h)
assert connected(graph)
assert all(connected(t) and all(len(set(ns))==len(ns)==2 for ns in t.values())
           for t in links.values())
edges=sum(map(len,graph.values()))//2
assert (len(graph),edges,faces)==(136,268,134)
assert len(graph)-edges+faces==2
print('Connected sphere boundary, V/E/F:',len(graph),edges,faces)

# Every vertex with seven incident cubes forces the missing cube exactly.
incidence=Counter(add(x,s) for x in Q for s in product((0,1),repeat=3))
voids={add(v,d) for v,n in incidence.items() if n==7
       for d in product((-1,0),repeat=3) if add(v,d) not in Q}
assert len(voids)==7 and sum(n==7 for n in incidence.values())==9
print('Forced cube locations:',sorted(voids))
print('Vertices with seven cubes:',sum(n==7 for n in incidence.values()))
print('Distinct forced cells:',len(voids))

def dbl(x):
    return tuple(2*z-3 for z in x)
shape={dbl(x) for x in Q}
E={dbl(x) for x in voids}
assert all(min(a)==-5 and max(a)==5 for a in zip(*shape))
assert [r for r in frames if {act(r,x) for x in shape}==shape]==[(1,2,3)]

# For each frame, precompute all and only shifts giving overlapping cells.
forbidden={}
slots={x:set() for x in E}
for f in frames:
    R={act(f,x) for x in shape}
    forbidden[f]={((a-x)//2,(b-y)//2,(c-z)//2) for a,b,c in shape for x,y,z in R}
    for a,b,c in E:
        for x,y,z in R:
            d=((a-x)//2,(b-y)//2,(c-z)//2)
            if d not in forbidden[f]:
                slots[a,b,c].add((f,d))
direct=set.union(*slots.values())
bounds=direct|{inv(q) for q in direct}
assert len(direct)==645 and len(bounds)==1033
print('Directed filling poses and inverse closure:',len(direct),len(bounds))
print('Slot counts:',sorted(map(len,slots.values())))

@cache
def filled(p):
    return frozenset(moved(p,x) for x in shape)

# Fast lookup of coincident cells, relative rotation and translation.
# No world-space chair can have two poses. The stabilizer test above is used.
rot_product={(r,t):act(inv((r,(0,0,0)))[0],t) for r in frames for t in frames}
inv_rot={r:inv((r,(0,0,0)))[0] for r in frames}

def compatible(a,b,allowed):
    r,x=a
    t,y=b
    i,j,k=inv_rot[r]
    u,v,w=y[0]-x[0],y[1]-x[1],y[2]-x[2]
    d=(0,u,v,w,-w,-v,-u)
    c=(d[i],d[j],d[k])
    f=rot_product[r,t]
    return c not in forbidden[f] and ((f,c) not in bounds or (f,c) in allowed)

def slot_choices(seed,allowed):
    occupied=set().union(*(filled(q) for q in seed))
    choices={}
    for a in seed:
        for e in E:
            x=moved(a,e)
            if x in occupied:
                continue
            opts={compose(a,q) for q in slots[e]&allowed}
            if x in choices:
                opts &= choices[x]
            for t in seed:
                if t!=a:
                    opts={b for b in opts if compatible(t,b,allowed)}
            if not opts:
                return None
            choices[x]=opts
    return choices

def consistent(seed,allowed):
    # Arc consistency only. For every still-needed void an option must
    # have a compatible option for each other void (possibly itself).
    ch=slot_choices(seed,allowed)
    if ch is None:
        return False
    changed=True
    while changed:
        changed=False
        for x in sorted(ch,key=lambda k:len(ch[k])):
            for y in sorted(ch,key=lambda k:len(ch[k])):
                if x==y:
                    continue
                dead={a for a in ch[x] if a not in ch[y] and
                      not any(compatible(a,b,allowed) for b in ch[y])}
                if dead:
                    changed=True
                    ch[x]-=dead
                    if not ch[x]:
                        return False
    return True

# Each elimination is necessary even if the root pair is embedded in a
# much larger tiling. Relative poses outside bounds are only tested for
# disjointness, never discarded solely for lying outside bounds.
good=bounds
for target in (237,76,33,33):
    kept=set()
    for q in sorted(good):
        if q<=inv(q) and consistent((origin,q),good):
            kept.update((q,inv(q)))
    good=kept
    print('After pair-support test:',len(good),flush=True)
    assert len(good)==target

def fill(seed,allowed):
    # Exact search after the necessary tests, including all pair constraints.
    choices=slot_choices(seed,allowed)
    if choices is None:
        return
    def dfs(ch,selected):
        if not ch:
            yield selected
            return
        x=min(ch,key=lambda x:len(ch[x]))
        for a in ch[x]:
            rem={}
            for y in sorted(ch.keys()-filled(a),key=lambda y:len(ch[y])):
                rem[y]={b for b in ch[y] if compatible(a,b,allowed)}
                if not rem[y]:
                    break
            else:
                yield from dfs(rem,selected+(a,))
    yield from dfs(choices,())

def viable(seed,allowed):
    return next(fill(seed,allowed),None) is not None

covers=list(fill((origin,),good))
survive=[s for s in covers if viable((origin,)+s,good)]
print('Surviving pairs:',len(good))
print('Root covers:',len(covers),Counter(map(len,covers)))
print('Surviving root covers:',len(survive),Counter(map(len,survive)))



# Compare with the substitution, now in macro units.
def macro(q):
    r,c=q
    assert all(k%2==0 for k in c)
    return r,tuple(k//2 for k in c)
@cache
def vox(q):
    return frozenset(moved(q,x) for x in V)
@cache
def label(q):
    return {moved(q,add(v,n)):(m,act(q[0],a)) for (v,n),m,a in zip(panels,colors,arrows)}
def touching(p,q):
    return p!=q and bool(label(p).keys()&label(q).keys())
F=set().union(*(set(s) for s in survive))
print('directed',len(F),'inverse',len(F|{inv(q) for q in F}))
assert len(covers)==225 and len(survive)==21
assert all(len(s)==7 for s in covers)
H=F|{inv(q) for q in F}
assert len(F)==30 and len(H)==32 and H<=good
assert all(proper(r) and all(k%2==0 for k in c) for r,c in H)

# Every tile has one of 21 possible seven-neighbor stars, in its own frame.
stars=[(origin,)+s for s in survive]

def add_star(seed,center):
    # For each possible star around a specific already-placed chair, test
    # the union with the current patch. Existing placements may coincide.
    p,=[a for a in seed if a[1]==center]
    for s in stars:
        more=tuple(compose(p,q) for q in s)
        if all(a==b or compatible(a,b,H) for a in seed for b in more):
            yield more

def complete(s):
    a={q[1] for q in s}
    if (0,0,-4) in a:
        return 'A',s[1:]
    if (0,0,4) in a:
        end=((-1,-2,3),(0,0,-4))
        count=0
        for t in add_star(s,(-4,0,0)):
            assert (-4,0,-4) in {q[1] for q in t}
            for v in add_star(tuple(set(s+t)),(-4,0,-4)):
                assert end in v
                count+=1
        assert count
        return 'B',s[1:]+(end,)
    end=((-1,-2,3),(2,2,-2))
    t=list(add_star(s,(-2,2,-2)))
    assert t and all(end in v for v in t)
    return 'Z',s[1:]+(end,)

completed=list(map(complete,stars))
hist=Counter(k for k,c in completed)
print('Completed star counts:',dict(sorted(hist.items())))
assert hist=={'A':13,'B':7,'Z':1}
for k,s in completed:
    assert set(s)<=H
    c=[macro(q) for q in s]
    assert all(not (vox(a)&vox(b)) for a,b in combinations([origin]+c,2))
    assert ring<=set().union(*(vox(a) for a in c))
    assert all(touching(origin,q) for q in c)
print('Every completed star fills the entire 22-cell macro ring.')

K=list(zip([(1,2,3),(2,1,-3),(1,-3,2),(3,-1,-2),(-3,2,1),
            (-2,3,-1),(-1,-2,3),(1,2,3)],sorted(V)+[(0,0,0)]))
assert all(proper(r) for r,c in K)
assert len(set().union(*(vox(a) for a in K)))==56
assert set().union(*(vox(a) for a in K))=={
    add(mul(2,v),d) for v in V for d in product((-1,1),repeat=3)}
def children(q):
    return [compose((q[0],mul(2,q[1])),k) for k in K]
def contacts(P,T):
    return {rel(p,q) for p in P for q in T if touching(p,q)}
S=contacts(K,K)
def expand(Y):
    return S|set().union(*(contacts(K,children(q)) for q in Y))
C=expand(S)
assert len(S)==21 and len(C)==30 and expand(C)==C
exceptions={((-1,3,2),(-2,0,0)),((3,-2,1),(0,-2,0))}
L=C|exceptions
assert {macro(q) for q in H}==L and expand(L)==L
for q in L:
    assert not vox(origin)&vox(q)
    a,b=label(origin),label(q)
    for x in a.keys()&b.keys():
        m,u=a[x]
        n,v=b[x]
        assert (m=='G')==(n=='G')
        if m=='G':
            assert u==v
        if q in C:
            assert m+n in ('BW','WB','GG') and u==v
print('Exactly 30 ordinary and 2 exceptional contacts. All marked arrows agree.')
print('PASS')
