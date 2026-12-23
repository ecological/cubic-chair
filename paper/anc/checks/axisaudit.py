"""Uniform finite checks for the network construction.

Run with Python 3.10+ and assertions enabled. No inputs or external packages.
This script uses the displayed tables directly and stores a signed permutation
by the IMAGES OF BASIS VECTORS, not the rows used for chair substitution.
All tests are independent of q. The arguments for arbitrary q, real motions,
and infinite hierarchies are separate.
"""
from itertools import combinations, permutations, product
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O")

J = range(3)
B = list(product(range(6), repeat=3))
W = {w for w in product((-1, 0, 1), repeat=3) if any(w)}
E = [(1,0,0), (0,1,0), (0,0,1)]
I = (1,2,3)
frames = []
rotations = []
for pi in permutations(J):
    parity = (-1)**sum(pi[i]>pi[j] for i,j in combinations(J,2))
    for x,y,z in product((-1,1),repeat=3):
        frame = tuple((a+1)*s for a,s in zip(pi,(x,y,z)))
        frames.append(frame)
        if x*y*z == parity:
            rotations.append(frame)

def act(R,x):
    y = [0]*3
    for a,v in zip(R,x):
        y[abs(a)-1] = v if a>0 else -v
    return tuple(y)

def sgn(b):
    return tuple(1 if x>=3 else -1 for x in b)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def lin(a,x,b,y):
    return tuple(a*u+b*v for u,v in zip(x,y))

def neg(x):
    return tuple(-i for i in x)

def label(x):
    return min(x,neg(x))

def build():
    blocks = {}
    # Coordinates, mode and optional exceptional coefficient.
    for code,mode,w in (
        ('000','O',None), ('001',0,(0,0,1)), ('002',0,(0,0,1)),
        ('011',2,(0,1,1)), ('012',2,None), ('013',1,(0,1,-1)),
        ('022','F',None), ('111','O',None), ('112',2,None),
        ('122',1,None), ('222','O',None)):
        b = tuple(map(int,code))
        x = tuple(2*j-5 for j in b)
        for R in rotations:
            a = tuple((j+5)//2 for j in act(R,x))
            i = abs(R[mode])-1 if type(mode) is int else mode
            value = i, act(R,w or sgn(b))
            assert blocks.setdefault(a,value) == value
    assert set(blocks) == set(B)
    for b,(k,w) in blocks.items():
        for R in rotations:
            x = tuple(2*j-5 for j in b)
            a = tuple((j+5)//2 for j in act(R,x))
            i = abs(R[k])-1 if type(k) is int else k
            assert blocks[a] == (i,act(R,w))
            assert sgn(a) == act(R,sgn(b))
    return blocks

def sheets(blocks):
    nodes = {b for b,(i,w) in blocks.items() if type(i) is int}
    assert len(nodes) == 168
    edges = {b:set() for b in nodes}
    supports = Counter()
    bridges = Counter()
    for b,(i,w) in blocks.items():
        for j in J:
            for s in (-1,1):
                d = lin(1,b,s,E[j])
                a = tuple(x%6 for x in d)
                k,v = blocks[a]
                if a not in nodes or k == j:
                    continue
                if d != a:
                    if b in nodes and j != i and k != i:
                        bridges[j,s] += 1
                elif b not in nodes:
                    supports[b] += 1
                elif i != j and (i != k or (w == v and sgn(a)[i] == sgn(b)[i])):
                    edges[b].add(a)
    reached = {min(nodes)}
    while True:
        larger = reached.union(*(edges[b] for b in reached))
        if larger == reached:
            break
        reached = larger
    assert reached == nodes
    assert all(supports[b] >= 2 for b in set(B)-nodes)
    assert len(bridges)==6 and set(bridges.values()) == {12}
    for b in product((2,3),repeat=3):
        assert blocks[b] == ('O',sgn(b))
    for j in J:
        for s in (-1,1):
            for x,y in product((2,3),repeat=2):
                a = [x,y]
                a.insert(j,0 if s<0 else 5)
                b = tuple(a)
                assert blocks[b] == ('F',sgn(b)) and sgn(b)[j] == s
    print("216 blocks, 168 connected sheets, 12 crossings per side.")
    print("Transverse sheet contacts per O or F block:",dict(sorted(Counter(supports.values()).items())))
    print("Central hub and all six pads verified.")

def projections(blocks):
    forms = {label(w) for i,w in blocks.values()}
    assert forms == {label(w) for w in W}
    assert {abs(dot(w,(1,2,4))) for w in forms} == set(range(1,8))
    for u,v in combinations(forms,2):
        minors = {abs(u[i]*v[j]-u[j]*v[i]) for i,j in combinations(J,2)}
        assert minors & {1,2}
    L = {b:label(w) for b,(i,w) in blocks.items()}
    assert {b for b in B if L[b] == label(E[0])} == set(product(range(1,5),(0,5),(0,5)))
    assert L[0,1,2] == label((-1,-1,-1))
    assert L[5,4,3] == label((0,-1,-1))
    for s in (-1,1):
        # Shift is given in units of q, and reflection acts about zero.
        good = []
        for T in B:
            if all(L[b] == L[tuple((t+x if s==1 else t-1-x)%6 for t,x in zip(T,b))]
                   for b in B):
                good.append(T)
        assert good == ([(0,0,0)] if s==1 else [])
    kinds = Counter()
    for R in rotations:
        if R == I:
            continue
        fixed = [w for w in forms if act(R,w)==w]
        assert len(fixed) == 1
        kinds[sum(map(abs,fixed[0]))] += 1
    assert kinds == {1:9,2:6,3:8}
    print("13 directions and 78 unit-minor tests for odd q verified.")
    print("Label shifts and inversion verified. Rotation axes: 9 face, 6 edge, 8 body.")

def ports():
    # Six columns represent -x,+x,-y,+y,-z,+z.
    raw = {
        "---":"10+- . 1-0+ . 2+-0 .",
        "--+":"10-- . 1+0+ . . 2-+0",
        "-+-":"10++ . . 2+0- 1--0 .",
        "-++":"20-+ 10-+ . 1-0- . 1++0",
        "+--":". 20-+ 1-0- . 1++0 .",
        "+-+":". 10++ 2+0- 1+0- . 1--0",
        "++-":". 10-- . 1+0+ 2-+0 2-+0"}
    def parse(s):
        return tuple({'+':1,'-':-1,'0':0}[c] for c in s)
    V = set(product((-1,1),repeat=3))-{(1,1,1)}
    N = [u for e in E for u in (neg(e),e)]
    P = {}
    for signs,row in raw.items():
        v = parse(signs)
        assert len(row.split()) == 6
        for n,word in zip(N,row.split()):
            assert (word == '.') == (lin(1,v,2,n) in V)
            if word == '.':
                continue
            h,b = int(word[0]),parse(word[1:])
            assert h in (1,2) and all(abs(x)+abs(y)==1 for x,y in zip(n,b))
            P[v,n] = h,b
    assert len(P)==24 and sum(h for h,b in P.values())==32
    assert len({lin(1,v,1,n) for v,n in P}) == len(P)
    for n in N:
        assert any(a==n and dot(v,n)==1 and h==2 for (v,a),(h,b) in P.items())
    exact = [R for R in frames if all(P.get((act(R,v),act(R,n))) == (h,act(R,b))
                                     for (v,n),(h,b) in P.items())]
    depths = [R for R in frames if all(P.get((act(R,v),act(R,n)),(0,None))[0] == h
                                      for (v,n),(h,b) in P.items())]
    assert exact == [I] and set(depths) == {I,(2,1,3)}
    print("24 distinct ports, 32 exchanges, tight bounding box and frame stabilizers verified.")
    return P

def sockets():
    # Cubie lower corners in the unrotated pad, with outward normal +z.
    # All altered neighborhoods lie well inside the pad for every q >= 11.
    n = E[2]
    N = [u for e in E for u in (neg(e),e)]
    for h in (1,2):
        for i,j in product((-1,0),repeat=2):
            cuts = {(i,j,-k) for k in range(1,h+1)}
            adds = {(-1-i,-1-j,k-1) for k in range(1,h+1)}
            def filled(c):
                return (c[2]<0 and c not in cuts) or c in adds
            base,tip = (i,j,-h),(-1-i,-1-j,h-1)
            assert {a for a in N if not filled(lin(1,base,1,a))} == {n}
            assert {a for a in N if filled(lin(1,tip,1,a))} == {neg(n)}
            for d in product((-1,0,1),(-1,0,1),(-1,0)):
                assert not any(d) or filled(lin(1,base,1,d))
            for z in cuts|adds:
                for r in N+[(0,0,0)]:
                    c = lin(1,z,1,r)
                    if filled(c):
                        nbr = [lin(1,c,1,a) for a in N]
                        assert all(max(map(abs,v)) <= 4 for v in nbr)
                        degree = sum(map(filled,nbr))
                        assert degree == 1 if c==tip else degree >= 2
    print("All eight local socket types have the required backing and degree pattern.")


# Logical coordinates in this part are DOUBLED. A pose (R,c) has center c
# in these doubled coordinates. Each column of R encodes the image of e_j.
O = (0,0,0)
V = set(product((-1,1),repeat=3))-{(1,1,1)}
root = I,O

def multiplication(R,S):
    return tuple((1 if a>0 else -1)*R[abs(a)-1] for a in S)

def reverse(A):
    R,c = A
    S, = (T for T in frames if multiplication(T,R)==I)
    return S,neg(act(S,c))

def product_pose(A,B):
    R,c = A
    S,d = B
    return multiplication(R,S), lin(1,c,1,act(R,d))

def placement(P,A):
    R,c = A
    body = {lin(1,c,1,act(R,v)) for v in V}
    hole = lin(1,c,1,act(R,(1,1,1)))
    sides = {}
    for (v,n),(h,b) in P.items():
        a = lin(1,c,1,act(R,v))
        m = lin(1,a,1,act(R,n))
        sides[m] = (act(R,n),h,act(R,b))
    assert len(sides) == 24
    return body,hole,sides

def fits(X,Y,full):
    # Contact iff equal panel centers: exactly one coordinate of m is even,
    # determining the panel axis. Equal normals would imply a shared cubie.
    x,_,a = X
    y,_,b = Y
    if x & y:
        return False
    for m in a.keys() & b.keys():
        n,h,v = a[m]
        r,k,u = b[m]
        assert n == neg(r)
        if h!=k or (full and v!=neg(u)):
            return False
    return True

def census(P,full):
    C = placement(P,root)
    outside = {lin(1,m,1,n) for m,(n,h,b) in C[2].items()}
    assert len(outside) == 22
    candidates = {}
    raw = 0
    for R in (frames if full else rotations):
        voxels = {act(R,x) for x in V}
        offsets = {lin(1,u,-1,v) for u in outside for v in voxels}
        for c in offsets:
            Y = placement(P,(R,c))
            if not C[0] & Y[0]:
                raw += 1
                if fits(C,Y,full):
                    candidates[R,c] = Y
    adjacent = {A:set() for A in candidates}
    for A,B in combinations(candidates,2):
        if fits(candidates[A],candidates[B],full):
            adjacent[A].add(B)
            adjacent[B].add(A)
    owners = {x:{A for A,Y in candidates.items() if x in Y[0]} for x in outside}
    def visit(holes,viable):
        if not holes:
            yield ()
            return
        x = min(holes)
        for A in viable & owners[x]:
            for tail in visit(holes - candidates[A][0], viable & adjacent[A]):
                yield (A,)+tail
    shells = list(visit(outside,set(candidates)))
    visible = {A for S in shells for A in S}
    totals = raw, len(candidates), len(shells), len(visible)
    print("Full" if full else "Depth", "contact and shell counts:", totals)
    if full:
        assert totals == (2388,307,154,34)
        assert all(R in rotations for R,c in visible)
        return
    assert totals == (1194,572,197,53)
    diagonal = {lin(2,x,0,O) for x in product((-1,1),repeat=3)}
    axial = {lin(s,x,0,O) for s in (-4,4) for x in E}
    valid = {A for A in visible if reverse(A) in visible}
    stats = Counter()
    core_groups = []
    for S in shells:
        if not set(S) <= valid:
            continue
        offsets = {c for R,c in S}
        assert len(offsets)==len(S) and offsets <= diagonal | axial
        partners = {A for A in S if candidates[A][1] in C[0]}
        stats[len(offsets&axial),len(offsets&diagonal),len(partners)] += 1
        if offsets & axial:
            assert axial <= offsets
        else:
            assert offsets == diagonal
            core_groups.append(partners | {root})
    assert stats == {(6,1,0):128,(6,2,1):16,(0,8,7):1}
    print("Full contacts in shells preserve handedness. Depth shell classes:",dict(sorted(stats.items())))
    group, = core_groups
    return group

def substitution(P,group):
    # Convert the manuscript's signed ROW triples to column convention
    # by inverting the matrix. Check against the group derived from holes.
    rows = [(1,2,3),(2,1,-3),(1,-3,2),(3,-1,-2),(-3,2,1),(-2,3,-1),(-1,-2,3)]
    expected = {(reverse((R,O))[0],lin(2,v,0,O)) for R,v in zip(rows,sorted(V))}
    assert group == expected | {root}
    children = {A:placement(P,A) for A in group}
    cubies = set().union(*(X[0] for X in children.values()))
    assert len(cubies)==56
    assert cubies == {lin(2,v,1,u) for v in V for u in product((-1,1),repeat=3)}
    outward = {}
    for body,hole,faces in children.values():
        for m,(n,h,b) in faces.items():
            if lin(1,m,1,n) not in cubies:
                outward[m] = (n,h)
    assert len(outward)==96
    for (v,n),(h,b) in P.items():
        m = lin(2,v,2,n)
        small = [outward[lin(1,m,1,r)] for r in W
                 if not dot(r,n) and dot(r,r)==2]
        assert len(small)==4 and all(a==n for a,t in small)
        assert sum(t==2 for a,t in small) == h

    def cross_contacts(neighbor):
        R,c = neighbor
        next_group = {product_pose((R,lin(2,c,0,O)),Y) for Y in group}
        contacts = set()
        for Y in next_group:
            U = placement(P,Y)
            for X,T in children.items():
                if X == Y and neighbor==root:
                    continue
                assert fits(T,U,True)
                if T[2].keys() & U[2].keys():
                    contacts.add(product_pose(reverse(X),Y))
        return contacts

    contacts = cross_contacts(root)
    counts = [len(contacts)]
    for i in range(2):
        contacts = contacts.union(*(cross_contacts(A) for A in contacts))
        counts.append(len(contacts))
    assert counts==[21,30,30]
    print("56 child cells and 96 exposed subpanels verified. Inflation closure:",counts)

if __name__ == "__main__":
    blocks = build()
    sheets(blocks)
    projections(blocks)
    P = ports()
    sockets()
    census(P,True)
    G = census(P,False)
    substitution(P,G)
