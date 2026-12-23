"""Independent exact cover audit of the forced component of the 56-cube tile.

Python 3.10+, standard library. Coordinates are lower corners relative to the
bounding-box midpoint. We directly test simultaneous completion after a support
prefilter and keep directed contacts throughout. This file has no external input or imports
from the original verifier.
"""
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

one = (1, 1, 1)
zero = (0, 0, 0)
octants = list(product((0, 1), repeat=3))
chair = set(octants[:-1])

def plus(a, b):
    return (a[0]+b[0], a[1]+b[1], a[2]+b[2])

def minus(a, b):
    return (a[0]-b[0], a[1]-b[1], a[2]-b[2])

def double(x):
    return plus(x, x)

def shift(cells, offset):
    return {plus(p, offset) for p in cells}

remove = {(0,1,0),(0,3,1),(0,3,2),(1,0,3),(2,0,3),(3,1,0),(3,2,0),(3,2,1)}
insert = {(-1,2,3),(0,1,4),(1,0,-1),(1,4,0),(2,3,-1),(2,3,2),(3,-1,2),(4,0,1)}
original = {plus(double(a), b) for a in chair for b in octants}
tile = shift((original - remove) | insert, (-2,-2,-2))
bare = shift(chair, (-1,-1,-1))
normals = [q for q in product(range(-1,2), repeat=3) if sum(map(abs,q)) == 1]
def adjacent(S):
    return {plus(x,u) for x in S for u in normals} - S

ring = adjacent(bare)
vacant = {x for x in adjacent(tile) if any(
    all(plus(x, minus(t, s)) in tile for t in octants if t != s)
    for s in octants)}
assert len(vacant)==7 and len(tile)==56 and len(ring)==22
assert all(len(tile & shift(octants, double(x))) >= 6 for x in bare)

# Frames use rows represented as signed axis numbers. Reflecting a lower
# corner coordinate x through zero produces the lower corner -1-x.
unit = (1,2,3)
identity = (unit, zero)
G = [tuple(a*b for a,b in zip(s,p)) for s in product((-1,1),repeat=3)
     for p in permutations(unit)]
def linear(r, x):
    a,b,c = x
    v = (0,a,b,c,-c,-b,-a)
    return (v[r[0]], v[r[1]], v[r[2]])

def oriented(r, S):
    delta = tuple(-int(i<0) for i in r)
    return {plus(linear(r,p),delta) for p in S}

tiles = {r:oriented(r,tile) for r in G}
gaps = {r:oriented(r,vacant) for r in G}
skeleton = {r:oriented(r,bare) for r in G}
assert len({frozenset(t) for t in tiles.values()}) == 48
inverse = {r:next(s for s in G if linear(r,s)==unit) for r in G}
def world(a, g):
    R, c = a
    r, d = g
    return linear(R,r), plus(c,linear(R,d))

def local(a, b):
    R,c = a
    S,d = b
    T = inverse[R]
    return linear(T,S), linear(T,minus(d,c))

def proper(r):
    return r[0]*r[1]*r[2] * (-1)**sum(abs(i)>abs(j) for i,j in combinations(r,2)) > 0

@lru_cache(maxsize=20000)
def cubes(a):
    return shift(tiles[a[0]], a[1])

@lru_cache(maxsize=20000)
def voids(a):
    return shift(gaps[a[0]], a[1])

def macro(a):
    r,c = a
    assert proper(r) and all(x%2 == 0 for x in c)
    return r,tuple(x//2 for x in c)

def foot(a):
    r,c = macro(a)
    return shift(skeleton[r],c)

initial = {(r,minus(x,u)) for x in vacant for r in G for u in tiles[r]
           if shift(tiles[r],minus(x,u)).isdisjoint(tile)}
assert len(initial)==645

def coexist(a,b):
    # A direct contact is constrained if either pose fills a forced void.
    return (a == b or
      (cubes(a).isdisjoint(cubes(b)) and
       (voids(a).isdisjoint(cubes(b)) or local(a,b) in live) and
       (voids(b).isdisjoint(cubes(a)) or local(b,a) in live)))

def completions(seed):
    # Find all ways to fill compulsory cells of the given poses only.
    # New poses do not recursively generate more demands in this call.
    needs = set().union(*(voids(p) for p in seed)) - set().union(*(cubes(p) for p in seed))
    options = {}
    for a in seed:
        for d, candidates in ordered:
            x = next(iter(shift(oriented(a[0],[d]),a[1])))
            if x not in needs:
                continue
            ok = [world(a,p) for p in candidates]
            ok = {q for q in ok if all(t==a or coexist(t,q) for t in seed)}
            if x in options:
                ok &= options[x]
            if not ok:
                return
            options[x] = ok
    assert needs == options.keys()

    # Necessary support test before full completion.
    if len(live)>100:
        changed = True
        while changed:
            changed = False
            for x in sorted(options,key=lambda k:len(options[k])):
                for y in sorted(options,key=lambda k:len(options[k])):
                    if x==y:
                        continue
                    ok = {q for q in options[x] if any(coexist(q,t) for t in options[y])}
                    if not ok:
                        return
                    if len(ok)<len(options[x]):
                        changed=True
                        options[x]=ok
    def extend(domains, patch):
        if not domains:
            yield patch
            return
        x = min(domains,key=lambda y: len(domains[y]))
        for q in domains[x]:
            choices = {}
            for y in domains:
                if y in cubes(q):
                    continue
                choices[y] = [b for b in domains[y] if coexist(q,b)]
                if not choices[y]:
                    break
            else:
                yield from extend(choices, patch | {q})

    yield from extend(options, frozenset(seed))

def narrow(live):
    return sorted([(x,[a for a in live if x in cubes(a)]) for x in vacant], key=lambda t:len(t[1]))

live = initial
while True:
    ordered = narrow(live)
    accepted = set()
    print('Starting with',len(live),'directed options.', flush=True)
    for g in sorted(live):
        if next(completions((identity,g)), None) is not None:
            accepted.add(g)
    if accepted == live:
        break
    live = accepted

stars = list(completions((identity,)))
valid = [s for s in stars if next(completions(s), None) is not None]
print('Root stars, retained:',len(stars),len(valid))
assert len(stars)==225 and len(valid)==21
live = set().union(*valid) - {identity}
assert len(live)==30
assert all(len(s)==8 for s in valid)
assert all(proper(r) and all(x%2 == 0 for x in d) for r,d in live)
print('Surviving forward poses:', len(live))

# Grow each patch using only consequences common to every consistent
# next-star choice at a specified pose. Relaxation is one-sided: if a
# patch occurs, some surviving extension represents its actual neighbors.
def grow(seed):
    must = set(seed)
    for g in seed:
        choices = []
        for s in valid:
            t = {world(g,h) for h in s}
            if all(coexist(a,b) for a in t for b in seed):
                choices.append(t)
        assert choices
        must.update(set.intersection(*choices))
    return must

timings = Counter()
contacts = set()
for s in valid:
    n = 0
    while not ring <= set().union(*(foot(b) for b in s)):
        t = grow(s)
        assert len(t)>len(s)
        s=t
        n+=1
    timings[n]+=1
    assert all(foot(a).isdisjoint(foot(b)) for a,b in combinations(s,2))
    contacts.update(a for a in s if ring & foot(a))
assert timings=={0:13,1:1,2:7} and len(contacts)==32
print("Extra rounds to cover ring:",dict(timings))
print("Directed macro contacts:",len(contacts))

# A literal check of the recovered markings and the two-way movement of
# material across each macro panel. A marked panel is identified by the
# (lower corner of the interior voxel, outward normal) pair.
mark = {3,6,8,10,14,18,23,24}
panel = [(x,n) for x in sorted(bare)
         for n in sorted(normals,key=lambda n: (next(i for i in range(3) if n[i]),sum(n)))
         if plus(x,n) not in bare]
assert len(panel)==24
def marked(a):
    r,c=macro(a)
    return {(plus(next(iter(oriented(r,[x]))),c),linear(r,n))
            for j,(x,n) in enumerate(panel,1) if j in mark}
def subcells(x):
    return shift(octants, double(x))

for a in contacts:
    marks = marked(a)
    count = 0
    for i,(x,n) in enumerate(panel,1):
        y = plus(x,n)
        if y not in foot(a):
            continue
        on = i in mark
        assert on == ((y,minus(zero,n)) in marks)
        count += int(on)
    # Check total volume transferred each way across this pair of
    # tiles, allowing a covered cell to abut several panels.
    ua = set().union(*(subcells(x) for x in foot(a)))
    ub = set().union(*(subcells(x) for x in bare))
    assert not tile & cubes(a)
    assert len(ub & cubes(a)) == len(ua & tile) == count
    assert count > 0
print("Every recovered contact respects the binary rule. PASS")
