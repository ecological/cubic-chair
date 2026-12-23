"""Fixed-frame equality, persistent contacts, junction words and Flicker's rules.

All poses use signed row triples and ordinary center coordinates. The arrow
vectors in chair.py are Flicker's arrows, not the full rule's tangent offsets.
"""
from collections import Counter
from itertools import combinations, permutations, product

import chair as c
import verify as v

if not __debug__:
    raise RuntimeError("Run without -O")
assert c.P == v.panels and set(c.K) == set(v.kids)
assert c.M == {i for i, panel in enumerate(c.P, 1) if v.PANEL[panel][0] == 2}

# Each internal shared square identifies two panel labels.
edges = [e for g, h in combinations(c.K, 2) for e in c.pair(g, h)]
assert len(edges) == 48
components = [{i} for i in range(25)]
for i, j in edges:
    block = components[i] | components[j]
    for k in block:
        components[k] = block
assert set(map(frozenset, components[1:])) == {c.M, frozenset(range(1, 25)) - c.M}
print("Fixed frames: 48 internal squares, components M and its complement.")

# Verify the unmarked subdivision independently of the frame fixing the hole.
footprints = {v.box(g) for g in v.kids}
for R in permutations(v.I):
    assert {v.box(g) for g in v.inflate((R, v.Z))} == footprints

# Only the two children at d = (-1,-1,-1) transmit an exceptional contact.
ax = ((-1, 3, 2), (-2, 0, 0))
ay = ((3, -2, 1), (0, -2, 0))
exceptional = {ax, ay}
sibling = {v.relative(g, h) for g, h in permutations(v.kids, 2) if c.pair(g, h)}


def seams(p):
    for g, h in product(v.kids, v.inflate(p)):
        if c.pair(g, h):
            yield g, h, v.relative(g, h)


C = sibling | {q for p in sibling for _, _, q in seams(p)}
L = C | exceptional
assert (len(sibling), len(C), len(L)) == (21, 30, 32)
assert all(v.pose_inv(p) == p for p in exceptional)
zero = (v.I, (-1, -1, -1))
for p in L:
    row = list(seams(p))
    assert all(q in L for _, _, q in row)
    extra = [(g, h, q) for g, h, q in row if q in exceptional]
    if p in exceptional:
        R, t = p
        assert v.sub(t, v.act(R, c.N)) == zero[1]
        assert extra == [(zero, v.compose((R, v.mul(2, t)), zero), p)]
    else:
        assert not extra
print("Each exceptional contact reproduces only itself, between the two --- children.")

# Digits 0,1,2 sort the unsigned row indices lexicographically in each octant.
octants = sorted(v.signs)
frames = [sorted((R for R in v.G if v.act(R, c.N) == d),
                 key=lambda R: tuple(map(abs, R))) for d in octants]
assert list(map(len, frames)) == [3] * 8
interfaces = [(i, j) for i, j in combinations(range(8), 2)
              if sum(a != b for a, b in zip(octants[i], octants[j])) == 1]
assert len(interfaces) == 12
words = {}
for digits in product(range(3), repeat=8):
    patch = [(F[z], d) for F, z, d in zip(frames, digits, octants)]
    if not all(c.agrees(patch[i], patch[j]) for i, j in interfaces):
        continue
    assert all(g in v.inflate(g) for g in patch)
    pairs = {(i, j): v.relative(patch[i], patch[j]) for i, j in interfaces}
    assert set(pairs.values()) <= L
    bad = {ij: p for ij, p in pairs.items() if p in exceptional}
    axis = '-'
    if bad:
        assert Counter(bad.values()) == {ax: 2, ay: 2}
        assert {i for ij in bad for i in ij} == set(range(8))
        axes = {k for i, j in bad for k in range(3) if octants[i][k] != octants[j][k]}
        assert len(axes) == 1
        axis = 'xyz'[axes.pop()]
    words[''.join(map(str, digits))] = (axis, frozenset(patch))

expected = {'-': '01101001 10010110 22222222', 'x': '01100110 10011001',
            'y': '10220122 22012210', 'z': '02121202 21202021'}
assert {w: a for w, (a, patch) in words.items()} == {
    w: a for a, line in expected.items() for w in line.split()}


def transform(Q, patch):
    def proper(R):
        return R if v.det(R) == 1 else v.act(R, c.J)
    return frozenset((proper(v.act(Q, R)), v.act(Q, d)) for R, d in patch)


for axis, patch in words.values():
    orbit = {transform(Q, patch) for Q in v.G}
    assert orbit == {P for a, P in words.values() if (a == '-') == (axis == '-')}
    stabilizer = {Q for Q in v.ALL if transform(Q, patch) == patch}
    assert (len(stabilizer), len(stabilizer & set(v.G))) == (
        (16, 8) if axis == '-' else (8, 4))
print("Outward junctions by exceptional plane:", expected)
print("Proper rotation orbits of sizes 3 and 6. Full stabilizer orders 16 and 8.")

# Reflection J interchanges black and white, and transports every arrow.
for i, (w, n) in enumerate(c.P):
    j = c.P.index((v.act(c.J, w), v.act(c.J, n)))
    assert c.colors[j] == dict(B='W', W='B', G='G')[c.colors[i]]
    assert c.arrows[j] == v.act(c.J, c.arrows[i])


def colors(p):
    return sorted(c.colors[i-1] + c.colors[j-1] for i, j in c.pair(c.base, p))


def arrows(p):
    R, _ = p
    return all(c.arrows[i-1] == v.act(R, c.arrows[j-1]) for i, j in c.pair(c.base, p))


assert colors(ax) == ['BB', 'BW', 'GG', 'WB']
assert colors(ay) == ['BW', 'GG', 'WB', 'WW']
assert all('BW' in colors(p) or 'WB' in colors(p) for p in C)
X3 = {p for p in c.contacts(c.G) if set(colors(p)) <= {'BW', 'WB', 'GG'}}
Xa = {p for p in X3 if arrows(p)}
assert len(X3) == 611 and len(Xa) == 44 and C <= Xa
print("Flicker: 611 color contacts, 44 with arrows. Both exceptions fail the color rule.")

# Untagged panels are wildcards only for the extra tag test.
tags = {8: 1, 14: 2, 10: 3, 18: 3, 23: 3}
clashes = Counter()
for p in Xa:
    conflicts = [tuple(sorted((i, j))) for i, j in c.pair(c.base, p)
                 if i in tags and j in tags and tags[i] != tags[j]]
    assert len(conflicts) == int(p not in C)
    clashes.update(conflicts)
assert clashes == {pair: 2 for pair in [(8, 10), (8, 14), (8, 18), (8, 23),
                                        (10, 14), (14, 18), (14, 23)]}
print("Five tagged panels remove exactly the fourteen contacts outside C.")
assert all(v.det(R) == 1 for R,t in Xa)
for i, (w,n) in enumerate(c.P, 1):
    j = 1 + c.P.index((v.act(c.J,w), v.act(c.J,n)))
    assert tags.get(j) == {1:2, 2:1, 3:3, None:None}[tags.get(i)]
assert {p for p in c.contacts(c.G) if all(q in C for _, _, q in seams(p))} == Xa
print("All 44 parent contacts allow only ordinary seam contacts.")


# Kamenetsky, arXiv:2610.00916v1, Appendix A. Each row gives t,
# the H-marked rotations, and the unmarked rotations, in his coordinates.
# Grouped by translation; +/-1,2,3 are signed coordinate indices.
kam_table = [
    ((-2, 2, 2), '+2-3-1', '+1-2-3 +3-1-2'),
    ((-1, -1, -1), '+1+2+3', ''),
    ((-1, -1, 3), '+1+3-2', ''),
    ((-1, 3, -1), '+3-2+1', ''),
    ((-1, 3, 3), '+2-3-1', ''),
    ((0, 0, 0), '-3+2+1 +3-2+1 +3+2-1', ''),
    ((0, 0, 4), '+1+3-2 +2+1-3', '+3+2-1'),
    ((0, 4, 0), '+3-2+1 +1-3+2 +2-1+3', ''),
    ((1, 1, 1), '+1+2+3', ''),
    ((1, 3, 1), '+1-3+2 +2-1+3 +3-2+1', ''),
    ((2, -2, 2), '-1+2-3', '-2+3-1 -3+1-2'),
    ((2, 2, -2), '-3-1+2', '-1-2+3 -2-3+1'),
    ((2, 2, 2), '-2+3-1 -3+1-2 -1+2-3', '+2-3-1 -3-1+2 +3-1-2 -1-2+3 +1-2-3 -2-3+1'),
    ((3, -1, -1), '-2+1+3', ''),
    ((3, -1, 3), '-1+2-3', ''),
    ((3, 1, 3), '-1+2-3 -2+3-1 -3+1-2', ''),
    ((3, 3, -1), '-3-1+2', ''),
    ((4, 0, 0), '-1+3+2 -2+1+3', '-3+2+1'),
]
U = (3, 1, 2)
Ui = v.inv(U)
kam_H, kam_unused = set(), set()
for t, occurring, unused in kam_table:
    for target, entries in [(kam_H, occurring), (kam_unused, unused)]:
        for word in entries.split():
            R = tuple(int(word[i:i+2]) for i in (0, 2, 4))
            center = v.add(t, v.sub(v.act(R, c.N), c.N))
            target.add((v.act(U, v.act(R, Ui)), v.act(U, center)))
assert len(kam_H) == 30 and len(kam_unused) == 14
assert kam_H == C and kam_unused == Xa - C
print("Kamenetsky Appendix A: exact agreement of all 30 occurring and 14 unused poses.")
