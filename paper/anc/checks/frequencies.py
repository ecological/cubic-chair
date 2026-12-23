"""Recreate the binary shell transition table and check its exact counts.
Importing classification first checks both label systems and all junctions.
"""
from collections import Counter
import chair as c
from classification import ax, ay, L

# L is inverse closed, so the reversal test holds for every such shell.
assert {c.inv(g) for g in L} == L
shells = set(c.search(sorted(L), c.ring))
assert len(shells) == 81 and set().union(*shells) == L

def descend(shell):
    patch = {h for g in shell | {c.base} for h in c.children(g)}
    return tuple(frozenset(c.relative(k,h) for h in patch
                           if h != k and c.pair(k,h)) for k in c.K)

children = {s: descend(s) for s in shells}
generated = set().union(*children.values())
assert len(generated) == 18 and generated <= shells
# Order 0,...,6 is lexicographic order of noncentral offsets, then core 7.
Z, = {row[7] for row in children.values()}
assert len(Z) == 8 and all(all(t) for r,t in Z)
B = children[Z][:7]
A = list(children[B[0]][:7])
A[0] = children[A[1]][0]
X, = [s for s in generated if ax in s and ay not in s]
Y, = [s for s in generated if ay in s and ax not in s]
H, = [s for s in generated if ax in s and ay in s]
name = {s: f'A{i}' for i,s in enumerate(A)}
name.update({s: f'B{i}' for i,s in enumerate(B)})
name.update({X:'X', Y:'Y', H:'H', Z:'Z'})
assert set(name) == generated
assert all(sum(all(t) for r,t in s) == 1 for s in A)
assert all(sum(all(t) for r,t in s) == 2 for s in B)
assert all(not s & {ax,ay} for s in set(A) | set(B) | {Z})

def row(s):
    return tuple(name[u] for u in children[s])

hist = Counter(map(row, shells))
assert len(hist) == 6
for s in generated:
    initial = B[0] if s == Z or s in B else A[0] if s in A else s
    expected = [initial, *(B[1:] if s == Z else A[1:]), Z]
    assert list(children[s]) == expected
    assert hist[row(s)] == (1 if s == Z else 16)
for labels, n in sorted(hist.items()):
    print(n, ' '.join(labels))
for s in generated - {H}:
    eX, eY = int(s == X), int(s == Y)
    delta = 6 if s == Z else 0 if s in B else -1
    counts = Counter([s])
    for n in range(1, 13):
        nxt = Counter()
        for u, k in counts.items():
            for v in children[u]:
                nxt[v] += k
        counts = nxt
        if n < 2:
            assert sum(counts[v] for v in B) == 1 + delta
            continue
        b = 8 ** (n - 2)
        expected = {Z:8*b, A[0]:6*b-delta-eX-eY, B[0]:2*b+delta, X:eX, Y:eY}
        expected.update({v:7*b for v in A[1:]})
        expected.update({v:b for v in B[1:]})
        assert counts == Counter(expected) and sum(counts.values()) == 8 ** n
print('81 shells, 18 child types, 17 after the junction exclusion. Counts at levels 2 to 12 agree.')
