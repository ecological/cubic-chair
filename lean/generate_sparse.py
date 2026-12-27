"""Generate sparse exhaustive-search certificates for Lemma 1.

Run with Python 3.10+ from the lean directory. A nonterminal node records
one uncovered cell and a hint for every possible owner in the original
pool, including owners excluded by prior choices. The node's natural
number packs 15-bit hints with the first owner in the least-significant
bits. A zero digit consumes a child. A positive digit 1 + 1024*k + 32*i + j
identifies a conflict with the k-th previous choice (most recent first).
Indices i and j identify coincident occupied cells (0..6) or mismatched
opposing panels (7..30) of the previous choice and new candidate.

The emitted tables are untrusted inputs, independent of Python at build time.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "paper" / "anc" / "checks"))
import verify as v

Vec = tuple[int, int, int]
Pose = tuple[Vec, Vec]


def ordered_pool(full: bool) -> list[Pose]:
    """Use the coordinate order of Chair.Rotations.rows and Census.shifts."""
    frames = (h for h in product([1, -1, 2, -2, 3, -3], repeat=3)
              if sorted(map(abs, h)) == [1, 2, 3] and (full or v.det(h) == 1))
    return [(h, d) for h in frames for d in product(range(-2, 3), repeat=3)
            if v.status((h, d)) >= 2 + full]


@lru_cache(None)
def sites(p: Pose):
    h, d = p
    return tuple(v.add(v.mul(2, d), v.act(h, x)) for x in v.V)


@lru_cache(None)
def mismatch(full: bool, a: Pose, b: Pose) -> tuple[int, int]:
    """One overlap or one bad panel pair suffices to exclude an extension."""
    for i, x in enumerate(sites(a)):
        if x in v.box(b):
            return i, sites(b).index(x)
    bfaces = v.faces(b)
    for i, ((u, n), (h, beta)) in enumerate(v.faces(a).items()):
        key = u, v.mul(-1, n)
        if key not in bfaces:
            continue
        h2, beta2 = bfaces[key]
        if h != h2 or (full and beta2 != v.mul(-1, beta)):
            return 7 + i, 7 + tuple(bfaces).index(key)
    raise ValueError("claimed conflict has no witness")


@dataclass
class Node:
    pivot: Vec
    hints: int
    children: list[Node | None]


class Certificate:
    def __init__(self, full: bool):
        self.full = full
        self.rule = "full" if full else "binary"
        self.ring = list(dict.fromkeys(v.add(x, v.mul(2, n)) for x, n in v.panels))
        self.pool = ordered_pool(full)
        assert set(self.ring) == v.shell_cells
        self.owner_ids = {x: [i for i, p in enumerate(self.pool) if x in v.box(p)]
                          for x in self.ring}
        self.owners = {x: sum(1 << i for i in ids) for x, ids in self.owner_ids.items()}
        self.allowed = [0] * len(self.pool)
        self.disjoint = [0] * len(self.pool)
        for i, p in enumerate(self.pool):
            for j in range(i):
                q = self.pool[j]
                if v.box(p) & v.box(q):
                    continue
                self.disjoint[i] |= 1 << j
                self.disjoint[j] |= 1 << i
                t = v.status(v.relative(p, q))
                if t == 0 or t >= 2 + full:
                    self.allowed[i] |= 1 << j
                    self.allowed[j] |= 1 << i
        self.nodes = self.leaves = self.checks = 0
        mask = (1 << len(self.pool)) - 1
        self.root = self._tree(set(self.ring), mask, mask, [])
        self.validate()

    def _tree(self, need, available, geometry, prefix):
        self.nodes += 1
        if not need:
            self.leaves += 1
            return None

        def rank(x):
            a = self.owners[x]
            return ((available & a).bit_count(), (geometry & a).bit_count(), a.bit_count(), x)

        u = min(need, key=rank)
        hints, children = 0, []
        for t, i in enumerate(self.owner_ids[u]):
            self.checks += 1
            if available >> i & 1:
                children.append(self._tree(need - v.box(self.pool[i]),
                    available & self.allowed[i], geometry & self.disjoint[i], [i] + prefix))
                continue
            # Prefer geometric clashes over panel comparisons.
            valid = self.disjoint[i] if not (geometry >> i & 1) else self.allowed[i]
            k = next(k for k, j in enumerate(prefix) if not (valid >> j & 1))
            a, b = mismatch(self.full, self.pool[prefix[k]], self.pool[i])
            digit = 1 + (k * 32 + a) * 32 + b
            assert 0 < digit < 32768
            hints |= digit << (15 * t)
        return Node(u, hints, children)

    def validate(self):
        """Replay the packed hints with physical contacts, without search masks."""
        def visit(node, prefix, uncovered):
            if node is None:
                assert not uncovered
                for k, p in enumerate(prefix):
                    for q in prefix[:k]:
                        assert not (v.box(p) & v.box(q))
                        t = v.status(v.relative(p, q))
                        assert t == 0 or t >= 2 + self.full
                yield frozenset(prefix)
                return
            assert node.pivot in uncovered
            choices = [q for q in self.pool if node.pivot in v.box(q)]
            children = iter(node.children)
            digits = node.hints
            for q in choices:
                digits, code = divmod(digits, 32768)
                if code == 0:
                    yield from visit(next(children), [q] + prefix, uncovered - v.box(q))
                    continue
                ka, b = divmod(code - 1, 32)
                k, a = divmod(ka, 32)
                p = prefix[k]
                if a < 7:
                    assert b < 7 and sites(p)[a] == sites(q)[b]
                else:
                    assert 7 <= a <= 30 and 7 <= b <= 30
                    (u, n), (h, beta) = tuple(v.faces(p).items())[a - 7]
                    (w, m), (g, alpha) = tuple(v.faces(q).items())[b - 7]
                    assert u == w and v.add(n, m) == v.Z
                    assert h != g or (self.full and v.add(beta, alpha) != v.Z)
            sentinel = object()
            assert digits == 0 and next(children, sentinel) is sentinel
        shells = list(visit(self.root, [], set(self.ring)))
        assert len(set(shells)) == self.leaves == (154 if self.full else 197)


def vec(x):
    return "⟨" + ",".join(map(str, x)) + "⟩"


def literal(items):
    return "[" + ",".join(items) + "]"


def package(module, lines):
    return "\n".join([f"import Chair.{module}", "", "/-! Generated by generate_sparse.py. -/",
                      "", "namespace Chair.Census.Sparse", "open Chair.Dissection", "",
                      *lines, "", "end Chair.Census.Sparse", ""])


def pool_data(cert):
    rule = cert.rule
    lines = []
    labels = [rule + "P" + str(i) for i in range(len(cert.pool))]
    for name, (h, d) in zip(labels, cert.pool):
        lines.append(f"private def {name} : Pose := ⟨{vec(h)}, {vec(d)}⟩")
    blocks = []
    for i in range(0, len(cert.pool), 32):
        block = f"{rule}Block{i // 32}"
        lines += ["", f"def {block} : List Pose := {literal(labels[i:i + 32])}"]
        blocks.append(block)
    lines += ["", f"def {rule}PoolData : List Pose := " + literal(blocks) + ".flatten"]
    lines += ["", f"def {rule}OwnersFor (x : Vec) : List Pose :="]
    for x in cert.ring:
        owners = literal(labels[i] for i in cert.owner_ids[x])
        lines += [f"  if x = {vec(x)} then {owners} else"]
    lines += ["  []"]
    return package("Dissection", lines)


def tree_data(cert):
    lines = []
    rule = cert.rule

    def visit(node):
        if node is None:
            return ".leaf"
        children = literal(visit(t) for t in node.children)
        name = f"{rule}Step{len(lines)}"
        lines.append(f"def {name} : Tree := .branch {vec(node.pivot)} {node.hints} {children}")
        return name
    root = visit(cert.root)
    lines += ["", f"def {rule}Tree : Tree := {root}"]
    return package("Branch", lines)


if __name__ == "__main__":
    for full in (True, False):
        cert = Certificate(full)
        label = cert.rule.capitalize()
        print(label, "pool", len(cert.pool), "nodes", cert.nodes, "leaves", cert.leaves,
              "owner entries", cert.checks)
        for kind, render in [("Pool", pool_data), ("Tree", tree_data)]:
            path = HERE / "Chair" / f"{label}{kind}Data.lean"
            path.write_text(render(cert), encoding="utf-8")
