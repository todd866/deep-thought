"""Compile a visible sign product to a real block strategy in linear time."""
from collections import defaultdict


def compile_product(edges, mask):
    """Return paired Alice and Bob Pauli words, or None if invisible."""
    if not 0 < mask < 1 << len(edges):
        raise ValueError("expected a nonempty subset of the supplied pairs")
    incident = defaultdict(list)
    ends = {}
    for j, (a, b) in enumerate(edges):
        if mask >> j & 1:
            ends[j] = ((0, a), (1, b))
            for v in ends[j]:
                incident[v].append(j)
    # Initially direct every edge towards Alice. Flip tree edges from
    # children to parents in reverse discovery order to repair odd indegrees.
    order = []
    parent = {}
    for root in incident:
        if root in parent:
            continue
        parent[root] = None
        stack = [root]
        while stack:
            v = stack.pop()
            order.append(v)
            for j in incident[v]:
                w = ends[j][1-v[0]]
                if w not in parent:
                    parent[w] = (v, j)
                    stack.append(w)
    odd = {v for v in incident if v[0] == 0 and len(incident[v]) % 2}
    flipped = set()
    for v in reversed(order):
        if v not in odd:
            continue
        if parent[v] is None:
            return None
        w, j = parent[v]
        flipped.add(j)
        odd.symmetric_difference_update((v, w))
    words = ["II" if j not in ends else "XY" if j in flipped else "YX"
             for j in range(len(edges))]
    return tuple(map("".join, zip(*words)))


def adjacency(edges):
    """The graph on labelled pairs. Either side may supply a shared block."""
    return frozenset((j, k) for j, (a, b) in enumerate(edges)
                     for k, (c, d) in enumerate(edges[:j]) if a == c or b == d)


def best_product(edges, moments):
    """Maximize the absolute moment over a supplied sparse menu, ties by index."""
    best = 0, 0, None
    for mask, value in moments.items():
        if not mask:
            continue
        if abs(value) > 1:
            raise ValueError("a sign moment lies in [-1,1]")
        words = compile_product(edges, mask)
        if words and (abs(value), -mask) > (abs(best[1]), -best[0]):
            best = mask, value, words
    return best
