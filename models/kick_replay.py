"""Brute-force endpoint confusability after one physical state kick.

The preparation is a pair of binary rows ``(u, v)``.  A kick flips one
second-cell entry.  We allow the kick immediately before the first update or
immediately after ``gap`` updates.  The endpoint is the complete state, so
there is no observer model hidden in this experiment.
"""
from itertools import product

if __package__:
    from .array_memory import _tick
else:
    from array_memory import _tick


def preparations(n):
    """Return every preparation as a tuple ``u`` followed by ``v``."""
    if type(n) is not int or n < 1 or n > 8:
        raise ValueError("n must be an integer in 1..8")
    return tuple(product((0, 1), repeat=2 * n))


def _advance(state, n, gap):
    state = list(state)
    for _ in range(gap):
        u, v = _tick(state, n)
        state = u + v
    return tuple(state)


def _flip_second(state, n, site):
    result = list(state)
    result[n + site] ^= 1
    return tuple(result)


def endpoints(state, n, gap, *, required=False):
    """Enumerate endpoint records allowed for one preparation.

    ``required`` selects exactly one physical kick.  Otherwise a clean run is
    included as well.  The two kick locations are deliberately retained as
    separate admissible histories even when they happen to meet at an
    endpoint.
    """
    if type(n) is not int or not 1 <= n <= 8:
        raise ValueError("n must be an integer in 1..8")
    if len(state) != 2*n or any(cell not in (0, 1) for cell in state):
        raise ValueError("expected two binary rows")
    if type(required) is not bool:
        raise ValueError("required must be boolean")
    if type(gap) is not int or gap < 1 or gap > 64:
        raise ValueError("gap must be an integer in 1..64")
    clean = _advance(state, n, gap)
    records = [] if required else [clean]
    for site in range(n):
        records.append(_advance(_flip_second(state, n, site), n, gap))
        records.append(_flip_second(clean, n, site))
    return tuple(records)


def _union(parent, left, right):
    def find(item):
        while parent[item] != item:
            parent[item] = parent[parent[item]]
            item = parent[item]
        return item

    a, b = find(left), find(right)
    if a != b:
        parent[b] = a


def components(n, gap, *, required=False):
    """Return the endpoint-confusability components of all preparations.

    The result is a ``frozenset`` of ``frozenset`` preparations.  Two starts
    are joined when some allowed fault histories produce the same complete
    endpoint.  Taking connected components captures every zero-error
    decision recoverable from the endpoint.
    """
    starts = preparations(n)
    index = {state: number for number, state in enumerate(starts)}
    parent = list(range(len(starts)))
    records = {}
    for state in starts:
        for endpoint in endpoints(state, n, gap, required=required):
            records.setdefault(endpoint, []).append(index[state])
    for candidates in records.values():
        first = candidates[0]
        for other in candidates[1:]:
            _union(parent, first, other)
    groups = {}
    for number, state in enumerate(starts):
        root = number
        while parent[root] != root:
            root = parent[root]
        groups.setdefault(root, set()).add(state)
    return frozenset(frozenset(group) for group in groups.values())


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("gap", type=int)
    parser.add_argument("--required", action="store_true",
                        help="require exactly one kick")
    args = parser.parse_args()
    groups = components(args.n, args.gap, required=args.required)
    sizes = sorted(map(len, groups))
    print({"components": len(groups), "sizes": sizes})


if __name__ == "__main__":
    main()
