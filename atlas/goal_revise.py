"""Finite reversible implementation of a family of revisable goals.

``build`` preserves the visible label after every input word of length at
most ``h``.  Each input symbol gets its own permutation of the hidden slots.
"""
from dataclasses import dataclass


def _check(family, h):
    if type(h) is not int or h < 0 or not family:
        raise ValueError("need a nonempty family and nonnegative horizon")
    n = len(family[0])
    if n == 0 or any(len(f) != n for f in family):
        raise ValueError("maps must have one common nonempty domain")
    if any(type(x) is not int or x < 0 or x >= n for f in family for x in f):
        raise ValueError("maps must be self-maps of their domain")


@dataclass(frozen=True)
class GoalRevision:
    family: tuple[tuple[int, ...], ...]
    capacities: tuple[tuple[int, ...], ...]
    permutations: tuple[tuple[int, ...], ...]
    labels: tuple[int, ...]
    starts: tuple[int, ...]

    @property
    def size(self):
        return len(self.labels)

    def run(self, start, word):
        if not 0 <= start < len(self.family[0]):
            raise ValueError("invalid start")
        state = self.starts[start]
        out = []
        for u in word:
            if not 0 <= u < len(self.family):
                raise ValueError("invalid input symbol")
            state = self.permutations[u][state]
            out.append(self.labels[state])
        return tuple(out)


def capacities(family, h):
    _check(family, h)
    n = len(family[0])
    rows = [(1,) * n]
    for _ in range(h):
        row = [1] * n
        for f in family:
            need = [0] * n
            for x, y in enumerate(f):
                need[y] += rows[-1][x]
            row = [max(a, b) for a, b in zip(row, need)]
        rows.append(tuple(row))
    return tuple(rows)


def growth_degree(family):
    """Return the polynomial degree, or None for exponential growth.

    The reachability graph allows every command. A sum of predecessor
    capacities, in contrast, always uses a single command.
    """
    _check(family, 0)
    n = len(family[0])
    reach = [{x} | {f[x] for f in family} for x in range(n)]
    for k in range(n):
        for x in range(n):
            if k in reach[x]:
                reach[x].update(reach[k])

    edges = []
    for f in family:
        incoming = [[] for _ in range(n)]
        for x, y in enumerate(f):
            incoming[y].append(x)
        for y, sources in enumerate(incoming):
            inside = sum(x in reach[y] for x in sources)
            if inside > 1:
                return None
            for x in sources:
                weight = int(inside == 1 and x not in reach[y])
                edges.append((x, y, weight))

    # Only inter-component edges can have weight one. A maximum-weight
    # walk therefore has a simple representative of at most n-1 edges.
    degree = [0] * n
    for _ in range(n - 1):
        for x, y, weight in edges:
            degree[y] = max(degree[y], degree[x] + weight)
    return max(degree)


def build(family, h):
    family = tuple(tuple(f) for f in family)
    caps = capacities(family, h)
    n = len(family[0])
    offsets = []
    labels = []
    for x in range(n):
        offsets.append(len(labels))
        labels.extend([x] * caps[h][x])

    # Each source receives one fixed destination per input, regardless
    # of how many different histories bring us to the source.
    birth_order = []
    for d in range(h):
        for x in range(n):
            begin = caps[d - 1][x] if d else 0
            for i in range(begin, caps[d][x]):
                birth_order.append((d, x, offsets[x] + i))

    perms = []
    for f in family:
        mapping = [None] * len(labels)
        used = [0] * n
        for d, x, source in birth_order:
            y = f[x]
            if used[y] >= caps[d + 1][y]:
                raise AssertionError("capacity recurrence was insufficient")
            mapping[source] = offsets[y] + used[y]
            used[y] += 1
        free = iter(offsets[y] + i for y in range(n)
                    for i in range(used[y], caps[h][y]))
        for source, target in enumerate(mapping):
            if target is None:
                mapping[source] = next(free)
        if len(set(mapping)) != len(labels):
            raise AssertionError("input update is not a permutation")
        perms.append(tuple(mapping))
    return GoalRevision(family, caps, tuple(perms), tuple(labels),
                        tuple(offsets))


def expected_size(family, h):
    return sum(capacities(family, h)[h])
