"""Exact costs for one forward click at an arbitrary lap boundary."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from math import comb, factorial

from atlas.orbit_machine import cycle


@lru_cache(maxsize=None)
def extensions(q, r):
    """q unused values, r of them required. Each added cycle meets this set."""
    if r == 0:
        return 1
    return sum(comb(q-r, j)*r*factorial(r+j-1) for j in range(q-r+1))


def by_subsets(k):
    """Sum over supports, without materialising the k! programs.

    Return four state counts: replay, one click with possible erasure,
    one reversible click, and arbitrary reuse.
    """
    if k < 1:
        raise ValueError("positive register size required")
    full = (1 << k)-1

    def shift(t):
        return ((t << 1) & full) | (t >> (k-1))

    replay = flexible = reversible = 0
    for s in range(1, full+1):
        n = s.bit_count()
        outside = full ^ s
        baseline = extensions(k-n, (shift(s) & outside).bit_count())
        # A click landing at y came from its unique predecessor u.
        # For u outside s, enumerate possible pre-click cycle supports t.
        arrivals = Counter()
        t = outside
        while t:
            targets = shift(t) & s
            if targets:
                size = t.bit_count()
                required = (shift(t) & outside & ~t).bit_count()
                ways = factorial(size-1)*extensions(k-n-size, required)
                while targets:
                    bit = targets & -targets
                    arrivals[bit] += ways
                    targets ^= bit
            t = (t-1) & outside
        # The number depends on the support and starting value, never
        # on the ordering of the remaining entries of the target cycle.
        orders = factorial(n)
        replay += orders
        flexible += orders*baseline
        reversible += orders*max([baseline, *arrivals.values()])
    return replay, flexible, reversible, k*factorial(k)


def profile(p, x):
    """Pair the passive cycle with the result of clicking at each position."""
    before = cycle(p, x)
    return before, tuple(cycle(p, (v+1) % len(p)) for v in before)


def rot(t):
    return t[1:]+t[:1]


class OneClick:
    """Construct an optimal machine by explicit profile enumeration."""

    def __init__(self, k, reversible=True):
        if not 1 <= k <= 7:
            raise ValueError("explicit enumeration supports 1 through 7")
        profiles = sorted({profile(p, x) for p in permutations(range(k)) for x in range(k)})
        self.ids = {s: j for j, s in enumerate(profiles)}
        self.lap = [self.ids[rot(a), rot(b)] for a, b in profiles]
        self.view = [a for a, _ in profiles]
        origins, targets = defaultdict(list), defaultdict(list)
        for j, (a, b) in enumerate(profiles):
            origins[a].append(j)
            targets[b[0]].append(j)
        if not reversible:
            self.click = [origins[b[0]][0] for _, b in profiles]
            return

        # Extra states for the largest incoming fibre on each rotation orbit.
        extra = {}
        for a, row in origins.items():
            peak = max(len(targets[a[i:]+a[:i]]) for i in range(len(a)))
            for j in range(max(0, peak-len(row))):
                extra[a, j] = len(self.view)
                row.append(len(self.view))
                self.view.append(a)
        self.lap.extend(extra[rot(a), j] for a, j in extra)
        targets_by_id = [None]*len(profiles)
        for a, incoming in targets.items():
            for idx, src in enumerate(incoming):
                targets_by_id[src] = origins[a][idx]
        # A second click is unspecified. Complete the existing partial
        # permutation with exactly the unused target slots.
        remaining = sorted(set(range(len(self.view))) - set(targets_by_id))
        self.click = targets_by_id + remaining

    def load(self, p, x):
        return self.ids[profile(p, x)]

    def read(self, state):
        return self.view[state][0]


if __name__ == "__main__":
    for size in range(1, 11):
        print(size, *by_subsets(size))
