"""Exact one-error schedules for the four-site ring on the even ticks.

Each scheduled tick costs one bit, with free choice of site. The search
uses the two recoded sectors. Witnesses are scored in physical coordinates.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json
from math import comb

if __package__:
    from .array_memory import _tick
else:
    from array_memory import _tick


# A witness only. The impossibility tests do not assume this ordering.
DENSE = tuple((2 * k, i) for k, i in enumerate(
    (0, 3, 2, 2, 1, 1, 0, 2, 1, 0, 3, 2, 2, 1, 3), 1))


def _forms():
    # Start with the sheared coordinate basis and invert ArrayClock.shear.
    v = [1 << (4+j) for j in range(4)]
    u = [(1 << j) ^ v[(j+1) % 4] for j in range(4)]
    initial = u + v
    state, table = initial, []
    for _ in range(6):
        for _ in range(2):
            u, v = _tick(state, 4)
            state = u + v
        frame = []
        for site, mask in enumerate(v):
            indices = range(site % 2, 8, 2)
            if any(mask >> j & 1 for j in range(1-site % 2, 8, 2)):
                raise AssertionError("row crossed sectors")
            frame.append(sum(((mask >> j) & 1) << i for i, j in enumerate(indices)))
        if frame[::2] != frame[1::2]:
            raise AssertionError("sector relabelling failed")
        table.extend(frame[::2])
    if state != initial:
        raise AssertionError("six-frame period failed")
    return table


@lru_cache(maxsize=1)
def sector_designs():
    """All multisets of seven (time mod 6, local site) choices, including repeats."""
    rows = _forms()
    # A signature has one bit for each nonzero four-bit difference.
    sig = [sum(((row & x).bit_count() & 1) << (x-1) for x in range(1, 16))
           for row in rows]
    accepted = []
    checked = 0
    for design in combinations_with_replacement(range(12), 7):
        checked += 1
        once = twice = thrice = 0
        for index in design:
            hit = sig[index]
            thrice |= twice & hit
            twice |= once & hit
            once |= hit
        if thrice == (1 << 15) - 1:
            accepted.append(design)
    if checked != comb(18, 7):
        raise AssertionError("incomplete multiset enumeration")
    return checked, tuple(accepted)


def _pack(left, right, frames):
    # Design index 2r+j asks local site j at time r modulo the six-frame period.
    queues = [[] for _ in range(6)]
    for sector, design in enumerate((left, right)):
        for index in design:
            queues[index // 2].append(sector + 2 * (index % 2))
    route = []
    for k in range(frames):
        choices = queues[k % 6]
        if choices:
            route.append((2 * (k + 1), choices.pop()))
    return tuple(route) if len(route) == 14 else None


def fit(frames):
    _, designs = sector_designs()
    return [route for a, b in product(designs, repeat=2)
            if (route := _pack(a, b, frames)) is not None]


def distance(route):
    """Replay the linear update for all 255 nonzero physical start differences."""
    if not route or any(k <= 0 or k % 2 or not 0 <= i < 4 for k, i in route):
        raise ValueError("require positive even ticks and valid sites")
    if any(a[0] >= b[0] for a, b in zip(route, route[1:])):
        raise ValueError("require one site per tick in chronological order")
    best = len(route)
    for mask in range(1, 256):
        state = [(mask >> j) & 1 for j in range(8)]
        now = weight = 0
        for tick, site in route:
            while now < tick:
                u, v = _tick(state, 4)
                state = u + v
                now += 1
            weight += state[4 + site]
        best = min(best, weight)
    return best


def audit():
    checked, designs = sector_designs()
    loads = Counter()
    for design in designs:
        counts = Counter((j // 2) % 3 for j in design)
        loads[tuple(sorted(counts[r] for r in range(3)))] += 1
    fits = {t: fit(t) for t in (14, 15, 16)}
    sparse = fits[16][0]
    return {
        "local_multisets": checked, "valid_multisets": len(designs),
        "phase_loads": [{"counts": key, "designs": count} for key, count in loads.items()],
        "ordered_design_pairs_that_fit": {str(t): len(routes) for t, routes in fits.items()},
        "sparse": {"route": sparse, "distance": distance(sparse)},
        "dense": {"route": DENSE, "distance": distance(DENSE)},
    }


if __name__ == "__main__":
    print(json.dumps(audit(), sort_keys=True))
