"""Exact payoff vectors, in units of 1/144, for a two-probe decision tree."""
from itertools import product

QUIET = {2: (3, 0, 0), 3: (4, 2, 0)}


def frontier(adaptive):
    points = set()
    for r, s, t in product(QUIET, repeat=3):
        if not adaptive and s != t:
            continue
        for guesses in product(range(3), repeat=4):
            score = [0, 0, 0]
            for k, x in enumerate(guesses):
                a = QUIET[r][x]
                b = QUIET[s if k < 2 else t][x]
                score[x] += (a if k < 2 else 12-a) * (b if k % 2 == 0 else 12-b)
            points.add(tuple(score))
    return sorted(p for p in points if not any(
        p != q and all(x <= y for x, y in zip(p, q)) for q in points))


def dot(p, q):
    return sum(x*y for x, y in zip(p, q))


def vertices(fixed):
    """Rays where two fixed-payoff ties or simplex boundaries intersect."""
    from itertools import combinations
    from math import gcd
    planes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    planes.extend(tuple(x-y for x, y in zip(p, q))
                  for p, q in combinations(fixed, 2))
    for (a,b,c), (x,y,z) in combinations(planes, 2):
        w = (b*z-c*y, c*x-a*z, a*y-b*x)
        if max(w) <= 0:
            w = tuple(-v for v in w)
        if min(w) >= 0 and max(w):
            yield tuple(v//gcd(*w) for v in w)
