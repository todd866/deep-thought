"""Observable response tables. Angles in radians, circle distances in half-turns."""
from cmath import exp
from itertools import combinations
from math import pi


def coefficients(angles, answers):
    """Empirical first-harmonic coefficients for common suffix sums and sign rows."""
    if not angles or any(len(row) != len(angles) for row in answers):
        raise ValueError("need one answer per suffix")
    if any(a not in (-1,1) for row in answers for a in row):
        raise ValueError("need sign outputs")
    basis = [exp(-1j*x) for x in angles]
    return [pi/2*sum(a*z for a,z in zip(row,basis))/len(basis)
            for row in answers]


def scores(angles, answers):
    return [abs(z) for z in coefficients(angles, answers)]


def distances(answers):
    if not answers or not answers[0] or any(len(row) != len(answers[0]) for row in answers):
        raise ValueError("need a nonempty rectangular table")
    if any(x not in (-1,1) for row in answers for x in row):
        raise ValueError("need sign outputs")
    masks = [sum(1 << j for j,x in enumerate(row) if x == 1) for row in answers]
    return [[(x^y).bit_count()/len(answers[0]) for y in masks] for x in masks]


def betti(d, radius):
    """Connected components and first Betti number over F2 of the clique complex."""
    n = len(d)
    edges = {(i,j): k for k,(i,j) in enumerate(
        (p for p in combinations(range(n),2) if d[p[0]][p[1]] <= radius))}
    parent = list(range(n))

    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i

    for i,j in edges:
        parent[root(i)] = root(j)
    components = len({root(i) for i in range(n)})
    pivots = {}
    for i,j,k in combinations(range(n),3):
        if (i,j) in edges and (i,k) in edges and (j,k) in edges:
            v = (1 << edges[i,j]) | (1 << edges[i,k]) | (1 << edges[j,k])
            while v:
                p = v.bit_length()-1
                if p not in pivots:
                    pivots[p] = v
                    break
                v ^= pivots[p]
    return components, len(edges)-n+components-len(pivots)


def probe_window(coefficients, samples, failure=.01, threshold=.98):
    """Simultaneous sufficient window for true and sampled disagreement graphs.

    Coefficients are complex means of sign times exp(-i suffix), scaled by pi/2.
    Supply every candidate before filtering. Requires iid uniform common suffixes.
    """
    from cmath import phase
    from math import asin, acos, log, sqrt
    n = len(coefficients)
    if n < 1 or samples < 1 or not 0 < failure < 1 or not 0 < threshold <= 1:
        raise ValueError("invalid probe settings")
    events = 2*n+n*(n-1)//2
    t = sqrt(2*log(2*events/failure)/samples)
    error = pi*t/sqrt(2)
    chosen = [z for z in coefficients if abs(z) >= threshold]
    if len(chosen) < 3 or min(map(abs, chosen)) <= error:
        return None
    smallest = min(map(abs, chosen))
    if max(map(abs, chosen)) > 1+error:
        return None
    phases = sorted(phase(z)/pi for z in chosen)
    gap = max(b-a for a,b in zip(phases, phases[1:]+[phases[0]+2]))
    cover = gap/2 + asin(error/smallest)/pi
    eta = max(0., 1-smallest+error)
    eps = 4/pi*acos(1-eta/2) + t/2
    lo, hi = 3*eps+2*cover, 2/3-eps
    return (lo, hi) if lo < hi else None
